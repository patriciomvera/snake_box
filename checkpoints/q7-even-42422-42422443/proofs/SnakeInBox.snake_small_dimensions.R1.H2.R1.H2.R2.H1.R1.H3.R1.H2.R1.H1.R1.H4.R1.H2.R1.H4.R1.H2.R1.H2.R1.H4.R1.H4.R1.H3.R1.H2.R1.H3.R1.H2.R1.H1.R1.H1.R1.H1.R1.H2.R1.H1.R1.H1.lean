import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30240 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 1135009369000722456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576127045770) (lf 1117005965339246656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 6789203550022498926628) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 119859854393368) (lf 11476885643) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 9298275991627431346204) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116066455) (lf 9932890132) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 972878686527619122) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83417800140907063963435012) (lf 981891933365026870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 16643981376) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 111063493083210) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023615) (lf 14093746258) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 810727102059282448) (lf 270351) (lf 270351)) (node (lf 68723570745373) (lf 94564443127852) (lf 68723570745373) (lf 68723570745373)) (node (lf 1080992019110461640) (lf 11945787404) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 102265050841116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197967) (lf 8043744296414825070664) (lf 13893197967) (lf 13893197967)) (node (lf 112434676557187077582389300) (lf 111061680865316) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154239499) (lf 13087719478) (lf 3154239499) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 100067235512366) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357895706) (lf 11409285162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 1098976173398786098) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838921751) (lf 113256140750883) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 16912449620) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 127557845221480) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 783712100156669976) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601568) (lf 9150404814656219037748) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742765) (lf 1769484) (lf 7315742765) (lf 7315742765)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 6862999529118679597084) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 63228026200147) (lf 1135026961187078234) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147479) (lf 11140562982) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 1597536) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817045) (lf 118760075100216) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 118759604715576) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 136352529055840) (lf 3959660571) (lf 3959660571)) (node (lf 33539064422427) (lf 6715398563727063498796) (lf 33539064422427) (lf 33539064422427)) (node (lf 134155989721252) (lf 74774038937608) (lf 134155989721252) (lf 134155989721252)) (lf 3211529)) (node (node (lf 303139) (lf 688152) (lf 303139) (lf 303139)) (node (lf 127007486189767) (lf 927840485727911988) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194319) (lf 765693304540315668) (lf 16175194319) (lf 16175194319)) (lf 3473729))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 85768349941788) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 105015708942348) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 118758664798250) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403094675) (lf 107213927219244) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 12482773050) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 14094426194) (lf 6241820701) (lf 6241820701)) (node (lf 1007735) (lf 134148204101692) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 98965710602256) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 837764095133827116) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 90163980304396) (lf 1908841) (lf 1908841)) (lf 3391773)) (node (node (lf 125905692565637) (lf 927837185984806936) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 927843783054721082) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200706664) (lf 115458653700116) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3162451)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 131948912050200) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241738765) (lf 138546787287104) (lf 6241738765) (lf 6241738765)) (node (lf 16846315731) (lf 9002812838871671652388) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957195) (lf 878301993364799516) (lf 1140957195) (lf 1140957195)) (node (lf 102816619602099) (lf 102266124582956) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 1004400584444756004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 1098976173398392882) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516339626117) (lf 102265520652346) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 117661166649416) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 738665108095467528) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105473) (lf 1769580) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 819734301314039824) (lf 188431) (lf 188431)) (node (lf 532543) (lf 1080958476085887020) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 12348489740) (lf 1925227) (lf 1925227)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 117658213859356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932169) (lf 1135017065582428232) (lf 16174932169) (lf 16174932169)) (node (lf 139104664576181) (lf 127554355527716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745239183) (lf 1335360) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 113261375242286) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139083) (lf 11945893938) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 101162318004280) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 119859854393428) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119897) (lf 136353804124246) (lf 66524279119897) (lf 66524279119897)) (node (lf 1597603) (lf 91268592222216) (lf 1597603) (lf 1597603)) (lf 3187075)) (node (node (lf 1318945) (lf 927827290380009496) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 837768493180338228) (lf 680003) (lf 680003)) (node (lf 7584194605) (lf 16375513100) (lf 7584194605) (lf 7584194605)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 810733701276532764) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 1135043453861691488) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798679) (lf 11140956198) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187983) (lf 16644595832) (lf 1187983) (lf 1187983)) (node (lf 64325524299813) (lf 136351522422836) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241869909) (lf 1564732) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 1098979471933669432) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 9663873040) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 810742495222071340) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 120955406614536) (lf 7047274535) (lf 7047274535)) (lf 3178765)) (node (node (lf 1351843) (lf 16643981336) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 1080962874132398132) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 97866467393556) (lf 16040911055) (lf 16040911055)) (lf 3162439))) (node (node (node (lf 900799099506311300) (lf 878301992559493136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174669997) (lf 9298059818845317169180) (lf 16174669997) (lf 16174669997)) (node (lf 1531287651155091476) (lf 1564684) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 13872528070710259515448) (lf 115460130095146) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 117660227125306) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16913244378) (lf 1827032) (lf 16913244378) (lf 16913244378)) (node (lf 115457138689183988937637950) (lf 120959567364166) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 9664364560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 94563637657644) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196226605860044900) (lf 90167201529868) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490079)) (node (node (lf 1026919682161262724) (lf 98961684070424) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012041) (lf 1116994970222854202) (lf 15638012041) (lf 15638012041)) (node (lf 17248952553) (lf 9932996628) (lf 17248952553) (lf 17248952553)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 6443139096) (lf 102816082665643) (lf 102816082665643)) (node (lf 182526178721804) (lf 138546787385408) (lf 182526178721804) (lf 182526178721804)) (node (lf 2007157) (lf 8117396144929766834212) (lf 2007157) (lf 2007157))) (node (node (lf 3020005381) (lf 1135014318951071772) (lf 3020005381) (lf 3020005381)) (node (lf 133603213615283) (lf 11543412780) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564376776) (lf 11006631972) (lf 14564376776) (lf 14564376776)) (node (lf 9445854497302812229816) (lf 14496972850) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98966046916740) (lf 107214866743354) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 117661569302606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 990866690986311688) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 134155183489116) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 79170474868752) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 810743594733699118) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 101162317971468) (lf 16040943819) (lf 16040943819)) (lf 3440943))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 138548935098396) (lf 59926403964965) (lf 59926403964965)) (node (lf 16107815112) (lf 981897974907617358) (lf 16107815112) (lf 16107815112)) (node (lf 139104664461493) (lf 891802893421166628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 13826023502) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 136351119769646) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855771) (lf 122610043469874) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 115461069619256) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 981902379597906006) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416630964) (lf 136354072559706) (lf 12416630964) (lf 12416630964)) (node (lf 7852597349) (lf 7305676339897124077576) (lf 7852597349) (lf 7852597349)) (lf 3260675)) (node (node (lf 6509830173) (lf 11543085080) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 98961684168756) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 14496399372) (lf 1957999) (lf 1957999)) (lf 3178813))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 9150404801462079504412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 9127583752) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 1044926380263669798) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 16913031292) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 109963377180726) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241869853) (lf 120952655151164) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 1769532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 79169132363792) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 810742497369554988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638257863) (lf 118756383490056) (lf 15638257863) (lf 15638257863)) (lf 3457297)) (node (node (lf 1351717) (lf 837764092583575576) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 100061195796534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 972878684514353172) (lf 1974385) (lf 1974385)) (lf 3342663))) (node (node (node (lf 1138699) (lf 107212048171024) (lf 1138699) (lf 1138699)) (node (lf 16107552940) (lf 85768350105628) (lf 16107552940) (lf 16107552940)) (node (lf 12618104422856248573974) (lf 122610311200780) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 11409391658) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 107214061436974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 16913244316) (lf 15570108511) (lf 16913244316) (lf 16913244316)) (node (lf 2105567) (lf 14497169482) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682645) (lf 138548129792016) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977629) (lf 1135001672419377196) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860028488) (lf 91266713174028) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3227941)) (node (node (lf 56628540203047) (lf 1080962874132037656) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 1135009369000935482) (lf 6107521035) (lf 6107521035)) (node (lf 1990771) (lf 118757188796436) (lf 1990771) (lf 1990771)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 94568469331996) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339945998) (lf 7896134315027861192776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867061) (lf 990882084149493796) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973579) (lf 11678277678) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 131952938975276) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 12819152934) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 134152364916786) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 138549404860480) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558581) (lf 14362001492) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 8117233999950018412552) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 118760544239686) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 927820694518611984) (lf 1269903) (lf 1269903)) (node (lf 70922862567481) (lf 927837187193028654) (lf 70922862567481) (lf 70922862567481)) (node (lf 15772246187) (lf 7248248844) (lf 15772246187) (lf 15772246187)) (lf 3227955))) (node (node (node (lf 1105927) (lf 3228021) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 7379472334386467536924) (lf 33538124849165) (lf 33538124849165)) (node (lf 16107765904) (lf 1135039055815114836) (lf 16107765904) (lf 16107765904)) (node (lf 1117027414004498612) (lf 1044925280752042020) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 12080119860) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 12819300408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 12348915768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 119859854442586) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16644513972) (lf 136355548954736) (lf 16644513972) (lf 16644513972)) (node (lf 7852564517) (lf 101164197019656) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 4362346513) (lf 12482723864) (lf 4362346513) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 1116991671687970868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 738671706776043540) (lf 7584210991) (lf 7584210991)) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452175) (lf 9150422815860589019164) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 122605478772748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 101166478721066) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 94568939257900) (lf 3422773267) (lf 3422773267)) (node (lf 134702322573477) (lf 12214599734) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 14966898758) (lf 8389402717) (lf 8389402717)) (node (lf 139105000128732) (lf 16375513148) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698373275) (lf 85771570872336) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 9150404810258172526636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 81371108376588) (lf 16577781959) (lf 16577781959)) (lf 3277077)) (node (node (lf 10773348927598900822020) (lf 94564442800152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 900819987475267638) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132323242088) (lf 81371108704276) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408207))) (node (node (node (lf 2885902347) (lf 107214597963800) (lf 2885902347) (lf 2885902347)) (node (lf 16107536528) (lf 981870487116922908) (lf 16107536528) (lf 16107536528)) (node (lf 135804250415303) (lf 1004400583371014164) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283625) (lf 990885383758381098) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29139004497941) (lf 107214598045750) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 14362001472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1826924) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 134153975529546) (lf 2056415) (lf 2056415))) (node (node (lf 120956816408724) (lf 9150359758868735950864) (lf 120956816408724) (lf 120956816408724)) (node (lf 68723839311901) (lf 900814489917128748) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835899593) (lf 891806189405683724) (lf 136904835899593) (lf 136904835899593)) (lf 3162407)) (node (node (lf 127005875364007) (lf 100062001020952) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461643) (lf 9298276008120105762874) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 765702100633337892) (lf 8255332403) (lf 8255332403)) (lf 3473755))))) (node (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 113254932676632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 1135020364117164096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 801730897652367396) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 13087014936) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 95669054717996) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061571270) (lf 14966489108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 9002839868166017318962) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 83418980840614172431630340) (lf 107214598307894) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 16912449600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 122610043732050) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1958111) (lf 134154512400466) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 810727103401459728) (lf 221207) (lf 221207)) (node (lf 95509714816837451367415836) (lf 1080958476085788716) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1117020816129425608) (lf 97863783038988) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 8633913991695816810658) (lf 10469507100) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16040714439) (lf 963880277863219272) (lf 16040714439) (lf 16040714439)) (node (lf 112434676543674628493180980) (lf 115459727441956) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 12483584058) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 102266258800686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 14966669354) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 12348522552) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159251) (lf 113256140750915) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 972867688592605192) (lf 1925315) (lf 1925315)) (lf 17249018097)) (node (node (lf 1564815) (lf 810733698323546136) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705568800) (lf 837768491032854580) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584194661) (lf 14764703756) (lf 7584194661) (lf 7584194661)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 810733699129049116) (lf 11611234469) (lf 11611234469)) (node (lf 50033618214931) (lf 9298276025712291807322) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 91266713354278) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 16107462768) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325255864357) (lf 119858847760436) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321755) (lf 122610043519032) (lf 6510321755) (lf 6510321755)) (node (lf 68727329235005) (lf 1098997068683182136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 138551552344160) (lf 6107144219) (lf 6107144219)) (node (lf 67624059232299) (lf 783720897457799212) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892455) (lf 111059801817096) (lf 1892455) (lf 1892455)) (lf 3260681)) (node (node (lf 319523) (lf 14362001432) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 98962489638964) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194287) (lf 93468420816916) (lf 16175194287) (lf 16175194287)) (lf 3506497))) (node (node (node (lf 9740205143286557491204) (lf 10939924496) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 1116978477548437532) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 122607894986764) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 93465736609834) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 1080971124496269356) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 109963645616186) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718556701) (lf 14093639762) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 111063962566726) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 100065222246416) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 11006148620) (lf 66528037642343) (lf 66528037642343)) (lf 3490077)) (node (node (lf 810742502000967812) (lf 819754091852234776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107668906183) (lf 102260219052090) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194345) (lf 14496727060) (lf 16175194345) (lf 16175194345)) (lf 3195219)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622626) (lf 136347495432216) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7315480589) (lf 1080983764853276736) (lf 7315480589) (lf 7315480589)) (node (lf 16846315699) (lf 828752495416639524) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 878304192388087836) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617462112403) (lf 11543248940) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 1004403882979688484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 108863597101106) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 810733704834072708) (lf 927848738104918074) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 13422559304) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 765686706262343688) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 16376332404) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 9150404794865009737744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 1116987273641721900) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 909828284765110284) (lf 7315742795) (lf 7315742795)) (lf 3326251))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 10469769244) (lf 1417261) (lf 1417261)) (node (lf 13893181585) (lf 9298276015816687157320) (lf 13893181585) (lf 13893181585)) (node (lf 139104933028069) (lf 11006738468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 548928) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 11677630510) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733373595) (lf 12819251250) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1098979471933276216) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 13087014996) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 138552827412566) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 747672312182259720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195139)) (node (node (lf 2214830105) (lf 85767544340504) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 7315693613) (lf 108858899480588) (lf 7315693613) (lf 7315693613)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 8855247889082935050268) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 1564767) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 972886382303821862) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 16912449571) (lf 1187977) (lf 1187977)) (node (lf 64325524299797) (lf 138550545711156) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605909) (lf 778300) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 13288128572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 774698303697911824) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 7600869300864496861228) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 9127690248) (lf 6912794663) (lf 6912794663)) (lf 3195149)) (node (node (lf 1368227) (lf 16912449560) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 1135006070466150452) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911023) (lf 9002812830075578630164) (lf 16040911023) (lf 16040911023)) (lf 3211591))) (node (node (node (lf 109960357789828) (lf 878304191582781456) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174669969) (lf 927827291588378652) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 778252) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 14496907306) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013756563) (lf 107214061338670) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 12483035194) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832844956) (lf 14764728412) (lf 14832844956) (lf 14832844956)) (node (lf 2105595) (lf 13288439878) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 117657408552976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 94564442964012) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282160193960349040712) (lf 91263491948556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522847)) (node (node (lf 8412526040113556504708) (lf 963869282075574296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044953874296258696) (lf 1135009369000771642) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17248952553) (lf 134150351650836) (lf 17248952553) (lf 17248952553)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 96218878664843) (lf 131948912312344) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 1117024657037197376) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 828752498637864996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3020136461) (lf 11544059948) (lf 3020136461) (lf 3020136461)) (node (lf 102816619585683) (lf 117659287601196) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644776150) (lf 14966620196) (lf 16644776150) (lf 16644776150)) (node (lf 9187586568371679461560) (lf 120958225186866) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 98966516703364) (lf 1080971125435793466) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653869361651826838) (lf 13825212494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 74774038544392) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 15570141288) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 79171280175120) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 900815587818078254) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 491532) (lf 16040943787) (lf 16040943787)) (lf 3506479))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 6641602571436743295004) (lf 33538124898317) (lf 33538124898317)) (node (lf 13826064528) (lf 117654187327572) (lf 13826064528) (lf 13826064528)) (node (lf 1135043461982863588) (lf 1044953871812460580) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706439) (lf 1597524) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 138550143057966) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407790235) (lf 122607492759602) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 14497022008) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 117660831187030) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136351858475188) (lf 16107044960) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047258149) (lf 765686710691774472) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 981883680853590068) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211051) (lf 127550597431308) (lf 7584211051) (lf 7584211051)) (lf 3244349))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 837755296893321244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 14966390792) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 97867943788586) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 878297596391964716) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 113261912113206) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321749) (lf 134155384815676) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606975708) (lf 14764703804) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 79170474541072) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998078634) (lf 8855247897879028072492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257831) (lf 801722100888010764) (lf 15638257831) (lf 15638257831)) (lf 3490065)) (node (node (lf 10773132750418740527108) (lf 94562295316504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 100062001102902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281)) (lf 3424585))) (node (node (node (lf 1812045835) (lf 1080971122617221136) (lf 1812045835) (lf 1812045835)) (node (lf 131953073684624) (lf 1080949679992766492) (lf 131953073684624) (lf 131953073684624)) (node (lf 119311441748167) (lf 14966161420) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 134151828045866) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 1080971124630487086) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 13422362688) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 15571083368) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 120959835799626) (lf 2105535) (lf 2105535))) (node (node (lf 87971467575444) (lf 774698305040252944) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723839311925) (lf 900814489111822380) (lf 68723839311925) (lf 68723839311925)) (node (lf 136905372803303) (lf 828755793682972684) (lf 136905372803303) (lf 136905372803303)) (lf 3260709)) (node (node (lf 10847144907794593103878) (lf 1116991671687872536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829174300683) (lf 981886979791339578) (lf 58829174300683) (lf 58829174300683)) (node (lf 7852679251) (lf 8560280123490093989908) (lf 7852679251) (lf 7852679251)) (lf 3490135)))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 129204227498123) (lf 95667980976156) (lf 129204227498123) (lf 129204227498123)) (node (lf 12322920488879339913230) (lf 109957605916744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528305913909) (lf 90167201726500) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973575) (lf 13087653934) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 136350985551916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626072694859) (lf 11140849702) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 1044953872751984690) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 113262784577614) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 786516) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990887) (lf 6272631650169745866760) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 1044953874362597450) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 1116971880478834704) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 9150512897748741242926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1126030764498567338) (lf 13288128524) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277107))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 774704904257503260) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 981902372954128470) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 7305676356389798494246) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9346855575561) (lf 14631329882) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538930286629) (lf 109963242962996) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 12348809272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 134152767569976) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 1080983770423492698) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 972878683709046792) (lf 16443580645) (lf 16443580645)) (lf 3482023)) (node (node (lf 6509830161) (lf 524312) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 1135006070465888308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 90169885884436) (lf 7449731119) (lf 7449731119)) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452267) (lf 9297996768450533867548) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 122606552645644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 972878685990748202) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 927848737165393964) (lf 5570256915) (lf 5570256915)) (node (lf 134702322573461) (lf 131953610063926) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321693) (lf 13557555274) (lf 6510321693) (lf 6510321693)) (node (lf 140754468896988) (lf 127557845188668) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 837764092986343468) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 747687700647411724) (lf 16577781927) (lf 16577781927)) (lf 3293461)) (node (node (lf 88255274414894044026257412) (lf 1116987273641295896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 180324806475784) (lf 1080963973644025910) (lf 180324806475784) (lf 180324806475784)) (node (lf 1657386792662171752) (lf 1098959680723976212) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457359))) (node (node (node (lf 5033517067) (lf 107214866432024) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1004403881905946644) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283609) (lf 1044928579286925354) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46731190542357) (lf 927848737836482614) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 14630469696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 16376127604) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 14497235026) (lf 2056383) (lf 2056383))) (node (node (lf 120957017759892) (lf 9297933711458680799248) (lf 120957017759892) (lf 120957017759892)) (node (lf 33538661785629) (lf 927836087681400876) (lf 33538661785629) (lf 33538661785629)) (node (lf 136905372803273) (lf 118758664650764) (lf 136905372803273) (lf 136905372803273)) (lf 3211559)) (node (node (lf 127005875298439) (lf 1080963973643681816) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314768011) (lf 109957605818432) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 7305676355290286866468) (lf 7718199347) (lf 7718199347)) (lf 3490139))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 5637668888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 117653516222528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 97867541135396) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 131954482479128) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 98967589650476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 122610043224084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 11945869362) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83418980840616371454885892) (lf 1080971125167358006) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669463) (lf 113263120072776) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450695200) (lf 134155385634932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 14765719644) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 810727104206766096) (lf 221199) (lf 221199)) (node (lf 95509714830349899516968988) (lf 1135001672419541036) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1117024664621465800) (lf 1098976173398310924) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893165199) (lf 981894676372734024) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 14496858148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 13087752250) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 11677466670) (lf 1482805) (lf 1482805)) (node (lf 138003542139091) (lf 1004403883919212594) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 118759604322360) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 113262784675918) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 14362083414) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990851) (lf 738665112927502344) (lf 1990851) (lf 1990851)) (lf 141304157634800)) (node (node (lf 1826959) (lf 819740897712504856) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 7379535397975390371892) (lf 581699) (lf 581699)) (node (lf 8389533805) (lf 15570108428) (lf 8389533805) (lf 8389533805)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 11611226276) (lf 7379508363183486566428) (lf 11611226276) (lf 11611226276)) (node (lf 63227757748243) (lf 1117024657037197408) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896983) (lf 111061815083046) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971784712) (lf 16107724912) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325255864341) (lf 12080382004) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 105015709368376) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 990893080339775544) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 1117024662070427760) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 6715425585324827770924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 115457848393736) (lf 7986815079) (lf 7986815079)) (lf 3293449)) (node (node (lf 352291) (lf 786456) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 1080962874132299828) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943823) (lf 6789203541226405904404) (lf 16040943823) (lf 16040943823)) (lf 3522881))) (node (node (node (lf 79174032212100) (lf 13087408144) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 1134992876326354972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531274456545771540) (lf 14965768204) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 70926621024313) (lf 108863060230186) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 113262180548666) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369885) (lf 14966997074) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 115462009143366) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 102264245534736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064504349) (lf 900814488306450476) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642341) (lf 891802890870751244) (lf 66528037642341) (lf 66528037642341)) (lf 3359007)) (node (node (lf 1026919682631049378) (lf 837768490630152216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638143177) (lf 102261024358458) (lf 15638143177) (lf 15638143177)) (node (lf 16175194345) (lf 120956211920916) (lf 16175194345) (lf 16175194345)) (lf 3277139)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 138546787123224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628045) (lf 131948912312384) (lf 7315628045) (lf 7315628045)) (node (lf 16309182643) (lf 101166076067876) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 89620667170844) (lf 1946296333) (lf 1946296333)) (node (lf 133602945179827) (lf 109962706092076) (lf 133602945179827) (lf 133602945179827)) (node (lf 136903762043081) (lf 122606552842276) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812360920) (lf 111062620389426) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 963877535123947578) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 74770817318920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 127558113624156) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 837748699823554576) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 1135001672419639340) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 118759604289548) (lf 7315742763) (lf 7315742763)) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 131951865233436) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174932113) (lf 1135020364117213262) (lf 16174932113) (lf 16174932113)) (node (lf 139104933028021) (lf 134151425392676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222795) (lf 1597504) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 117659421818926) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139035) (lf 11946156082) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 108863999754296) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 131954482479188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511056563710617616408) (lf 14630518874) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1876069) (lf 765686707470549000) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 2214830097) (lf 85768349646872) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 900818886352961588) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 1044946171204288524) (lf 8389500973) (lf 8389500973)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 9297969746852769595420) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020455122562727954) (lf 122604673400840) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 891803992932794406) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319057) (lf 16912769148) (lf 1319057) (lf 1319057)) (node (lf 64324987297813) (lf 102266795671606) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398294557) (lf 1826876) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 13556596796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 810727101253746704) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 810742496564248620) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463)) (lf 3244301)) (node (node (lf 1400995) (lf 810742494416699416) (lf 1400995) (lf 1400995)) (node (lf 8486466157489772093634) (lf 9298239976024551850036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040714415) (lf 828743699323617300) (lf 16040714415) (lf 16040714415)) (lf 3260743))) (node (node (node (lf 109960827576454) (lf 963877532305375248) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174653585) (lf 9150512887853136592924) (lf 16174653585) (lf 16174653585)) (node (lf 47834326425623) (lf 1826828) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 120957688315946) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 131953878499386) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138553297944732) (lf 14967079004) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 134153707094086) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 9664462864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 1080958476085624876) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196222757368004680) (lf 11140382732) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178789)) (node (node (lf 1368103) (lf 981883680853491736) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9298059835337991585850) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 972886381095862292) (lf 1974505) (lf 1974505)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 136347495694360) (lf 129204361732267) (lf 129204361732267)) (node (lf 12322920488879339946054) (lf 1135039055815114816) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727329415253) (lf 9002839860469435924516) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 80999653353768227677749252) (lf 11543273516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 119858310889516) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354006221000) (lf 122610043355172) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302006923448) (lf 127555295051826) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237015) (lf 1116999922454822970) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 136353267253326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 666607515668217864) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 134155988795496) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 1116971880478670864) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 927837185984954414) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 14496006156) (lf 16846250187) (lf 16846250187)) (lf 3162419))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 6862963500321660567580) (lf 59927477723179) (lf 59927477723179)) (node (lf 16107815056) (lf 119853210615892) (lf 16107815056) (lf 16107815056)) (node (lf 9298276040563618513076) (lf 118758262538276) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892968591) (lf 14362001443) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 1099000916571226162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 120958627840056) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 1080981571400237142) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136351858475188) (lf 16643981408) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852630117) (lf 97865662087176) (lf 7852630117) (lf 7852630117)) (lf 3293443)) (node (node (lf 4362346521) (lf 12080021528) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768226848834) (lf 98962489475124) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211047) (lf 6567779561946705330196) (lf 7584211047) (lf 7584211047)) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943849737030778894) (lf 7379535384781250838556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 122610043125768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 801734199408476202) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 810742495423397932) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025331) (lf 12214501430) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057749) (lf 13289119814) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468946164) (lf 15570108476) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550627467) (lf 79171279847440) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 9297969755648862617644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911047) (lf 81367887151116) (lf 16040911047) (lf 16040911047)) (lf 3178773)) (node (node (lf 10773348927599370608674) (lf 900814488306286616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466157489704943750) (lf 1080963973643763766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186217) (lf 9932603412) (lf 70926084186217) (lf 70926084186217)) (lf 3391821))) (node (node (node (lf 2885787659) (lf 1597464) (lf 2885787659) (lf 2885787659)) (node (lf 131953073684624) (lf 1134992876326518812) (lf 131953073684624) (lf 131953073684624)) (node (lf 135804250415315) (lf 134155384815628) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 891806191956049962) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944596496403) (lf 878304193998700596) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 13825065024) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 1564780) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 127556905664586) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084564) (lf 774698306382430224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221912093) (lf 7896107278036934131756) (lf 35738221912093) (lf 35738221912093)) (node (lf 136904835915977) (lf 93462515236876) (lf 136904835915977) (lf 136904835915977)) (lf 3309861)) (node (node (lf 10847144912192639614982) (lf 1135006070465789976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 9298140900131284402234) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 747687705345048612) (lf 7852679219) (lf 7852679219)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 98966515908636) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1080973869248577608) (lf 13893198023) (lf 13893198023)) (node (lf 68727329169461) (lf 1098968476816998436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154255887) (lf 12080930868) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 138550008840236) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033349713947) (lf 14966636582) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 1098997068280528946) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 963883583041880142) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 16107044948) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892547) (lf 6567779555349635563528) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 1044953874899468370) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 963849491537641488) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601592) (lf 819754092523339828) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584194667) (lf 13556596748) (lf 7584194667) (lf 7584194667)) (lf 3309875))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 9297933718055750565916) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 1080981565830070358) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748852) (lf 765703203366191142) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 18143082815497) (lf 1335392) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286613) (lf 113261777895476) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 14966784056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 972886383511781432) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 1135026965952036954) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241445) (lf 9127297032) (lf 15638241445) (lf 15638241445)) (lf 3383707)) (node (node (lf 6510092321) (lf 13422362648) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 900818887963639860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 8117306064141126238228) (lf 16175194347) (lf 16175194347)) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3473791) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 900805692213428252) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045651) (lf 122606955347980) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 828755797172748330) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 981891932693938220) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 136351656640566) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 13556768842) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 14496399420) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 702640712344371216) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 7379535393577343860780) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 765702099425329164) (lf 15503777959) (lf 15503777959)) (lf 3424537)) (node (node (lf 99517413499013) (lf 1135001672419213336) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270279) (lf 1116992771199860790) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200723052) (lf 108861583835156) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490127))) (node (node (node (lf 11476787339) (lf 13086752792) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 1080949679992864796) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415255) (lf 122605479100436) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283577) (lf 828760191998033970) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46732801155093) (lf 107214598209590) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 786496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 16375513183) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 120960372670546) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 6641611572038928285712) (lf 270363) (lf 270363)) (node (lf 68723570810925) (lf 9150512896649229615148) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150666052579048063176) (lf 1044928579017981964) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227943)) (node (node (lf 819750800901554310) (lf 1116992771199516696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173398212802) (lf 1080973869248479296) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 972870989006585892) (lf 16577896691) (lf 16577896691)) (lf 3318163))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 6442975256) (lf 1400875) (lf 1400875)) (node (lf 7315628107) (lf 6443139136) (lf 7315628107) (lf 7315628107)) (node (lf 16577880243) (lf 972875387053162532) (lf 16577880243) (lf 16577880243))) (node (node (lf 909820593553129611) (lf 13087506460) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 92487031319405306755432466) (lf 100067101294636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571222) (lf 1099000914557960212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 118759201669170) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626131) (lf 1135014320695902262) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 13422461000) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 666607512983797768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 15571026024) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516123) (lf 9297969740255699828752) (lf 516123) (lf 516123)) (node (lf 1564735) (lf 963864884700430380) (lf 1564735) (lf 1564735)) (node (lf 1117024664621449416) (lf 101159096745996) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 10469670940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 1080973869248675912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 120957285662756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956871) (lf 524323) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 109962840309806) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439131) (lf 122607492366386) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 990893079265771576) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 131955757547606) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819)) (lf 3162371)) (node (node (lf 8191210140627507527822) (lf 85766202163224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 837768492375031860) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 884748) (lf 68727060930605) (lf 68727060930605)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 810733700471226396) (lf 1433647) (lf 1433647)) (node (lf 63228026183699) (lf 1135039055815114848) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896951) (lf 14496874534) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971768328) (lf 16644333688) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538661720085) (lf 131953475846196) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 1099000916973879352) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 9003002001051137835064) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 702640708586242064) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 6862999537914772619308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 14496628744) (lf 7047274567) (lf 7047274567)) (lf 3326217)) (node (node (lf 417827) (lf 16107044888) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 1135006070466052148) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 801722101559345172) (lf 16040943791) (lf 16040943791)) (lf 3547567))) (node (node (node (lf 900799099506311300) (lf 878297594512916496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468561) (lf 900805693824106524) (lf 11745468561) (lf 11745468561)) (node (lf 12544308438262509879316) (lf 516108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515496) (lf 111062083518506) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 12482936890) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766813) (lf 1769567) (lf 139103053766813) (lf 139103053766813)) (node (lf 909375) (lf 14497136710) (lf 909375) (lf 909375))) (node (node (lf 85837127663781805736280084) (lf 9664200720) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 927836086473326636) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642313) (lf 118758261948428) (lf 66528037642313) (lf 66528037642313)) (lf 3440927)) (node (node (lf 1026915284114751620) (lf 98960341893144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 1080966172667019322) (lf 14564270217) (lf 14564270217)) (node (lf 1974511) (lf 127553281785876) (lf 1974511) (lf 1974511)) (lf 3342675)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 109957605818392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 182526178721866) (lf 136347495694400) (lf 182526178721866) (lf 182526178721866)) (node (lf 9224480056519836713138) (lf 972878685588095012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 1080971123422527516) (lf 3020038157) (lf 3020038157)) (node (lf 102816485367955) (lf 113261241024556) (lf 102816485367955) (lf 102816485367955)) (node (lf 136354006221000) (lf 12819136548) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302812360888) (lf 115460666966066) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 98966516703378) (lf 981891933633462330) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651925158) (lf 138551887888456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 9126903816) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 14764834908) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 9297996761853464100880) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 9298276000423524368428) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 990893079265738764) (lf 7181262891) (lf 7181262891)) (lf 3359023))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174882961) (lf 963883576398102606) (lf 16174882961) (lf 16174882961)) (node (lf 136905641205941) (lf 972886382169604132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892706443) (lf 13423370312) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834789) (lf 11677728814) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 14966734898) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 111063023042616) (lf 16846315739) (lf 16846315739))) (node (node (lf 13745439023113) (lf 138551552344148) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 131956025983066) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315726437) (lf 93467615510536) (lf 7315726437) (lf 7315726437)) (lf 3227907)) (node (node (lf 4362346525) (lf 1116978477548142616) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 927840484519837748) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630956) (lf 127557845188620) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 819740898383806492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361377491) (lf 12818907144) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 118758396756006) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 12214337590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389369947) (lf 14967046204) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 14093533244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127515) (lf 819734300642705424) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 8043591158634331406380) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577798375) (lf 891787500258377736) (lf 16577798375) (lf 16577798375)) (lf 3375377)) (node (node (lf 1466531) (lf 819749693805658136) (lf 1466531) (lf 1466531)) (node (lf 7896134315035445444742) (lf 837769590544482358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855513644349823500462) (lf 101165002326036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293511))) (node (node (node (lf 109960827576452) (lf 981891930814890000) (lf 109960827576452) (lf 109960827576452)) (node (lf 11678351504) (lf 981870486714220572) (lf 11678351504) (lf 11678351504)) (node (lf 12618104422856248672278) (lf 14967046156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554777) (lf 127554758180906) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161436819) (lf 981891932828155950) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476296204436) (lf 136351925076026) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138553297944732) (lf 15570821224) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 115462277578826) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 136349106503696) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 1116987273641459756) (lf 35738221977645) (lf 35738221977645)) (node (lf 13282196226605860044872) (lf 891803990382395404) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3195173)) (node (node (lf 30239724199943) (lf 98962489376792) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107553867) (lf 9298086856935755857978) (lf 6107553867) (lf 6107553867)) (node (lf 2105585) (lf 8117459186528457113620) (lf 2105585) (lf 2105585)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 138546787385368) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322848423038629232654) (lf 1135043453861691456) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727597867093) (lf 118758262145060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 11543511084) (lf 133602945163411) (lf 133602945163411)) (node (lf 16644776136) (lf 1099000915631702052) (lf 16644776136) (lf 16644776136)) (node (lf 9445854496202495295672) (lf 11946262578) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1677910035) (lf 1135014320964337722) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 138552290541646) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 81372987424776) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 16375513196) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 1134986279256588304) (lf 1269911) (lf 1269911)) (node (lf 35738222010401) (lf 900815589428756526) (lf 35738222010401) (lf 35738222010401)) (node (lf 16846250155) (lf 127550328635404) (lf 16846250155) (lf 16846250155)) (lf 3195187))) (node (node (node (lf 90169886703749) (lf 3178869) (lf 90169886703749) (lf 90169886703749)) (node (lf 59926403964941) (lf 774704902110019612) (lf 59926403964941) (lf 59926403964941)) (node (lf 131955221397648) (lf 138546787385428) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135043461982863540) (lf 1098997067341004836) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7600842263877932630150) (lf 14362001475) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 102266661453876) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 122607895019576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 127555697705016) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428896601853558792) (lf 119853210615843) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16644513974) (lf 16912449632) (lf 16644513974) (lf 16644513974)) (node (lf 7315693605) (lf 9002812823478508863496) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 6509830169) (lf 12214255640) (lf 6509830169) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 1080962874132135988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 6789140490831622602772) (lf 7584211023) (lf 7584211023)) (lf 3309885))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 837755299040804892) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 1044909887320743944) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 828755793951522858) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422740499) (lf 878304193461829676) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 117659958689846) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332555767837) (lf 13288333382) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468946140) (lf 884796) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111115) (lf 1116971880478343184) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998013082) (lf 819749694476828716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 9932275724) (lf 16040911015) (lf 16040911015)) (lf 3227925)) (node (node (lf 10773348923200854310916) (lf 927836086473162776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1116992771199598646) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323242088) (lf 909808493555843092) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359055))) (node (node (node (lf 5033271307) (lf 107214061027352) (lf 5033271307) (lf 5033271307)) (node (lf 16107552912) (lf 963856088607408156) (lf 16107552912) (lf 16107552912)) (node (lf 119311441748119) (lf 1004392886789505044) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 118758665191466) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46730922074131) (lf 878304194132918326) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 688192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 884831) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 13556875338) (lf 2056431) (lf 2056431))) (node (node (lf 120957017759898) (lf 774698307187736592) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723839311917) (lf 8043681230626878980140) (lf 68723839311917) (lf 68723839311917)) (node (lf 136905372803301) (lf 11408850956) (lf 136905372803301) (lf 136905372803301)) (lf 3326245)) (node (node (lf 100617059360903) (lf 100059853537304) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1135009369001033786) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 6789167521225479897124) (lf 7986896947) (lf 7986896947)) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 129204361715851) (lf 100066027552796) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714443) (lf 1135017065582329928) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389332) (lf 108862657576996) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301739535) (lf 13087703092) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 98967723868206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357961242) (lf 12819185706) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 990889781804892210) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838659603) (lf 981897981551394894) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558553) (lf 16643981396) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 90169080578056) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 120960775454812) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 10469212184) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 8855256909476329340980) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389501035) (lf 14093533196) (lf 8389501035) (lf 8389501035)) (lf 3326259))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 6641611578635998052380) (lf 59927477723149) (lf 59927477723149)) (node (lf 47834460741651) (lf 1135024762163822678) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023543) (lf 97867675353126) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 786499) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 12080283700) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 909832140437930040) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1044953873154637880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378251) (lf 131954482479200) (lf 1946378251) (lf 1946378251)) (node (lf 67624059232307) (lf 6641611587432091074604) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443547813) (lf 990866690986704904) (lf 16443547813) (lf 16443547813)) (lf 3178761)) (node (node (lf 10805813393) (lf 13825064984) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 9298059832039456702516) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 9002749779680795328532) (lf 16175194343) (lf 16175194343)) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 85767544635420) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 122607492284428) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 11408998442) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 94568939520044) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 138550679928886) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 14966931530) (lf 8389369941) (lf 8389369941)) (node (lf 1056879) (lf 134154915053628) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 94567664025616) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 7600896322462261133356) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 828752495148040204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073)) (node (node (lf 125906229502117) (lf 810743593928343576) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 900822184887844922) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200723048) (lf 111060607123476) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539279))) (node (node (node (lf 13624270987) (lf 113262784528408) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 1134992876326617116) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 12819005460) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 101167015591986) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46732801187861) (lf 963877534855512118) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 16107044928) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 16376389748) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 127557442535506) (lf 2023647) (lf 2023647))) (node (node (lf 270359) (lf 6862999522521609830416) (lf 270359) (lf 270359)) (node (lf 68723570810909) (lf 9298086849239174463532) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117024664621465828) (lf 1098971775351734284) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309863)) (node (node (lf 1035927981531652258) (lf 102258876825624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981897982089117834) (lf 1135017065582231616) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 765702103854563364) (lf 16846332147) (lf 16846332147)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p30240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f281dc04b01623e8281cc55b0aa61a3a81bc04700a60faa81ac0530aba0f52058c0b1015a0082819c00f0a2a079a818c51d002a3e82817c4f30e3a1412797c1551e5d409638e84d701f6402c7d29024a05b3bec2308de2a0572bcc4de831f15a1115e1d78456a0530dd426b901aa04f07240198fe50a1e079a812c1af06be05040b3502388c23bf2810c4611dfd407e0ab80a5034d407638a84f7203210f43fa87f710ae213c3ff87ef0a0a05fc237501b837a3fea80cc1470d4a10f424f50178d5a0d4a80ac21d06a5388e7118dbb08be389a284c4f30a11404e27e848ea023154c2c1500f8b7e16f4295500d9006210e4228842a01713cc0d884d70a09402680489bb064226da804c32b06462b3a69fc875065622b2683c887115a230468388a49a2306bc5738b1b1a0f0d7c7fd415f82be34440b081631a0d344668c815d1a2134562a9857e82bf3454686815f1a7d401e023803100c9401612b822288af183422b4add95ba2722801c14b02e5400639086d488af03bc22b4fff8e423e247f0852a9ffb0fac20e83d49ff713cc38e85051f1e0e827fcc3ad0b3214aa7fbc51d002a080a1aac39106a93fd6019804700c93fce2c680750a1a083440b878b8f721e2a56ecb01063e2b727f8c0e508b13fbe007801500c93fb6018810d1fd7004c0324fe989fa124a7f3c15506ad3f9602382029fc713ec27e84529fc3156c2ab87069fbf08441a94285838e0a127eec3af01ca115a7edc6ad06a93e263908f889fb30ebc22b4fd78a8e00fc2b68063103e1d163fe87449fab00c40354fd38396154c0ff435787220d5a7e8c3910d5a0d5a7e7c14d02ed3f362cc8085044d27ce03a858d012a27cc7e44fcb8b96171c2954fc9838a01d41074bb987d6108c1ea4ba19e0e0f647734b9d9b46369c2038d9c93e71e0c3a449e3863a278c4f98b9d06562e824f9c31f06462ee24f1c31d13e6278c19089e6821700d40854fc78dea1bac34a48118e1a1b22204c4091e1d1e3e1c885ff0c060d4a03dc1c500f6083a3adc7fd0eb517ae2f585e50e0d1e1628c851b0d711d4628885130d711cf62ae873c823b06ec38c84f30b720e3c04e833b0ffe201442b88310eca1e3c42a8751105e3f1412980c3018a17742ef82070a9200f403a80250b1a14bc10787890f0a1ff441f873510221df4002850d03ea0474323818b0dd204f434c83569f8b16e41c7809d04a120b6426884f10593f0e388839e8a0f13cc38c85069f6707241718fb29f8307142fa833d05063d241054fbf8a6e16340e280751efa08343c1876c9f7b1e543aa4fbb9f461c7c38346758cea1a1c3834fb984ca01fc05a84008f2b21243ca4fb78b5216945c64fb583920b747d9c03503d138b671685390a6e3c5a716ce2b0a6a38b27d8c0ef08b50be61c682f89f1b0e247c642018396014c12f8200852f00845eb829706213ebe0a7814b07fd3eb627e8f3d004205240d34fab8f763ea642b878e9f4f13cc28381651f4b20043b0c84f0ec13e8e35486a70a553e860e582008e7b072c39e4f9f8b2a10041fe80190d5e14aa7cec53b0d0215fa7cdc6ab09ce1b5a7ccc14309413e5e2dc85de9f2b139c36c4f938e3e1c1c35385950a553e4627981bd1f1a141c7c7c7c3100f20244034f8d837a0e8a7c5c3910d6a3e262de87069f0f13ec1c886b70e0d3e1630680ef053d05ee2fe852b0c9e18e20bcc179031a05ea7c1c53303b13e060eb8f7f80c2212e3b7874190961d0234bc6ad0e0d1a4e34b86ed0d253df60e0802d047a076a7bdc0cb00c9209e41f88269ef31b043114f778cba04ac1884f75819601a27b9c46101aa04127b8c539059a076a7b7c65d0256121a7b6c1b1031614143b288570ffd3dae3b9875990521d62089c66d0cf21c1a087c53d03c901be089800b021d01b6037800700d93da61f2857d1ecf19cc34287069ec70eb47b14f6581c2042a7b1c599010a10027b0c6b506a5038607080df034d1f962b687798fca1de236dc4ff0b9a109a36cc6d90dd61b6a79dc1cf05b63cea3c0ce27080e388239cc7390f011f3e3bf87c98ffa1f3a394c7290f913d7e07181109ebb1f243f2c84910311e0e42487828e671ccc3f2481b8a8e0ee2396c72d10353d6e072810c9eb3005c086479b8e661e6a3e5c72d0f95078e0e482dd03c53d5e29e81e69eab0f7c2c0477b90961dea7a9c5ed0b013d460128d629e9f07240f14f4d8e2619a20f3c1c903cd3d2e42487789e931e647a3c83f0f0907ae0e481ea9e8b15242b64f43818e3d064028f3f90621d4279ec125025200825ebc12702460082505c6ab029e12e24fec09d01891cf6029820287430e241d0473b8b721c6427a809d0376141c3ff88050e7a1cec3fa8751105e1284061840b0bb927de03e8259045118f616980e3053d18de31e85130c6d0c764fe8a0b06520c744fb4a0b93fa2f5c18d8a0a93fb0c9c18c832513f93cee0718603053d3ce60c7819702ed3cde75a84091d5d3cd60a5814f08053cce757840b1d713cc62058ed68c3f14c4331861e9e5b1bcc378816f02e2069a795c191033205da0ebc1c103ad3ca67958f291e5a38741548e889e5f1bcc375821706ad3cae79582bf054e0aec7044f2d855a0b0c7014f299e523cae79582b305923802795ce15055e3a0a794ce0b1cfa0adc7554f278de61bc4792c04b009e069a791c1bd073d) (ReplayFast.packedGroup 6 0xdb41a350d18c023f723ecc7f70fb1433e0a68fd0a18316e404e87ff100a3ea479f882f1f8a4304061473b828e1a9439d50cd8dda1bd436b50cb8d5a1b5a864c0e50221195632a8706a18f0fbc862c5bb0831181e3038706a18716ec12850c1846e177285fc56d217b1cb43b750bb8b2e08a2845c379211542e637e8264a16f1c3c82950b586f2427a1a3c69d068d42ce38883a10d961ef641d87bca163017406250afa0d21772856c509209a04e284bc71b212d42660c29098a157017406390a99e821422853c6a507de1282852c2150b35428e5eb8312a143028c20d509f835e13747fd509d8d6e12f284dc64b024211c284cc3a12102030a84bd085212b20d42ee50939af608f473b5091828e1282847c0471f4142362a98fa0a1171c441d05089829e12ea843c55d07a51b7e7d482508bc303ec0b345db8bc21b7c2ed5085835e420e38d83a0a1031d4c3e1507f837a41f638e83a120f71f0c83cc8070a1141de38e83a0a0eb00cc0f45073900e1e4a838cf3f018941be41785dea0db05040b44fa582d23e9482948358f8a20d2835c033203d41a68308508a0cf1d7c3e15065887a127a831d05320c3201c419474f8fae1d3a82fc0cb00d941762dd8252a0b71a6c24f5059a0a6415e365905590762002825c7c3100e414a822c78b0ed540ee01a901f8a7a07a280ec7370ffd3d0e0dd808f1e86414a80cc043008a069a80ac7350ed140167a190349fff062c40b4ffd802201927f9c3bf091120fe34d883e9fbf00cc7a74fd78e1e3f0e26e90528f5f1ebc4054fc181de1834150411d872204727dfc1cb1ffd3e4e1d68f929f730eb47fe4fa7838a3fca14bc393052d3db62798f6c8e77130c39d4f9f8396412a7ccc64120393e461ec8fd69f1306c47d34f8385663f027c0c3ad1f713dc60148f809e47072c81d49f3846e27ca282c7150a0934fe1c48f9095bb0e4482249fd89f6407a430c4f52031217e1ca90148813102c204485d8d523e2242dcd3f1191215e0e59004909f0e547ef484da0122b72424c3891f85211611e8fbe907f13d47cc481b874a206a418c02f1ee120260e08f828ffb0eb47cf4281838e0a020e9c1c103a50e8e1c483a284a30e3c128420b838a082a107c1c5041d08360e2820c8ff706e44fe43b5874a0ed21ddc3a507750bee1c682fa83eb070c0fa41f3838607ca129c38f04a509361c7824c85ef0e3417b4255871e0952127c38f049d07660e081d883ab07040ea41db8382076a143c1c7050d0a0e0e382828f8f0e24791439f87120e7a1cec38907390e6e1c4839a88970ea422543b7874a0eda1dcc3a507710ef61d283bc88930ea422444a189ea128220cc4f908311d9e3e387668f8b1f1c3e247af8f8e1eba3d4c7c70f51062e404818a8ec720243b147dd90121f723dcc8090ff51d4e40487528ebf20243af40058f7200123bbc7b90eed1d1e3dc87468f3f1ee43cf47358ffa1cd2417c831105d1f6e41887da8fd721143f547a1908a1e823f8c8450fe11f4e42287d29077213c42647f7909e1fda3f4c84f0fd11f5642787d48f1b213c3c6481390ae204a39bc8570e6d1fd642b87f48fdb215c3f647d790ae1f5a3d6c8570f591e8e42b87a2905320a441d47b590521ed23d5c8290f551ece41f87b28e9b20fc3a6480d90922032393c8490e4d1f8642487e08dd32174374485990c21ba242ac8590dd1205e42f86e8902b216c374481390aa1ba2286c8130a19203e407850c901b2034286476b902e14323b4c8150a19062e3b4818a8ecf1dac0c547658ece062a39bc7650315001639b80048e6b1cd400247318e620012397c72f00091cae39580048e4f1c9c002434587160d121a3c38b068d127e27a849e88df13dc237447189ee11c220bc4f9082d105627c8414883713e420d444d87521132829c4f30a09140627985008a0713cc281503f839a40fa817c1bd205d405e1c890169fcb072c7f24ff9839a3fe27edc3911fb53fc61d78ff0a06b06ec2834f8d8e3a3e3203dc58f00f53ebe1d68fae9f6318347d84f7d8a6e3df2087c1c9021d3d861c88f609417139c50541e3806a078a132c39504c907a60e481e883cb07240f2442789fe109a110c1cd044108960e682248447073411144b589f612d2202c3ad08090ffe1d683fe87fb0eb41fe463d839e18f2187c393061d0c4e1c98312862b0e4c18a4453875e114a1acc39106b10d4e1c8835286a30e441a842038396080a0ffc1cb03fd08160e58204844f073411349f7839a27da14dc1cf05350a7e0e7829e88b70ebc22d4455875e11520fec1cb03f90f4e1d583d2891713f4245448989fa1222243c4fd090d0c361c9830c86230e4c18842a3839e0a8a14ec1cf05390a860e782a08453073411443d587560f521e8c3ab07a10f361d583cc879f0eac1e74401875a1002201c3ad080511661d78458890713f4241448589fa121225ec4fb097912e627d84b8896f13ec25b44bb89f612ea79ac3ad1e693fde1d590349fc70ebc7f14fcd839a3f32294c5291fed3ece29f8fb29edf13f47b74f85839e3e127bbc3931eed414606982851f7a0412827c135209b200c3aec8450eb9412e39e82030aa60faa100c55d0401412626a901aa08f14ec2bf851b0c691fce40487f28f4b21143d2504584220d42821c14d02e541060fe81ff000e143c0f4503f84b201f4112503d8eb6)) (q (ReplayFast.packedGroup 6 0xbea902c549007a07ca41ec54707b200fc1dc4209859608240ae883d0eb63dca901c58d046e3f2278cc3d91e31480617e8202a3ff1ab436a41f58a9207d28fec54707b215b28fdc0cd034d47e63bd872aa3ef0bf414f4c1d8b4a30728fac6f50dda47ce31886d4a27b197489e51f18a22143c20e83d123df004420051ed805a00a468751eb842e05541a8511d85b644728f4c4a31fe1479e3ca876ca3cb005c11451e3835e4382000c001050d47861b08b48a3bf1a0c31c4bf597ea2fdc2638a5aa3bb0cf455b51db850e1e7c3b551d98f2a1ec28ebc71723ab19a4423c8470f8a0e8a8e9c3e700d947463938754a38f0f7c2be51c587220e4c30182d9053946d616891749ef30e441c982d72219017e01e813100bd082623085f31ef107c60f88209101946be18f8aa4a34716342d75161872a09da804c23d03ad34062a3856a99df0e4c19b4cd58c023f6264cc33d193d068e64c91a10345313e29082288f3b19fc2be43bb80ea01dc64f881b19b5068e64c81a322c2313c1c88395072607fc28c81fd002208a40e59041054a150c2878039236a34048d7822b19de47148d18cd5197232ac64f83a507b23ed48e381c718fe33ec66480d30bea0cf4804828719b60eec3ce51cf8f921da2804c58f208a01ea680ccef22c2313c8d18cd507b200fc2a391c507220e4c1ca81fd03fe46d40088519195608a40e38c9f239e40242b68f911032009c63f8fb319f617d46805009872640228e7c3170de60e4c3808131109a31fc7d9868ea39b0c8c1958b56a35f0e4c1ca91aea39714fc17181eaa35f46bc1c9839503fa472600381e6a38b471467751c783960e4c1ca82df208147162978cf48347068c6778533191d068e0d18c988ecb1e943b251c38a8607fa8e0c391072646fe07182a2a37b17442b5516ba2d62ad28ddc03f00c5212e0178131109546e600380130221459e1c9916687771f241dd8400a36b0e441c98395237207f20d1c39107260e540d18cab236a46e600982a3236f146c0ff51b587260e540fe51b187220e4c67d91871955068e0d18cee8777104c1dc41a38346458462741a3a3463354647854707b200fc1d291a30e0a068c1c38029189633d48d883bb0eea1dbc64f87450e5a206c030856b084e46ce05c85d1086946c640482af1991206e1c883950fe7166404282288777151c01f81c70b1a08c40eb876d0eea1dbc394880d0e8a1cb440d83bb0bf617e42fb80630ad615b42db914b0e261fcc40b51af8a1e07fa680c547074a1ca4406881b0b1e163420984011a0143f687e856ca35b163440651ab8726213283cc51908011e8e83c87a68b0f1e8c2c351a98e661f3285fc533217e202269fc71d098634fa0c5c4f90146062a8d3c7cb0e55253e4a7832112a1469639a8774a3470e4c1ca855d00a608128d0c393072a3f4a8cfc57b0d1946762f68430a33718b424b5199883a3d8a1dac54707691d7e3af8134a32f1dcc4148620a32b197c19b519381de183415151918a7e079a8c7c22304424636288800903cd462e0ae8a1896b32dbc18f8b58a3130b6436a51878c060a728c2c35f1755460e12181eaa3030cf42c68fc8a2ff1d343b8517d948629041b08a4ca2f70f642a3803f077545e62a883d2a2ef17ec06e844aa2eb0e441c9829d0536144c8b9c00b03d1459e8b38332a2e317b413b516f8c023fc28b6cf41229945ae4da831f157145a61c98330a2cf1bcc1c9870106621a3a8b2c03322c714fc0f4516187260e548afc04703f945762dc85dca2b71e8c3dd46078c16181a365c69d0d95456604681ad02d1431605190c4a21f06ec04f910f0a11212e031884b03b1455e0db9155826a1d744018508a2a7056435b84b8a2131c3c88440a5814a029c0105081a1020e8a1a2c69d0689454632d8314a29f06ec86e514d83761422090c64b02420bea8a5c11b0c8211ba8a2c0e900411ea63d4880a9f6f2f5c010828b06212e268a28fb7171144de1919136a2930c8c08c91478c860bea8a2cfb70b5a311a8a1c567166545067e681cd097a02040a982270a46008289fc5a70d9944f6095848aa2771a6c82c51398c8219a289bc119225944d60a48172a2672e742048ef281d303b407481a6a2630fa42c2512f89b2136c2698a74a25b1c54856c1b72159204634d84cb102144ae0da83730e220c941cf5129872205340d35127829a0d5a892c2a5221a3ca2891cfab04a141de0de9076a2431a94848511f829a3f6a88ec6030c71161e3dd83a28b0b161428785869faf02340d68fd722373d0406150d5829a435288cc21106ad445e090864b03161e9c17c5115837642a4062501d89e6046c80e850883eb00f40fa511380ba04e2888c1b11fad443e20c87db10094436071829aa21704ac2445109a0a6415436448598f522162883c09f013a2e6a82cc70f20b144161d783ad096d440e3b387dea2031d3c06250ff807a152480a50fd8e5a203a87dc7350f1143e635a821906ad40660189019004143de80c8064a1eb415482950f38146081c86150f18eba1efc1d150ef82b20d52876c5110a4218e2875c53f03c943a67a781e50012144411250d7842e435a873c7f11005439629d8638a1c71fdc40050e1874205a486fc7630f85437604f80c2a1b700d40f450d98fda1ffc28450d78526008286ac2111fa10d1e0a08346a1a705240a58020868f) (ReplayFast.packedGroup 6 0x3dce2308f72a22f13dc88b501d836e4072855c1b321553e9e11b8fa6852f149414b528989824a22282c70b0a09082629a8208a277131489d484b8582212a89fc70d227d3e061ca8f80a52706ec949526d898e49b2804c02d2011328e0178ca28d2f0e4434b521f85c245a21c7c02b243d062e1c7818aa30308d48c050c78146431a853c147214d3fee0dd8ffaa08307248205277846e4aea8b3c2dd22cd42161ba9084a11700a493b485f835e422a418c6b510bd07060e088308f8f1c743e352bf80663d5a95ec0f317e9282e27d8a0aa57701d4106c58d04194ae62518402a56f130481752b580620442885c65d22154ace2a6854f0e0d4ac630182d50c7148562a99214a55f190c17c52ad842248aa955c14f09714aa602883cea54f1644202404d809a069a20bc09f082d05d60888174a54b15240f951679f663ed429e9166a547181c15052a189fe02ac0d3529f836a04d294ec1cb075615747d1529b9da6101c7664a05a5364a745d880f914094a7607f80fb13cd4a6e4d38a4301fa297a94cc35b06be292294bc599010a139c20152958b8a14aa949c09d223640d2948c5a70e1a1772947c09f0b6e106a946c0830956100a369c6ef0dee1b4a945c71f0d1949b60a1926ca51321848718502a4db06c40b4525186420c7c50a521b8e2a44e286cc5f505093f9638a81b721b2452a7f1c2bb199d10de21b8cf88c6b180c31a44379fc6324c299921b086e00bc7f281d70eea1d6c017923519ca035427d8ccd058e04140ad816109d633b290dc561200b46cc6364fe5847633327f1c56117ea10dc5fa8c6d01e606540ce8ccd02e605745134a6f94de29c27d8c53f1f230b7c0f24cdf84860d5a651c2c103b1327629f92508a530b1c1608cb6886f14a421b8569858e333221bcc9d19b213f421b8ce9245e3e4221bc529005e14cc67481d924da1dbc396853324d613fc2b6856907ae174421b4c9d8a5200bc29981c119b20e9493584fd09f613fc64e8cff059a118467283af1f6211547f18caf019e005c009851b0be214842028cdf200a314c7f282f11f420a143cd850d04ae163c65150058a6607041d2803f03b21db43948727101a0fcc41e45298a52324c90d84fd09f6327467284551fc633a400580130a36144c80281e8a437068427e86ff09f6327467283af1f6211547f183110026486a294c0f319b206540ce846101aa324c64e8cff19d214a47c882df23be180c6668caf056231b40b9927b82ba28727c8cf910a5e33e28efc53f05be477a7c8cc53004e32f47f481310cbe3e42294c53f039210ec0d0819d0dfe00cc02391cb18e245940f38ccd062232bc07882a50a5207f42fd80210426328c636927b19f14a1e3e48774a5071b54276525185be07a266cc4fd09fe3362927c0cb1fe9472e16f9164a35b0bf414f8013240140161018c73865e124a638c53f05b241d2631c6f109fa1bfc347849298bf1a0c7f44c5998b20aa415d8ca698b332dc1578ca498931d1c3e84bf597ea46cc62c9251250e1bc437f8fb30d1e312262ec1bb200931267f48c6e9887071429791ac97eb1be437886d723662fd46388c730d8a31925fad24f236631c437886ff006a2fd48e581e30d1e33cc0ca819d09f631d463181770cc6312462184c715012fd601a86f9032a067427d824318e20d5c62e817718ca2fd419e8c5f24fb038c16b82a10a2607a2927d1b318b148de06e85fb23b546ce6418cf319f249f494492370a5e493c27d84ff194649ac6748ce5038a01d411b858d07524a0c3a4882324c213a42758c530d76056c01285af23660252944c40d19d94a1e29f8fb4a50b17ec06e927a9ee300f47b852838b1a1e0c40692030bf617cc19d8caf24b633fa940c15b09d549fe06580311fd6044293eccf90816337a93dc33d2441460e8c18356a4f3068437f82d706222132932c2c924c949de29981d6a4eb06f438e83a31f1e40ba919c195033a13ec919527389fa1242938cd050cc6330a937c3e720bd440e8818418a22b027c88a526d89fa197c1f38494a4d713f427f85490a8e336664e8ff719b149a612b81fca4cf038c1505265856e329a21bc0cb086d498e38c925f0a05498627e83e70921497e83085dca4bb02f43b3525b8c06038c16d82a0a4b32bdc18f8ad4a4af01042a583b89ee717cc81e8f72a4ab40343355253a09e414a928c6f90de213ec36a84e8a49f13ec27f924d810a1664202524b8c060a82924c4fd09f648b2081c103207b40f431152478c0618ea861c0a32185491601a91caa48706c4920d23f20a5448e05185bb224541be83783a2a47f41842ef523d8e360e72837d06f0f811ef63de86c8a477011c0188f7aa4730bf4198523789fa13ec918410b81c6042a91ac6011fc548ce0b984eaa463039422a522f8d06124a916c3af1f61438638786cca133139404681ad0e1a0de484c90e094df29d42628a6ea4571adc0ac8356a10f014c843450589e6135430b85052453403433452278e461a5234bc7210d2d3ef67de8286a44b01040f952238d16160a699c22f1a6548861438f49240546a68d48448a43f0b2c0ae8f72a43b1aac25a521b8a36080a90cc257044a14647d052178b32100a90ac2571f41482627584f10d56482436a521389d2053c278521189d213c4907c14f097948362f787072417125c3288490a4131c7c24b520790b2))) (q (q (ReplayFast.packedGroup 6 0x6ec7d24b9d8c2e13548844409973a44cc204840d1ded3e9604684db1f494f467e0913c8bc3138c2f04fc38e163f0a9e7c5a50d954f362aa85cea7970efc24553c98c520bb29e0c36506ce29929c6c71727812e6604f809d173105b607c816c909313244245317837a14224c5c83b0d8d1f1e38e87c6817f02fc82948e18dee4e8409d900e8b8b17141df88e081df03bc22c498985124e341aa495780824c5a4a7c957129e0cac191898892af26544ab831f13154f1e1e48054a78b01d42c690148c1f0a3430753c3820e05ca9aac6f70dfa4d5212ac0a304a926964d38321134921e643e832110f14f063858c10a77f0d945ef50f589ba43d29dec28923d54eee314828d05cd4ee610b8086a76f02049d445d78b4a175a9dac02f1bc50e7e38b839ea76715541ea53b18c060a7a9d7c7150e2e3032053c0a700a94eb60148f7f03a5392e01f803d1c954eae0de81b1036e269a9d4c59304514e9e00b82a0a74b15541e653a3814e049c02a539d8a1e4e72741c2b11d0539f67558dcd057239f29d0c62920014d7e9b1935ea73f0d6c1b8837314b54dee50381ab14c12ee65dc855507d505b61b8937b21be05b29cec5110b9d451638287030dfa015424583af22894df628e937ca7271c1437b87030dde4e4a9cdc59108014e662c98224a72f02040d35395a0c24caa9c9cfe104094e464d680ff13dd4e3e1448fdb271b065c18846cd8b5a1b329c5c01107a14e262c98222a5b303ec55f48f985224b620b3c4d702cd21f643e832311f14e1e0e78314a70b433c54452538e1e494a9c1c54d0b014dee0d78371073d4d2626a9348a6df146c29085ce909313e485386a526dd04d607d81b506f2138c42487bf0f861d743b18134a3b30c9456450efa3b20e0a51ac29121dd28ce51a8a3306be2d1a7dfc7050dee1c0c37e900f1f7e07340e7937a946b0dc41ad8a34a7030c4418781271f414dee9bd8314a6ff0f74245537d8a46173a929c1b701fa1354929537b832e0d629bcc1b70a094dde0a6937585120d529b9c1cb039e0c3a0b3c1ab20a6200c400875d0ec204d60b38134a6e31bdc37786d4a6df1fdc42a536d8a9a15fa9b5c0291efe422a94ac5c92529413638586170cd104ce8268132a6cf04ac9b3913ca6d30dfc51b53678c1a0c529b2c2df0da92386470913ca6c70ebc1d5848296b347345ac48e1839e0ebc306852a91bf237c470852aa2ab0a34188504f836e03ec827900aa273046c7f2913908c245529b0c6a5028e127a9afcf3d09114d760a78458a6b71c3c9ad46c986c21a7430b86c8a4531c5430d84d324511f1e0de83710f8d4d6e26c85008c33186c30c8b20a4db06c4281880101261d84936533789124cdc241535980fa08929abcfd909791f6685387d9218d4d5625e819709154d4e07e8a26947f03f407d8a3ea6a303f49a7c1b7023231229a6c61d15914d2e30c8617157d43d687a86caa5db0cac976532581264c929a4c37325c542b608d870f21594d1e9a3832b064e27329a3c9d306522d229a2c379147548a69148500a68713640db8a4aa68314fc78b46cd8e16185c366416b81260dec07c84db02d542262739088a1c31c542844c49a09e140a5e2c2891eed29ce0958314949743d4870485994e621645254a7381f203ec5e2485981fa29ca325c03f22f631240304121871a192c42c8120a67f1c3c26a9052a67b0a24176533b887a11ba950c1bf25414ce626e837925c54cde092845882eb005c0a58174a66b0464856533385123f6a957c119255d4cc63a0872aa0db06c41b4906c897712ec25a81531fb1412e1b792e08f8f136c82587c68f471c543d1532f8c8211c23d1c1b70f454cb638c8508a6571c642805329836e4a222ebc5670bad1e8e3d1914897432e846a3532787b2387a992c0f902d54c8e2a390bea6430384096531f8692069a98ec643064619aa2ebc7190bae1422366c4df0d994c6e38e90aca63303ac0d34f33864a0c7c5a24ec79e663622362c6c50d823b1a98bc54b07794c560ac815108b14c06014908b07b200fc7bf522582560c4a05fcf41017d47ce2a5922482ff1a2c980417d8d1616120b5c16b02fa05b209dc6f70dde47ca09bc13b02fe04da0b3c18302cd4c4e027820295b7271c57f831f15b54c467e08314a4ab1c5492a530f887a3f92986c15906b11e063c08e2aa617014c7d053098d060ce297bc04f25ed1de62a492050ef215aa979c717036a4bca983c05108f60f4a982c1b70c86046438a850910061d743d28843255e04d415c86689ab316a40498d58a607124422c848a80d70024008806aa6031a0c2a052ff808e011418a52fd8e2a4bee0db8508a5f30c9454552f78606080a97ac40b08314b860de92e0a5e745248ad839ea5e30c844e752ef804e347a976c1b525c14bae2d28b54a5d303f409a52e781c60a7a972c3d91dd54b8e8178f8f0f8d4b8638e907b0f8d4b7e30c8ec8a4ab495428452dd8d06125a96dc3e900d94b660a683548baf201441785d6a5af098c2e74b63a5ae0dcc1ad8b62a5af2d6c1b38b70a5ab2a2c54e836115114b4e710840b1ac547468e88104a5a306fc0b952cf953216b459d52cd96060dac57052cb8bea034c14352c996060e0451152c7867a2a2286cc0d321b14b1654e8a1906f22a2a961cfa12583004411252bb8a26143c17e920100260a8a91bc3a9246d) (ReplayFast.packedGroup 6 0x1f743c95123a24641da9f3c43719e5425638d9095073946968d281d2a4871c6492153e581aa034c747479d8a9a1e729ebc36114414f3690992d109e14ebe20f8f62a743288c581836d15c14e3638c870f1829017e013805e841300ac1044f9989823e627f3c2171fcd4b5e2c992d6a6fb1c549c653678e264eba985c2d702154abe35393a0a2ab195c8aa525f86464aba928c65d26cd28d635b8a34a14316ec850522580522022804c537201123e635888f8a1131aac84451db8cba48928eac55d2615440e27c910297f3071c8ed4bb997f22ee28c4c5cd0b8209c275ec12b0921398e9f2932c9c7316241134df7897e49d223fc23d1bed04ce0db813288b711fc22d4df99aba398a6b0c935127610f44964d5d9aba35826bac59107f9349671c8d251b65357611f8235047635726b0cdf91ac208c46ba4df9847a37e271dc54d0b9d37fe7f884e71eb504ee065813a9bfb11846cf413b8bce04ea6b1cdfd28312b561908ad49a671c6492f932a9a172fec92888349893155c0ff413b9a1604ec0ef8c4927061bdc37786fd1ac64f5c69986d51bfe18a4759884d10b650041874d3398921bdc377919b0da9344655290c515e93126685813b03be072437b86ef0dfa358c36a8dff0c5218b48c48c4917f21ebca00830f109a4f342c88ec698931bbc68586f70dae12fc09d86d505c618b431486111bfe358c0ef81dd03921c1438186fd09263ddc42683dd04ce4df4a00824301920334a0690171a6616449469003034e26b471d8d11022a312457e8b3523aa2b62624d275189203ec5114d639ac604ea71dc9c5133e26ec4dc835f25c104ee9f38d0b02761bdc37786d50c5a4db413382450b2638ec15280b92336505475e8ba1282f2bcc586832b13794f9e6858245039a1bdc37786d50b2604ec133937d27ce4b5c316936d1c761bf47b193cd281b124c9129407909a3b1a41ac83510f93af675f8e0f1a76346c75e4e3b9a161bdc37783171c761b5c12284bf039a501c9f38430a80f22b493a88c0a7ef0a2480b4e3b8dee1bbc71d8d0b0dee1bbc09d86d5048a18a431682d5039a164c133937d27ce14ac96b855507d61bf419b8a7309254b5e2ab92d6a7e715349f8c53d0b01424e5b2927516f13dfe57992751615393e31686d49a17342c13885cd0861346e29983d9007e3dfa685cd0b1a36424c727940f0b524d92727c6f70dde393c25f86d6a6cb2a2c4d8832b1535342e68581c920661ebc13851898a7a4db26ffc6f70dde4622685cdff1a15424e9eb83e527e537fe12d82709a1709c4685889711261eba685cd1b04e2172c1238d0b07ae02e46898dff1ad237d4012803d00c21cfc7a5941723e60f7c7184dff87ae0a946ff83e507be4fcca0386310afd37fe1eb8dfe9cf7384c6c8822f1cb9346e68d93e9097e0c5c727d40d0b522bfc93a8b329a371bdc3778d1b1c7715347ce86d49a37358c6858d1b07ae0a9405c8e4e9bff38ac9ff93f7045e37fa6b1c6f70dde4d9268dc3dd07ae346c18b93e9097e358c1384df9846e08fc6fc4d6384b60a9405c940d0b5616a46848d0b1c7639ec11f8d629a370f741f293e9062e0f5c138825b097e0a9405c8d0b281a344c71593ff27e1342668d8d089bfb424c6fe82371acd346e11b823d1a35506673b8db1045e38d2a0bce39240a37d2a0ac5550846173aa09c1b71891504641a9082a81f2ce457f832b138d418e54592e1152d2da65b49275170120d641a93da8bb31c6483185d8a81b2a2c93a8a96a8170cdca04c12b0925501e71d85391ce608bc6d454058082405271dcf7f27ea35bc01f822f1c75341e68388c1037a22b29e6c3eb08564f32a01c2ef05fa0bb2a00c6fd0396155c7e5938103fd4ffe29985371e254ff62ab8fa0a7f7152485f53f1a7e23dfa9fccebb08c23ac2920cd171a9a11846a24d11944e344457b51e38be6188a7edc1591fb545161af91e2984f1c649204bfd97fa49d46134e7b9666406c57f4e3d8c5a4a2a699cf3d2289342e12f82709a13342c1188d089a4b08bc73d4d139a2634cc6924dff9bfe4fd471e53f79ad235c49fac03d1efd424e11890929c9f3c847278e351aa200f42998f7ea7e71bbc37e93d29eff00a47bf81d89adf00fc01e8d6ea7e300fc01e8e4c81df183407753ef805e345a9f6c53703b148de0e2833d246d245648a891111ee4fae1909274a6f718c42a04a39947229745b2836917bd26b64d6937aa7cf1bdc37786d502764f9a5accb5913a54fa637b86ef0dad4f9e3149294a6fb10ac9be53e58e3248fa9f1c7ff27c33ea48614a3994720dd41af8b5c947328e41ae8a54a3c705048f152f189d61b5a528cb5925e2276a4d2c9a514a142be38c90aea75706d4195887ca6f74eac9bd4e639b32398c1178e1aa7bf03a422a49a586562692857c5a9215d4f769968567247d49460de81b5141d2a069288a81065627e243ec71b074521e643c832b10f94f6e38d85dca0c34cac5edd0610bb5284e5ed831f142541ee83d8f8ca7b31c6485753d78dde1bf49eac62d0d1d4f4e3168690a3ab1c5c32f864324a247525fcc3ab07d526b69d581b5035e26b25eec211224d2946528831f135d1ebe37b86ef0daa04ec3148fca868f44443d78346950349445ee4a5995020d841bc8a5895032a041af8bf8a76f164420f83fca2671c14381859304524edc03e81a69f4b)) (q (ReplayFast.packedGroup 6 0x17cc8808e990a5616442ca8c1ea0f3001c004907907a1459e2f68438a21b128c22c51019d2a43c629d8e989b970adc16482cd1b8d0ad66e582b5058e3a226e5cddb055e372a30cc2a50c31438e26b92748ecb04643b2925e9fff4f447bb4f9d8362131c28390e3093d3de638f85e329011fe628885210c751f6e8be939f2782294a32ac4fd0ca9106630382a283030fbc3528147214e12843fc81810fb61062240c7a505ed031e24083d4818303040c080c699f71c4c3df87c1108620bca1f866a99eb0e3408c876699c3065c1aa47e9a0a611a43f4880099b7130c1f784a0999306e404f9101251d128682990e3094132e679f88050a0532ae38693ce993f143c28d863a97b72f6c81a46df83021b7c4154c99844201f49cb4c8f9e9e002411047038dee1c0c37792b31f3931fe2dc8c698e3248fc90d4c4b894a114a61cd3f91b9d2f3e28c852105424e025acd34b15952d5e077913c850b0b4c19c4137826e06d487840dd81ba0a125a2c0dd23ce0a125a1c1b5265d2d0699081a694a307340e48244939f08fc6af48d581de45bc173479b94a22d622fbc02d03b645fc04a45178b5216b461c43bb8a3214442bf43998a3e145c2bf4397839a50ba1c3cf6f0e790a0e88591d523b50a061c98123263209fe329831084fb0a2c18641f1a1a605ca0f7cd5d1ce238ac1178da683a747e40f940d787220e540e980d9040e035c12241d3993e1fcc66d949d19e9036606b8c8f07260a0406c81d318d20eec016827d18fe07bc65591b1059a0a0c5a241ef83460e4c15a81f103de2d1213ec0d7191e31a401683bb01b2074c14081a307220e4c8868cab03e207bc5a282b7055233ec90f8cb883df070c13f827d03de23548d241f187260e5459f827d1681074e0e98cab1992527c14041d3854a0a0406b8c8f0346070c1c88393072a464c6348ce1005a0ea41c38c7f05a6470416d8cb9199217c42908cfb044614e40e98c9f0eda1dcc4148397073207c45a1439986c20c843104397854a0e4c5ab83610c4247344e7438787260a94543828387260e448c98ce10752035c64781a318d200b41dd80d503860e540e9876d0e4e07bc541428187222a2406cccc901ae323c11d8cf481af3de465591b51896068c1c883870726459c65c82f318d247141218c99199233d464f8bcf054e46041cb8399049609243c3879b05020a0c06c80d70bf217dc7ff51c59ef232ac0d1916719720bcc1c88393159a2b3ca508a86a2cf3de4655916718fe034c8b482a505be33ec2fa91c51992064c0cd8c6902e60574a51949f867a327ca4f8cf4a9470e4451051c59ef232ac1218c9919ea327c9108c68a36b4714a5191b51955528e1c8839515460e5464c8aa5150652861ae8cc8a38b068c1c9839519723de465582f3154132661218c9919913de66348cf519920e441c99193238a3de46708cfb041231faa4fc3911f9a336ca4ec40b18d1526e07092b492ab06d40dc8954a93300d47ab540583865012a4bc67f092d5256065827294971c3c525549388c252462f9844ca91f054c078548d8a66422c85e91fc9f1f486c7c7887c90c3130495b90e310c1522e3288482a90706fc0bb415782ae520aa44c0f917854136421904ca90b056484e84572909521e0ac94858d6e0d520b6c32502d93fce328848d1fe5284e5098c0c983f044c2c14c1d983a307aa41c15300415206a0a8706a8ff067c245547d8d5612f284ec159213951ee35786b30a553d660048f58a8f3169467b547788e6128c95c852108a551d613391d4a8e70b5c7af54718e46194434645fb80260432224c4f509ee17cc22443b589f213dc1da4145807e0eda03cc78300f2083c0a28726850b17ec142546f804a0182873c76d21cd51b63e887290eee439e40c908b0b523402238d32d21ce11c2a35c6c10a6a16baa00c0a3280151a6019804700d1519e312862b252951961c986530e0d485e0429216a8bb014ca2e54638aee15cc2954f258ca21a3a102cf25040951867328e6f07b234ba993cd1f264e38a2a2fc96100ba26d2a2ec55d07a14d3630b934ca8b718243028706a8b3154c10154578bfe17f438354558a7e18eaa29c69b09961b1aa28c107021202c282ec1b906ba0e82661c0a320b933066618cc1034d41ee38e907aa89f1c6c83d544d8c9e19342955113874606243df875d222542060dc9080a89715ec9135081a1020312997c11b0c821c5c1d187bf0eba1fc4421929f22961184334506982364cba7cbd0691f2d444e0d99112a0cf419c43e54438aea510aa24c6ab0d4e1bd4246928b0c564cdc1e18fa2a88f00d47a7521b8e324532423c715064e211c90d544587ee109aa21c5791f455106389914d10062014421882f0cce50fe37285dea87b0cac7c6543b89a649d2a1cc625251550de3288488a83f507c5835435879a4e94a18c5590e0d186630c9430a867143c0f4543195922c7c30e8b3ca85f072c132542d9f9a099285cd0b906292f8e1b3837317c550ae0dc83a0a80316ec862940104a550a684080c29ed700bc0ec8f6b02013bfe786845f1dfd509e3008452a84b146c2be54238b6e5042a10c5b7212947865a391e116a9507e58f8567163950760c8819925a24f0c08480a4a83716541fe53dd8e264f72988c12b22163dbc8ea9310a8331c5c83dc1bd20f550562bb85731f45503686190c52803) (q (ReplayFast.packedGroup 6 0xc945ea445b844a0884226c59706a9111e3288486888b00cc03244438bea0a1a107c12b07a9000619e8001041d092e38f86d50dea4a2a124c1431f39070638c8f96823f06ec87040db951a257c02e89b081a319745394079894603ba02fc2df05b23dda001c05f01a215ac03c805f01ae32bc2068e9308163a3402b80031d1e128c2f480e900d20fac20e83ff07fa020c290845b034d01a607484a327be443423b85210e95000e012856b1d2a017c1eb840d1d26102c746843b0752000c74c811f1d1600fc06d8e3f00d238147d98dc927ca092472981c500ea1cbc0028f470fa20702124c599010a095c94687490bc5036e2b58e95023e3a2c2068e9308163a3406d8e530b3202147b1928d0e92104c2f18247088d036e2b58e950386000c74c805700be047c1f58e8b004a14bc1eb8ca9195a01d406d85f104921cfc87391bb1c0a3ecc8ef8dc9026239fa124c03f07521ca4393844522f5047e08f805e81b700f42a4858d00ea07141d480250a5e310c7d3880f0ed21cfc40c82490ef61cd403080630ada07d406d80bd0ec9000e02f800304950e1e1c38ff6800717cc2b58e95081a3a4c2058e8d0886000c2308dc922fa10fc72980851ec61d2420985e3048e095c2238e3e887f00fc2a383a9004a14bc0e280750b1a203c3b487cb0e6a10fc8bd4443807e151c1d480250a5e102c7468499242e394c0e280750b1a203c3b487cb0e6a110c8bd40038ad63a5401f85470be60ea4012852f00be0f5c6548cad08163a342bb846d000620f42098f631ca6071403a858d18863e9c3b4873f2802092486287350fbe036c92e8060800717cc1d4843b0a5e1f443e687c90eee20a4399844d00064f943b48dc90b42167c2c6908b0c3e394c7028e7f0c97090c0f14577a35245ea2b5c56b00bd06a629e8fb481a3034469a407980f234d402f80d187ce3a4203cc40b1d1a033403c8435083a3a2c01f83a5082600940d4805f07ae32a465685770386152c92b87d10e521ce43a388190ad63a5429781f500c651bc2b68119011202ec191925f0eca00143d380d10ebd15de0668079086a38fc13b840b1d1a1074745841300be15dc3c487c9107a3a542b5c3e51d2101e602f807904973a2c08fc3dd1d2101e62058e8d00be10a47b18e530b1a01d411b81c50bda3a5429785d1004a06a41eb8ca9074a151c01f864b0ef215ac124824b10321ca4393807922f620f408f91028c9717b474a852f00be151c2e883d70c9620642b5464b8f061ca40e0c1c11079017e02f8e9080d314bca3690e7107a1e0c0e0405f88163a3402f872b00d20044004864b1eea34d2395c5490a8e38fc3028e8a8c97124402f852f004a11ac325840b1d1a01a403f808301ae32bc20e847b23f610ca034c05f0a5e035c657840d1d26102c74680691c7e152482f8d35004a3a44248846b0e56192e74583d922f6192c39480b9103246f421c472b8e92107423c939b086217bc3834447907a1f3c902406988163a343028e8b081a3a4c3a4805f01ae32bc03485191fc210042f78413087202e40658d3507b200fc41e87d10e8e51ba034c05f08163a343028e8b03da111c3c487830eda1cac69a8047019651a40348e0500623df46e482c71d091d2e94681a68e571f242a383a50a5e1034749840b1d1a009401f883d22f6104ca008f6307fe394c25181c500ea3e9c74784450e69111e0f6840b1d1a103474987490aee3e840ff908f0072004c69a81c1088e394c2cc928d0bc5111e2058e8d0c0a3a2c02f883d0fa21ddc3e5802507b2151c1d281cb0a5e103474981c5046e01d42c6908b0e56203c70285f10e96306422c8e8f227a11142238c20983317c41d684a307ea3a3c29585f30a7e3a623a5c3ff09463a3c89e8445183107062058e8d082650047b181c08aef091c12b81c1a4ee394a02fc40d1d26102c7468e950aee372402f8e3f0aa617b42c085110a7a43c4702823d03821db43c187e10e96100c95c849927ca524c747474b88163a3400880851f42394c12392768e93165425484028c0b1074a2e405f9d2a1034749840b1d1a1d2420f805f1ca6485c25485ed01ae32bc30285848bc70d543f9405f9d2a17b42068e931d2a15dc6e4802b0bc63a2c03a840b1d1a017c11b874a80bf01041d281c30e4e1cfc82f8d351d2205f421c8e7f0172017a3a5d3e50946417c3a58438983f516c22c474b9a6a00ac05c9281012a1d2c3a0805f1cfe05f47484749a33a3a522f1ce9508163a3420e919c8aef3a542bb85e28bd301fc21083fe8bc738fc06b8caf081a3a4c2058e8d0bd212a42f191010c0b3d9c74845e38bc6107c21845e98bd2125c74845e9881a3a4c274871f0bd21bd433686d48bd3102c746840d1d2632bc06b93b709d21c7c2f48e8f0752485c729858d00ea08dc275815b03860eb438385950d9e506c2018e99083a004400c85350be63a2c7bc854b0872203405c8fd50e9234d401280948bd3516c8f445779d2a035c657840d1d26102c74681cb0aa615dc74784a323d24edc289945b0c0a17a42be8f9309d115de74a8c1f0aed45fe254941aa2fb12ac0b784ea8aef154c8808f530cbe035c657840d1d26102c746852d0a7a43c42bb8e051d2205fc3428673086239fc20f82c30e0e4024254877309d220a435d8620a20317b42c24c1f9d2a154c0e5840b1d1a0eb406b8caf0be2) (ReplayFast.packedGroup 6 0x46a4473843910d64a4c63f83e708163bbc7338d431dc6110421f401f90ce14747cb801f04ed147641585a910ce3a3c25f88c90e26149428a85230a3a10d4458887111be140440587c5115a216c7c64871875a42240c08267115a216c93a8911127223c486783ef220920ae1d6886721123a3c25f882b10e234cc2db88b090e30eb4492893907de3bda415c8c90e2606047cb88771a66177448888f11056433c00f8fa9040e3f1443848779f2e16e444d4867916623242928515075a18cc433861711b9219e7478181075a0ebc48b909d09d1212642484df10ce2242436c3ab075e243489e88f690d30c9c91446cb89a6132449c4181830222ca364c6cb20aa40ba0c0c8691192137c0c088ad10ee21b438588770d92240c42883212099237678b8ef9081636a20c0c3ab075e44f443488c90c2e149428a81810c66124c785488386464de243bc69d037a2e72437d13d09263d4a434c18111a1219e25f8e951279215638a850090931394270892e902f4a6c76b4181830240e425f83af14160cec68346e9a662018a350c1b510f906060c088ba84a31bf424541818302230445684c3205e1ffc3fa90a704a20d0e214834284a3232448d8f9904a10d0e24b8f5284a34fac4764181830223241d583af0686247c7cb8251125a24fc49d88f310e63e642798147013a06ec49a811f227a202c4828cf5110909461a1891f1f2e25041c588c904a213d435286a110da24ac47891e710e21ba442a84c9013a3cfc41787f70bba4244205888301851a860a386a509ea3e5c4a0838b11920eac1d684c30a02202c40386a1102e16c42dc842711d6219c04b8f990376239467a88768d43190432188e50e7621a2128c38b11920eac1d683af125224e447788dd10de134c2798501013a31fc2dc81bb25261ffc40292631f52204c79f840b04a21a840628ee3087e3bba1a1c413086906068d4891f109206042db85bb11e5060627c8941071623240c08929127224ec47784d326561ffc4038fa911ba205c456901b0686430a498c3211f1923761d583af0c82190c4984849915a46a448f894119b6060449c893b037a42bc13388dc83032124261818090930e2c464886d109224aa66dc6e30b6e24fc49d81bd028e336a48fc8c91236249448f8f99098223b49f588aca35310ac8d4401f923a04ec00f51a9892e46a225ac3ad075e12f490984b49ebb3d748fe4847837a211a92ec37524d924761d583ad23f523ee1bd932490db0eac1d786410c8621b243dc3ad075e21ea476c3ab075e23ec89e891c90d30eac1d788688887190c92f84430cd123961d583af11ca44f4476523f87560ebc45c913d114124c6498913d1201262e4c5880092871c743888942a43f0de480d521d886210e48fdc0ab084d47e638d85dea3cf16dc2dc89251f2e23c28add15b05f147360469292907f0fbc41f51c5833a1c1a8e0c23d1c2d46f618b885b2377194c1874f49848639aa143c33d050e3d2403d51b5829a0d4270dc6f520010cb61c683890659382670d8e08a3633c24778840b1b41234e46988c49ea73d4c8d4c0cb10653d4e7f78832928b22e41d988b0906720cc28a851d075625147a98ba099c30a24187830d0dea33824a2c833115d23a637a86eb0d21236e38f93d291a71694468483387560fac2f688c510662302441c1b3110520ce38c8833262e22b2419c71907560fac2b085ed235220cc4028f3f105e177c2ed85b10b7216dc469842b04ce23a2469c3ab075a10d47cb842710ce025c0dd80c308163bc2419c8e30a4a1454291851d11a63e5c45688db0e3616dc2ef8833100e4c5c46f48d38a2a148c47185250a3a0eb446985b911be102438c84bf128946a6747822b07560fac0078f570bda22b425f83ad1e1216a4969893f0476406a8d2d02d1e1546769228178a30b1bd436a511b811e030200fc1bf003e003c0889042a21b130c3ec5105840e5032881c3ad075e51f2878c1bb0185439e0dd911b20a543862dc92629b971244905848a9267372c15a48818376498a43dc881213a21ea436c903227a24ca434c869227a21b24a2d23f0a01250687089410e322512870c7130e2a24fa69acca91a6940e61d683af24393f562db93d89f87123432893629f4f06ec2818f9d900a3cfc8a74c5d811a31727cbc5cd07560eb405a84269f270eac1d685c1084d3b8689e84909d2b053c882493d89be132449e4e939e1a35241ec8ee89d1f0eb42044e8d86c2406a36dc0b50db53a2e144827e9c0f0b247034e538ca60c3c81c93809c7f15ec24694709c57169493147a9836e3f0c3d4925e9c534b4c7154e1b86f21f6a704c7db273e46125cec361173938161978bc49a6b376470d82cd1dc132a665482c9056932a66548dbf056636d2654c2b105963822621c707095e307a610c62f0d2530662778408973f05549dc46cb86c21b2a539c4dd03624162525c71f13f7124434a49f189b2134c5904829954a428457a4819864a0c6c56747dfa67225623e6c32915711d9630e87648f4f0b0c15d8ede8f132c04577836116791d9626a8a4a8ebf0c1c98f474b85c20ce239cc6530e5f1c7c34a472b8c5e15022bbc14f0d7111b62368577063e0c6c5db4447824a111a30fc6fd0dde1a522f1d3ff1c5614bc71445a18c4a18ac295459f941a0d9c4ff457793e20c64504456b86fe2faa236cb9f13f6))))) (q (q (q (ReplayFast.packedGroup 6 0x31a451c609189522862998ca2913f06f44aa489b8066079a13ec12304f922663269438912f1c749c640b1801e091c1cb80b0912706dc89c48918e1e43d22f0c70f268506ae0d585e082db06d40b645c58b921712447c4d30a05048627b8120911b0e3488b42978cae0a5a445c35b278122260a493c2910f0c7c979488586524c12439c6f5062921a60e6887310d207246fc48838816399a43fce9710f7000c6c0487789ce520a434c1c9039a21a4454835d10ed21e60d8850690d3073c0e68869202e228a434c87310d207240e68df890d32334439822b039e07341bb838110d246d44464877848a224a43ac7c30fba4312439ca511125219e3878508872f0e5c45e485584d210d21cbc89910aa02a41cb85b104ce09ac46188931152219c0de88a306ba218e2d4941090ab215443181bb20fa22a242ac89910ce215445488a3086a0d74134889290e30344249486f813e4202436c5b7106921ae0dc887c90d3236448c836b1211219e0e781cd06a20d4c0cc86f7072d21960cf826490b70d84a154855816a17341cb48498b6e4f6a423c4db203520ce2f6857e9057073c0e690168f7b171c13247b783061a4c32983308f2f003c7bc475b8b9a4e6a3a7c473210d1b2e12b82708d9319bc33d87068c371bf4377868c8a97193c2af439d8e221ef41ce4525801e1ac435a94628a47152ca0244e3899a138c26b8c408a3b0db45dd40bf8362136c04680be896f12f425b86ab09e1145628a837306e229d228acbc706f2291a25ac4972215127638d906e893734f41ec8ed48883122c24843b3836a419c94f43af8e32455a007c00f11810eae1ec8eac801f22b4007907a83071c8c8cf4067837a007e1bb907c802b194c00d400f90ea22b4220800f076620cc1d583af1dc20052007c8c1001e019c00f8183115a0c7c47b88fd120e0d84824401f836e060c1d788ad063e23dc47f88fd251240944808a0b1111003e1d9883307ca007c3298317003622b44a1800f085e060c46988a5118223444f886c888df3c9424886928767032c007cfef001d019e7e1801e801f003c419401b8e3e4f52007c00f003e12340c183af115a229445c88b311824094430888711763a5450584bf1d1a234200ac8ad063e2282007c8ad001e40c418b801f063e09dc91f8865115e226c450846b00ba10fc0cf8f9311622514850874f0ff5003e00a800f00ce060c7cb88ad063e22c491f8865115e0ecc02e8cc9118a09a400d85230756089c81988971a6234841188d4e888734246894183915a0c7c0c188a0875b16946994183915a0c9444f88ad036a007c18b82891d16065c329938f075e0eb484e833b030622ec468869b1182131456e9033112e0b9c1bb861122111106192889e887f194c1894343898e49d20c1d031114a0a248de418189aa49d20b4c43d08de060c82d40978c86220a00fc8b3068605a445981811192149428a83ad075e007c319844109d2427448b86171df1007e45985150a4a025c31c801f030223241f7891111ea22b430d8869108e190c43640978886060400f8169012e23241f78911087e215448587ff0fae09a486288e68887060400f8169012e110c39091ff11ad110e1d68d9d1d9a0eb411f8ef688830eb4779409782d20eb47798611054a1aec0b488b3030223241d683af1dde3bdc76684411b3a110c42a88030fd611a406a815d00560e0c3d887b70f6a1e543ad877302023df404b8e2101ba0b6400144438d9e06044648515075a0ebc488909d09d6447c9bb92b110f23aba220c3ad047e36720b4c8b302d20d0e25f86cb207221220b4c181075a0ebc1a1909d1222110c21f890b075e0eb484e81811416222c0d89103027a1aac46487150a02201479f88010faa1d8400f816904da1104046886a888309b42204169875e0eb484e888b002a003c46b9141012635dc208823502d1110e4648181075e0eb41a1909d12221c5428088051e7e200441d801f1166149428a8633096a245c34c86171e161b1c24b840b085210bc4858441a29e21aa21fc01f08520eac0c083af1ea6123c89e891511590fbe39091fe8687007c0c08343087e21fc1f7887a887f232400f8343087e22cc04b844107de4c3c476444187560ebc4378900887f24e41f78924812f23241918643003e1744459818107560ebc38a8501226e4c149a7880300ae03dc3d288431066110c98e8669092e1e5c298846107ae1cb46808ee4803f22cc0c088c907560eb41d7801f1226427449d84f50992250449f84411ac244f4482838d0c8614043ff880b087e126c24e83ef1026249c2d8891d084e21cc04b8885037633d221fc8c91166007c4a0893f075e0eb40c08913213a11046b0893b0992140440187a5075644f4482843f0a3a3bca220c01f07560ebc2208935227a241449f8941087e22cc1d681811226427449d84c91192140440187a51dfa1476274911f04f6497c4424441803e24fc4648fe5110910fe00f893f003e0ebc1d681811226427449d888f116613244648715201613ac3ff87d7087e23cc8638927088221cc0468da2888322cc00f83af075a0604489909d1276132421584971e0910fe1d783ad213a24ec7cb88ad24ba10d413388e2803f0eb41d78e8f003e13ac84e81811149007e1d691b110ce3a3c25f88b30302006c29183ab075e4224415851d1f2e007c1148911121e) (ReplayFast.packedGroup 6 0x7b4189829f00160a7429f892b03d5069615381a5034206540ce891d198124ae37c819d19bd247e15382a512560acc15882af1272250448f8c7a9273321c64b8939257925064988bf5127f46cc62d492b854e24ac15c8cb719a6317c667492b84f624aa49cccc70352325a495c2a7196e31f449c892b191a06a45fa4939927224ee8d98c6492730a9c65b82a512631a0429d90e50a3620ca153c93112763ecc49c82ab054e31f249cc2a5126224e429e81e9001624ec37c819d03ca090c1ab924b1f66329c15e8c78927724c4152893912760b1415f903b18f924f60038fa0927724c449c82a52076321c15e8cd2927324c45fa82c5057a24e49f38cd2927324c45fa82bd058a334c4988bf505560af415281ed062e329c49ac53f0dfe068418986f9033a180c14f829d0016460a498c93512624f9c48e8fe3192924c618b8529062e1bfc0d081ed062624c449ac935192e0afc646493585860aec6694931862e3cec62c8c89054e3232294c9310a5231ec15d8c7c9263322c63b82bd191924be06592da925b26f41928af2924b06940d08195033a2492495d26519a60abc65a49298aa61602493c1a9257924966608c550262321248fcfb3191517ee00385fa923b19fc1f2901292371a2c2494853807a00fc66c485199f2103463647b989b249d20b4c8530f7221443f88168923300247fe49178c5e189c2954915a3aa442a489c0e305b60442000c5f50a6a1b042c68623106e1e0c3ca800092233d748bd490fa4560a8a31ac53b0d0218d2486c5b911f9242e26c901a92130b346e2470d8e1a16948ae49078ca21a4245bc7190bbd221e2d2883490e7136c8e646a58a7618ea026c051009918fe2bc85750a55127e0ac86b726e912060ac86b722a6115c1aa4343810a16641124255a6ee0a244598872835f1c7c7cd414795f212fc2738b25164606f40d78b270a0e1ffc3fa88b704aa2ab486a8147110e2ba212acaf9164a06f425f81af164e141c40587c5100a20bc3ff8481062e1c7427984e7164609541c483430b721c1483b896b0ac206fc8218ae90d4a0d6c4098ac10c7e198400d8b28828f22dc57c8b25037a12fc0d78b270a0e1ffc3fa848109ce2c8c58c8255016a43542e68ae9028e1a94890849f07da10ec213826712d610e47fd83dd06b64694560862d13860cac59448b795f22c940de84bf035e2c9c283880b0f8a0954549907706ba2ba40a692d104f106be57c8b25037a1c742738b23097e06bc4b5842d1622414c3ff87d7218e09ac55641af8e42120457c8b25037a1c7425f905310161f1445b8a9320ba41dc574836f0d5a2b040d78e4f165122de25f8af9164a1c740de90530ffe1fd43eb84e7164622dc58890a7218e2ba486a8aac916f10a425f8af9164a1c740de9053100a3cfc5848269155a1fec02e89c28903120457c4887a14e2c4212acaf904aa221c5928df713860c5c192832b063e2b045948ad70e3e194c46d88b58d1e22a61f28490910f095436c48638b6e218a3dbc32b28311cee2bd87b6890337dc5924255964a43445058b2315f212043168ac11632130412a4587864a49d2240cb2915f243445058b2313860cac69f439f9c3a0ae47014343916a22dc39d90c1023a2ba217bc0b300410956817880b0f8a3e3419289c2849f0dd480d41af862e0c8456b8ce105ee1ab40f681cb05124ccc9fb9377109e065c0ce820704aa28a457c8aad115206bc59489c30656093c59388d9255e241434b424f90fa3eac127425584aa4ccc0ac8b2315f21ab49bb8a290ab64e3c18b83431649095617b8211155a081c0f681fd03fe2be412a824e85ef2be435682f714524ddc1cf912685ef0bdc999839f1fa10bde5498375035e0bdc35681ed034606742c393f7202e080c56b827b1fc21c2438f83a116521efc19086430901161e0aa82f724310e7e93482f795261ab40f68af90f262ca438b839f14524ddc88f8ad704f60c8432189c305ee06d42c3439f83da0dd41cf93f715ae221c4e1439f86ea06bc0f6820713860cac443839f15ae1eec0fb8fa9049e2ab23c9c6ad09ff1c7c72742559f521eec3c987dd03f62b5c12a871f165224c459242558ab6155c35683911fc23e1c27f8b23218e2c42127c255049a093c588809d0b7225ac2168b26920b08648fa852a8943050c0d884a08773473c1dc49038a3e154c2a880550041240635586d484ab16ec12a48ff8dfa1bbc34748fd89b238aa47bc553039614ec33c811328ae165c29548f585b215c68b9924a8adf15c4285856e8f9f1554a1845a18f9e47ca007c00f0b411ebe00787ae91e7003ca3d4157801e055a0f8c00f03e123c600790d291df003ca0e48ed801e510a475c00f2891239e007941491cb003ca2648e3801e5142470c00f2145237e007946691b3003c47048d7801e435a469c00f252923460078fbe814b003c05248cd801e3eda464c00f1f95231600790189187003c79148c1801e403a45ec00f1f7522ee0078fac82f7003c0bd48b9801e3e8a459c00f17ad22c60078f3c8043003c010452b801e14aa00ec11b2635003600e800d022122be2058e44915b034c2fa8bf89123066c8e2485b8362224241fc1b907451c46388885a899f133c41f47058b7247e2381c7050e05223e0de8f8e8f3b14ec3ce4527836e223a14bc527052d22a61978e8a914b1c7498b40c78ab2)) (q (ReplayFast.packedGroup 6 0x1bf43778690865b0e440d3832d1925333637a8ccc999f23943464ccd8b3631f2664c6b72619331e27484089983157c2954c6d802231b265ec305034d32de39f8fd8996b01341e94cb3809e07f2658c4b9081132be63e81a6994f385470082b91b6d3296329832f0035328e38f86fe97eb3d3c0f2800717e9258e4a4831f12c5326618f8ade992f13ec1014c959b3636941ec8d0e99271ac429546558caa19642954c8d830a02fa645c49718c73c9424843c38786157a3b2c1b70ec92f4e5e98c63181d25460db89509913003c47f49118cc62442203cd911b16101c6c74c878e7e32160748fd89907379c68b83d91bb931f632d86570a5531ee1138521054531e62ca81a698ef1504295413382664bea63ac6710cfa069a637c4631e1d31b600b812c98cb19dc34481a698c70c8c5034c5f90d222e427f4c5ba3b6125262ccea51db6198c76f4c55883a3eba629d03d0209313678992e51a95312e391891711ca1a3a24dc49b1d9526364c6836b132d11f6063847d07d5310e27f86f50035307e7b191b097f304c46a04bf58a1e080a5ebc477173b12dc275420583da068c0d288b304092d0638f86d49653080c47888b303492c8e37a86eb0d1d260e591898314b92c8e1bb837514d12c6634b8f8709d12c26964837506ee28c2574c28f00410b3675582cd1b990a6614c852a95af11747674aad91ca0cca53ad297084e10d2528c7270a55260e1c08bfe92bb11ec1e74941801625024adc2c51c3925360718020928f25744ad894d01fe251a4adc0fb01fa256a4aec953130603e44ae40f18332067c0784a29a4960a74091857c880b23cc20245bb8b76443a4f6c8b1091527ae10c859a8afb10fc189854f0af927a62c4880e93870d2412249418c0e0a7a117c941138636ac1178e74938708c411e8d7892d717949c144058b2a1012258c4b1112125561a78228928b08ec4a1c2391b6125066b28e31046e37ea49fc151004124f61ae907e926748ac077439f92660e7c6dc416781fa0c9438e837102cd24ee05882648687095c1a1474f87ba1d3a027c04f0096069249ac03f07b224d249cc5311e8924d6098802700c5249e1a481a4924b476c22b491f8066464248ec2b921b1246e00b811091ef37946f0845d1bd517fe04081a4897310041ff8595097117f6328848d0d29075631981d50bfa17fc2f541d5a84a18ca050c53703a90136050804c918b028487b48bd814223da3e7c0a10f9d1e5e05087968d93028436448b58142310a454c0a1183d1d7e050875e90bb02845a0485381423d9a428c0a119311066050841880d3028403447ab8142526a140c0a105011dbe05093de8e870284951473f8142516a393c0a128ad1c1e0509434840b028410246ff8142519237cc0a1256517ae05085ea8d2f028434b46f181424832303c0a10c0d19d6050912881d3028407446658142231227ec0a110b913ee0508fe0886f028433a4333814222f2089c0a102250cb60508f8a864302847b442f581423d92070c0a101c1069e0508706834b069c050cce924c202820d0c2390bed067628d85130b0102860508ce9033a0c5c37884fd0dfe22d47f4419d99d2246c079891d200902860508c9305ea00a46748cbd034a0674679926b1fd2068493942f585ea03cc48d42f5989a33a465e819d236506861eb865f217d06763458fe8832b1dbc3968d00827f095c12241018a2615fa050c13f014240ec95e40a189fa06844548195027e02840d286f90de213f40ce86ff09f61a44564892513d227b44f789eb02023e6468189e524920d520d0c13f014206540d286f10dfe33cc3478c6324e22b2209fc0a1032a13f40d0813f0926249427e84931a0a321427d82e9245a340c23089c0827f068409f819524f1068605086ff032a1bc4347869109fa22a209fc195197904060d284fd09f627a44f6843d13d502860508cf3123a33a2050c195197a06540808c53246a339421b856117ea04c4429802700c61cfc7a581f505e607b4050852f19660b6449a410189fa0f5c2488ce8814303541d48131086e214c01381c324d6069442880630e7e1d0c3a38f4b0e4e1d643d5882103ea48140508101065a15b417a8321027e19947b68a06832b249c19981a117ea249c0d28195033a0b7c0b98c6d24f6333248dc851246633b22b8cd15062915a61f28584866706540ce8173066506860d08195124e06740b982df0667214467686f90de213ec94141a18a7a249c4288ced0df21bc40ca819d09f6043c0f480070016090c0b9835703421a0494141a1834242341348d14834306540ce817310a233b437c86f109f64a0c0d086ff24960c5419942a78a3618e20d2c91b0ae2069415385692366317c63742a78ae20a9c0d284fd245e325248dc5710a760694340891f2562317c6584571854e15c464b8cd3058e34140d28fe918ea1a2c8d94571834a13f42b889391236333a49cc2a7191a0b3449d4571854e0b24165893f054e0b240d284fd12363252153c2a7123e32ba153c6f9033a24e41ab82a719fe0a9429f857092730a9c1528cff0a7e090c0f2492b84863f7a153c2a705963332153c1a5124e320a0d2c2a7054a06946638cb705920b2c6458c7b20762fd2294c93d03d107ae00b8226834b0a9c48f8ca503421bfc0d293e703da0c4c79d8529054e247c6528603054a1bfc0d081a527ce) (ReplayFast.packedGroup 6 0x62e136809104d62a0c6fc842d151e430c0c5820706824e12715c09104da2a5c54389b115160c7c048826d15162a747c687c3100e06d499f8a909c43081c9f04e1da0f62e2a4eed07b13b127464ee836113a1380e9a28b8c9c030d845b04dfb820e04240104a3d86e60dc451e4df984da024454b809104da41fc5454df795162a6c4d88de186562d0e5458a9b13622a4c5a18a909baf2a2c4d8831f150d37362de85bf122e23fa664d15308ae33226d5c1ed03fe13ee0d184fa9b1f03448ea913c9b1b12a42744915922a03426c5c197010e22ca6bec369148535e68348af8997b136465e4d7385da35a622b91a494830d741ba8a409acf1adc9ab4d65872622cc01081a501d60c526b0cc6d0349357e22c913c95a326f45878ad115762c2c583811924a535764e28afd063e2b62698c0e1021934366868d2d89b6134c5134d2595fa2cd45758a2b0e2e4512686cb2d09a228aa679c32b168533b63938632997b139451546598cb2157a1e1c65907852af68618abc98570e440d24bdf90d2003c36a4a7b8c2e2bda260c4c114f52a9e189831505a20ce252dc4b5092928e64598336928b359c4a28d9493f735cc11a8d8693070564275495d99da296c529836b14c9250e69682371a19148e1d2852288ff1974249442f9dba250c71a422584723642111c23b047a361a048c2230bda11fc04886530e4610bc216822b0196179c37f81ef044a07947a7850f0a7e001c34783d1062e345c1a7caf320f62c2a112c32f1646017c1a74223844617b4048847f0e4610bc115826b0192179c06690e91aca0d3a111c42d040e17b423f80910e4610bc115826b019603242f380cd0dfe165c11182251a0600441e7834f19e628e21a7c653065e27ea048c22b069e25740f28f4f085a10bc0048511080202441988982869f02444ae822b08fe10bc216834f03c60b445ef867718560334553922b06a6410c80b941b1831318e6a78d92985708ac23f8723085a3d8c204826b0bce03348c790431f0e1a5c2774bdf92ba0d3c16f82d10456078c23f80910bda1c8c217842d0d1a1bd413580cd09fe30ac1a98bdf1da130ae1158f63231e410c1aa815918310d3e048895d0bda08ac23f8723085e10b42f3834f18c63ecc8c8862d279a0024204840101ae16543644aa795e62c2c49e8ae2930740ac763434f84561a4c7d9862d279a40ac8ce89831d4502464ae85ed019608ac23f8723085e10b413580c90bce0334553834f1a2e34c4328809103ca0cc429f868e812317b44ae80cb045610b4217847f0e4609ac06485e7019a2a9c1a78d171a6211cc3288d5f054a30ac0f182df012130ae347801b124f3ecc9e68408869f08ac1a78926954f032c115847f0e4610bc2168c2b1a2e34c455386510a7e3e4434a4c2b84d6032c115847f0e4610bc21690e918560b7c7688aa7189a08fc64a4c2b84561a543288d31174125764ae81ee97db2aec579831915a12a9e391868d0e0230aa4aecbed085e10b4103826b12ba28e655d8af316162c14553836f224525765f680cb0bda03342f380c904d611fc391842f085a0cc4115895d14712fb6217842d17da09ac65e4cf99aba349265ecaf3161632f483f822d046608d46b44cf5802207f265ecaf316162c1455393e311492fb65f681ee98b72cdc83f8b0297db11fc391842f085a08ac13580cb019217b42f380cd18b62576679834f97da0e444ae834f0e0e1b246328f2492bb01344ae81a498b71c8c51c822b1da233cc5f6839118560b843169043161130ae391868d28e232f251cc6951f8e1c04328870719e511fe217842d045609ac2f685e70bde11fc67a8a3903ca3d3c2878511000e00247d0840123620ce462d4a398456033406480cb1ac233e461584971471316632e812b1af128e611591b11a1248ac62c8a391dba398411b8d9498b33ebc9684c2b8456078c7d9803505ae3ddc0f3850f27021bd48fa835317be3b5c24a8c590b5a30aa67ccf631aca33e2682d18f03c600d467081e70a1e34126b0c22b1ac204ac32e8d651a2e51746bcc31305a203426b2cd03231d35861158d31124d357e8f8907903cd353e2058ecc8123102446e93cd0d761b5435584eb02b602446a0cd411ce208cc6d34d41847e16ae11a8d7681233b3c6c98ed7012216ac2058f731bad34fe11f82351af934c61e683cf0a1e4722690cd21047e08cc72e4d219d5208dc72b4d17992a518411b8c4c9a0f13ac48084f099eb33d42178337092e341a689c1e51e9e144400484009a130ff48c683fe9a0f213472d8ec1046e3632493cc95189a08fc24d447f819a17bc2f380c904d610bc216847f124e125c6b14cbd8dea1c1a493c22b124e32f46818f6319f1341628892c29a070e4c095865d034a0d3c0d34cbd8726088c4288597197933fe4da89bb064e2722493cf63072608ac67f8cf90256249c7bb4cff9ec60e4c428812b19f312548d8447f99ea0cdc42682319cf608c411b847e8463357c1188d7299eb0cdc2168f63280d33ce9938c4d047a325252dc35d06ee296a676c37507020da45f54ce980aa23c25f6c223044214649c54bdf97da2ffc1b58bde97db0ddc1ae8bec99cb1c9c30382ec99bf0dbc1bd837d14c9182e30582e699b719440964cd98b3614aa51fc081044d277e35a86b10c7d19ae389866a934328fc4d080ff13bd334e39386389927))) (q (q (ReplayFast.packedGroup 6 0x1cac19782a50cbe0f841f383d710d2336448b915f1c4a3c1c9da93fb1c8d3366065806d07ce0c5c6b98e0105da115c49780cb00da0f9c7c8861b0e560cbc7a9891910d210a42f78183121e333c67284190c9e120410c83ff19b1380613b824504223dca48bc627119231d4122859704ae152c48b4ca9819601b41f38f53125e00c417090070162186c1324c4f919232a25f2d143166929a61b9837114d12516627824486cf2f941b38c10885f10bc7008944a0df09dc13c833710d2401c142906f042a31f2660c8c904ca085463e8cc0a0df3d4c48c88690062401c16988b3016242e2833c0b10f79243e7a9891909e213a421490671ec6243a833d20f213a1abc151505d806205c40b788c4a0af12348854b9f973e0082700c23f238132a68178332873f2e347008b6a82c732a41cf416182c6368c0b08d56a0ab2964531416382c605746f24f979f2e076a829c28d2791090604982409e7b065c79e504d839e23c281fcfe5045140f689382a2a0732bdc83d8b1a999b1bf4666503396ae124a745c2a126de1d0a073c0e71d150f0e1e188b8a0630f0c45488f3034d3cde2df855e9c57038408848f78e021bcc34a445f9c5623dc231845e936f194c3464319936e0c644dd44079e6e101a6efcd571bd2102c6ef502f83f2152a811cc7907f9406655c907b15892ece5d9913c896312c47105013a762180c615c0eb01ce30ac14e500f98f2100a802c71f0d1d3d9e7b38de69ffb00cc80f90750a7e1a4a7f7d36f0e4d31e62c88c789f7f4e6c7df45958b22165463244558946115267fd2f913612b060df9042803b2b0456289b5003a2ae23e6ccff0f9a0cac8ec47cd8f9a2c027f5cca306613fa63678f90992f1bfc64b4fe58b2e164c63a4fe3915e35b2667c72b199d3da67b48afe9fc31b8c8594caf872632ba7edc2891fb53f2ea4392169f87055c2754fbf8ffa069a7ddc71f199d3ede9cd840107fe1acc63a490f88020ffc290890e9f5b139c0bc4c9999322c0a7b2c2151ec93eae32988cc9f473ddc03c913c9f33146428885809f2f00b40178d569f2704ec2af83329f231bd4375868c9f173e2c3f94f8fa42e521c3f94f8ba90e4932080c51b02013e1e550831f13652b4e4df8ad3063e2bd27bec36115d53de64dc836113953dce7b98af725c22c6a7b9cae715ee0d845904a2795ee2c841bc8a269edb064c0b94f698ace2c027b3cf1508c63c327b2c1f90a553d7663e88e09ea7002c7f54f4581a6074a142c91900620194470828525fd3cf60c781728943131c2504001856600020b4c4cb02d1337e0db92e883e321a40f84a418b524baa519ca41146528f666f8a3c94830dbc52047af90d21eba475c8ed11d51ac601a927c85231ac4148463585aa18d2063c051018d3c8e434852a89f707b427d4f118ab6069a0e9c1c303a5224e38a88928ebf0e4c3af4f038cba4c4246bc1cf11ad23369b988cc9dfb0cdc48c886900663fd451c8aa69cb744bc72d8a709df30b1c1648dd2816f02dc0d2429982a20a62779cf051e16118c6f14eef9da239ac7858f0900023a4266cc86919b13b9657e8ac5064a271276dcc1109be301a767d37d0e1e305a766c31126e622ca22fc45f1e053b061958a229d5f0ff41ff85191d2b00447d04e8f963e2bdc19589c097f72bf459a832b138924b64968aba97a730241bf8a5e9767183498a8fc0975f0c3418981cf18f923869b988e097232e445d18bb3176a44345d74a8195022f4a1acc21706b12f665ec8a0f063e2fea56acb1f15aa2bda14cc86905320d5a745c0eb03490a4614883529cf749644e04e758c0651524a0c94103d1029643480a4944b2894587837915e5399e391868e9cbb399c72e4c999932272a09acd5d0269295e52b8e75176a0d945f24e75a5320dc45d44a5794c24a6452b4e67a7420de41af8af09cbb28c49eb8a229cb713842728c369caf0a3c1a84135966e271458d8afd026a28aa727c6d9120213aa445d3a900224e4a14cc21905320d5228ec51d174515ae445856a99b3230466c4df989b237e2722c8e7200138c604082289c573c4481188f6977f29145d68379177d388607488a89c0726ec99c899e9bf31c3c82b935a93171c3c4c590529bc34f340bc4d0589b2134c60449dba68e276c8ec8b6e9a0727645c5832b16d52d9630193808cab19540d34a8796c647824e8c9d113a528f651e936916e1216e1b6885a95071c8436b47bb9c062daa3c8cb7920f62d92216c40904db020c1ff426b8c020bb20c5c4a509d10246543809104da2a2c6fc89b10f222a74390818b14320d7c1b88a89150a4fdc3569333027606340cc8ca31a06378454d418b84da02443c88a9d151609ac5418df9085a2a5c547818b150a0d6c1928a891f1a433c71087ba831702441368a8b0f222a7454b871d036a2a1c1c9886903160e8ca1e83171536310c3298796831709b40488791153a04ec54b8721151606d454383930f861eec4038fa90316046c549865d034e1aac54a92b715211e46543809104da2a2c1358a831bf20dcc1bc8361150a286454481bf029a4ddc14486eb0dee1adc35a8351152a40fc1038d0320863f3c33a842d15262a440798d05097e0454547843d21861e443ae87eb253e119c18b861105cd2a1e1368091150e26c408c8a8b063e06d454b871d1f1a1f0c3dd8fa91c56062c50c904f1521) (ReplayFast.packedGroup 6 0x1fc43eb91b107da105c5888b1520d226fa70dd0f1229e02745544dd989b649d26e0ceb91d6a10346c44d8790d222e48004d559ef226ea6a8d1bb0631301610c852a96870b9c8df82ee94b3014c4704319863245aa4e7cb3515fa0c9c562436d94b20db23e9c5a518991dc654c85a515391566a2e85588bb737046aa82371bb10f6e8b6914e843f087c132403b8ee2361c2ed8b431c361a4c308862d152e26c454c8a91153a1c640db84d5267e200c3e9803b151649d454681b717420ec43f4813107b500ee3498a91136218b454e84d5054a2a2c13c92751bae00ec02f9245180a273c1f5403b836e2a7499f87ff0fae02e41eb8a9d15320fac21583b1151e16942db841b1c6a354401d93ac9a772a5c83d8a8a99cb173436d80b528592d0e2ed8d870ee20a9470d865f0e46187c7e38c21244e1bfc32786511bae02442e88d3b01b60f5c5a18ce503cd38fe04e8fd68bb7176c2f685851b0e1dc454c8e3f1e11176e2b08d870ee2386c2bd8a9713622a6438c81b70a12201441785db1c7f16946228a9c9c37361c709ca9b152e26c43db8a8a9c1f12c40d24e0b8df214aa700c9cb06ee26ea6cacc7d062515668ed83cd25521564189411f8126023c4ac40c7861e031c186408b939227144a4899f137e047c0458f9c9a4317346904d9199da35ea6c3cda11e1208fc7684d7b9af6361c73b82331db9361e11f82371cc135ee6bd8db1046a36526b9cf211e323542691cd2307b238ba690c0b504c933fe4a4896f0656259a672c00719c933b612b826e99cb0fac21483d499b30ddc1ae8a0097d32fa41f54ccf98fa0c3a654d21504ae4b0263bd3811fa531666c48ea3047e3ae24fdc63f124b164c2cb8112844b24948c942239a4227ec6c841838446060c1128e12989f039c1514c4591b61c7c3169184982f09e460b826e983348ac89384ea982f032413249cf88563fda111c1830446273a602d1bb23b60b646b44be988560f525e9d2671e512ea65648ac5136a1edc55c4b439d7e34ec707856f217a489240cc21d04dd0c6640c831894d341ec55c4a3984b64e6250bc04f2119245e8468013179d2266464826e8ee31dc433e8eb28ee31dc43e68eb28ee3095444c88e90d2615843b88ac5122e17b45634917897e41842d38b4115951dc644c8693021e1dc4759489991323aca487cf6f0e7a120c242855b2625226633e90eb085d20c62dc93d88f4f03ac1ab47718f4e385c15f8e36859b0b34705473b81ce0a8233eccff150909566d08f05081a3c220c1cd871c1608f475440438b524b3a00ed05f0196060c19b804304de00747ef82d11136144401981c912323d4c13c8ff51dfa28e4058842923ea42e47b18227290e095460c4183a4de00740218fdf05a2472c1978fdf00663d5c7c884ff204e226c288905f01963e4430d826f12323d4c13c80b108520994200822706aa484c2044043803a472c0c180cb0085138e43e83a326ce3112260c4e309aa1302326cba906c22f2a1b6d05517d20db460b4515a77a24fc1a8442d8a2a2f4c5d8427194d22ffc1bf8a5c80870074121822b23963fd4021833706723bf462c82a505a20b7437686fd23a63d4c65b91a51ddd010e00e803300ca010c02280491fea3d4c036824323960c5c02b91d3286e24bc30d8f9104ca09dc2f790010e760b7465b91a5163641ec6028c09215a2702137c26f012209c200ec0d70039060e1c9833701961c041ca806d04ee0f9c0c1401d819601b41f383e1003a10b419b910b062e10bc5a1442d819601b400e827907ce10a448c8a17019601b41f3801d04f21cec4978f9109fe060c32688690bde333c2f386ff28e210a41378f531fb210b417688311fda32a47e6905d081110b67a9806d0832243c240821d085a0d5a244d1b1050b3d8c122401d819601b41f3801d066e0a143a58339054a08ac48c892f1c4a4ed433e86bb20a618c424485d10852178c78481db0ee2209c2d785890b1610047784489819601b41f08869125e09dc21a80b50912091233ec0cb00da00741f38285123219f421485e70bde33b42888401236119f6065806d07ce1d2c1f08e2506720a9411583d7125e09dc21a84130bc609147cb82570eda1ca477392571c8d0a1600e80cb066e0ce448c8869062e226448b8031200e0a147f6867d04aa386c7b94917819601b400e833907c20cdc44c8869125e0c5c99e940305da0c041468f73122e179c27e855f18ed245e4348277086a02d42a08cc091330074065806d07ce0f8419b910b06723d4c48c8d73200e0a147f686f50cae41747ec92ab0cfa10a41ff91b08cfb0ce4065892f0a8241ba244c25719810076065806d07ce0074328892f07c2415c198886912324d7c0188489032e120c44c80cb00da0f9c00e8651125e0f8482b833110d2120c7a9867d0c5e245c2f3826922be40c248bc62f019601b41f08869125e245c13b48999c7e3e4413b911923260bb200ec0cb00da0f841f3891910d224bc00e8899026e0cc4329928b0c561c2413b85e70d2e40fc12247098ca6313a09bc62d1f2213fa00ec0cb00da0f9c7a98137256a389418b80571bc61c2400e4a179f6e46c2384c2c71da104de065831719b203cc17082d31fda417412281370812485ca438f72826f032c03683e710d224bc02b84090b32333c3848f0509be134c50b813718213366065806d125e)) (q (ReplayFast.packedGroup 6 0x19341b3c36706e60d6c5fb49e593ca27d41b089e68c9b19345da4e87966e3df457e4609a45603bc1a983510c124c5273dcaf5036e3f5271bcad9138a2ccc57e8119076538d6169923890e321c419b4e1b94fe132c53c4e179a4210d2703d1d503fe32cc624855b032e0664258848a9a4f349c0774e0387ca05f2693d22b1f81347669382b31a39030604680c09bfb37f470182b31c0d380e74e82af1c6d37f676f8e87056e385a6e3c6f50dfa1c0432a4c2b98560a7a6b3c45d1df524ce499919284d703bc135845896ff02141a5822896bf2dfc5b3836116bd334e55b8a1d06be2ae2663c36120fd2d666a68eed07b23c520f5c597069607ac20c4a3591e612f230cc61916b22b22147cd571bfa36a20acd22b146a3d8c0ac9487051e359a608ca23011a259a3ddc7bb198e30441c08a60998f0ddc1ba8a7e991309bc2f3826498b30fec0104bbf977e0b141568dc6977f376c1558e8892e322e436a493fa1362be245ad1eb06a2066448145ff80fa17fa41fc0e30e851ff630191ba8fbf313464a840d1d250f3e1c8915320450f361e683cf079714648f7413588ea22d2045c7df011617b41e5865323761c8c3478135087e048c92586c50c06179c37f834b28aa09123efc08b0796194c39191bb0bda1a3c09a843f0246492c0cf872304de179c132834b0dfd0f2e09a8319026a17b404583cb0ca646ec391868f087e048c9258dc10bce2c62362c5bd0d2d11be21081a4879717b4045846f0b7a1c8c1e58eb31b8219bc367869581ae069a237c1351d463bf480c862f09b211bc50645bd90d216f42df8c888c5f2bf41b98b3688df41ec567935113750f2e5919000826b04d404585ed0e46194c3478ca510d2373434a91db092218bc1e586fe826b035c09a413787820f1c2484135811617b409a8b230e463c9434986c508de322c2f6808b0122310c64c8269085204dc6ae935b20fe1f7c3ff836106f20c7c7d48ad31542287c3fe8acc8fbf32649ad907f0ffe0de47d48ad313663de43fe899e826f26ec6ae896326b61c3c3ff8fa90fae1f7c09b808d15a62b3c5528af91446027c861838d203a081c1a0912715c11f7e09b8f311a2111be36281350fbe17b4045872308dd1f7e2f6808b1886326404884290fbd1ff687991268fbf375c6ae89630e1e023c09b46c58bda022c09a8c431d723a8c41f8efc8b772dc483d8b8c865b1b1476486c31d8904de56983db12c504d6045862f0c2217b404888691886373462c8269026e1b2433786990fbe04d464c8e7b12e2090c0ee8fb31aba258c0dd870f09aa1404884898b100a3cfc2dd840b079640ac248832d1cba35540bc805d09d212a46a143cb90d210a41ee854b11e61ff4663432d8e4621a4196835123d6152c1e5893e92e302446218c9905ca35744b180f303761c3c26a87e8826b04dc2f6808b012221a46e6862f18862efc7d98971069e04d4669817892e310a41ee854b0ffa3b1a4b2c97112ce0d844b24bbf826e17b4045809110d2373431782450b2e312c2a583dd177e12423efc5ed011621a46e681370d921c8c16c82450696165c8f284188b7702444b181bb1c36030c214809d205642ac4d94135826a1f7c2dd8e349a03521c2744cd39b1a3b1a62cc5ed011602444348dcd0c22310c09b86c90d32316464c8dd71cf635744b184d5037616b44c54c5998b234ea5dfc3c708652d0e83f89ba92c7258c4b340b3825202ca4d2c4732749256602e89ba8c17182c5a14875a3b612423efc96712da1f7c4b840b381664f1a2d0c5a124ad09c61388bbe907f1b0475d482592ce25641bc89708e5b269452789a70646298a1d5ceb7075634e203fc07f0805022e045872d109a476c24a81368e5b022c2d745bba0f6380c3878acf00ba4cd22d7c4971d65022e09b8ee701163bbc09b82690bda0f5c04880d71d8e3adc21485ef0bce0f741f685bb108216bc29f8cd28b5f370436786bb045621a42e881df092619542c48eb90a5e16bc412872d1a023ab22ddcefd0b7625b459a8aaf16262bf49be8875107d16ee3dc870f12ce2a942dd8af49ddf04dc773808b1dde09126c5c19f1b153c664b989790656252a574ca8515d22b2a77ecb371c6b41ec581495d9c6a2c0c1b78aca90834004480941a81173e1c77e85e7085202441379365109a1f3478c884104ca07bc35882d9033206440cf8173154e022c37a900112b93e1e77e82231a753dce893922b2835176e7e8922b04d9022e2ed808a931f364c76b840d1da526364c68377131d3c664268ce10f993bf62148f6323623bbc773cee710993bbe2148f631d8d3b9e8ed84929cef00d4a394dc585660b2c6e2498f932e0d744c74be186d60ddc5f04e618dea157a71ac37d06ee2ae25fcca8b20fe2a5a118c2311a75283657b92751635250e434832d0dea449a420c84d141a09ba333c8410ccd176e2ed8bf90bb604c44a14cd98b5a1a746fc4ae987022872506c865061927fe66c8a0d06d627fa414cfe715d20d4a383c0110e91105e13491d4826f3acc20b87230bda1a5430f8fc70dfe23dc01d8e7b063204dc64c86510e4609a46ae870f09aa14043ff87d7105240ac5d08b110e0d20a61f5842907622b4c41490a11f0d105e759803b04d217b40488bfb109a3a3c1418cff082e2c56a0b8ba10ab22c4620e91b0882f06ec1f584290762134c28188030ffe) (q (ReplayFast.packedGroup 6 0x37a474b8e71074e163c19e88ac896b099c18b83371aca0b4425a84958122125454a8f069acb0cdc133886905da500c99e8245006e0bfc18080c9019a1fcc0d280811a6e3594059c0b3236112d625a91d501a127be288840093cf279c4f781b5176938760df8177020e04240524df5999a0c526d7c6e524a928ce1e28a329a5716a460a4d1b9a5639446fa8d1b1c99279e0db81bd13cd29767908a5d1b5d214679e8e1d10a13b8e5a88b490f722d5270ecf3d0ce936e66dc8ac89afb38745b74a379b363b8c2058eea946722c4053436394660d8c51b8d7c816702441ee8431016612527e8c47719093f0e0ae8da69e6b07d47244d5fa6e23412680c10121c9315688f8d00814b029475b4a95952a0d3a4c2c14f02923cd462a85211abd058e0f7816313092a4e1338a929c37237470d8dde9ee328fc132444da6b211344284f698dda25c278dcc6305763b1a718c6930e5e18ea352c6a50d9e044a52ec40b1e35295636c8e5c948b291452e837114a931ee434854112e122467148f71169519ae806866a85e70bcc56644b3883e020e04184b311212f963568b4092ab1a2433b842718ca020c63d44ad895a13aa2cbc0811122165c4aa4a9597ca3da2228c451096d2a4e718824485d7115c175486195162a4454b8a931512218454a4b5796ae3dda7d5c6d10d9e224269bc0a71a6d3e7604885849ee74e749c14f618106100278ac1b111f912ce2598402854f143c1534c7b8966403a25dc6ab09752ece5d98f7686930f7401b80a71f85039e04080e7069231ea6e3cdc7091534de9c38d649a3b347478a85351e25347629785311e2d2ba65748de894bb4efc52e42919ec20a42574c2cb1e2d08b6116823b1ce10abe68e82af059234da51eca3d15d13c465848d3a9df30eac99382c316b109b6255826c96b7102c77a4a3796b60d9451b4eef98c623741648e2899f32ed45a883751491318e6318ed688873694789840d1e190d8e1b18d7c845f33e422183d9045d33ee2b38cfa85230a442954be5a0f62f92701cedb18b64b842d28afe848316b412049938df61b524a8c89f12a1145644f8e030366264a0fdc3510332065c7b081df0a2a07ec02a4edb9666169459b4e619572406c5624e5b9db23a1415c8dd4816f21a445980b70629386e15c887e9c07227c4a88a069a870d741bb8af090cb14640fc9151044e21922d5c5ab1b4d341636a8e6112e12d3e73880751b4d2d2e6a58d430816343a5a3cd051db525460dd8950967f2d2c59f8b4f0fb22d1a4c2cb4924ea2d424c0c98124ea26126b0c36f282130be27984f709f230ba646cc8d1f491b1e313863e8c5f1c2c36344d18c5e2b12260c4d1098131260ff8c490f0a3c4203ec2291c6201f46b04bf797ee396a550c1a70abe23ca4d9d055159124ee55091af136503c613280f112752ade55b8acb06c22ae25e9ca01010d0b365e982cc98fb44941664bed90d23e72268c4db09a12f7e7b18f728bb73d8c2ed4877829e21da2e5c5cb205d2d8e1978faa800308d400047a78f4e2d8a2e4c5c91ddd2dfe2cc8b7e843f17b470140ad815a087a5ebc4bf081125360e7894c95a32fb45684a298c0628a2594c1cb165125060cb8bd687730e941dc4905a2ea2502102c1cb040911f6094847c83ab14ec0ea482b90562412456c2b9115929be38f8bde898329bc2608e1a97d716cc2da880c83d728e40f54a61851a31f418988c910c9294e478817686c70dec519836314a51e9e1b7836306fa2faa14ec29f0f4e0a7251dca3b06f60dc45b54a3b94760dbc5304e1581be122a4eecd8b0621274e4ee89d283d707ac0d34ddb87ba1b6a075c29f053a03ac7e84dbf9832117a6beca33174635f45a44db9939a2d443db8b4899d33cac79c8ce902ed36de28d86572701256e0088202859b0b346ed8db712b636e26dbc2bf057a36fa166c2cd1df238541658db69b8f1bb46e3505787be109a761c9b315620cac5524ea5987240e262ec4db18b93a062e684349cfb3a9476182b31d01376e16082bb0586376a5dfcbbf1cf90bd601a82f49ba33b0c75282cb1ba14156521832b13450a6e073829a89a3139426850538b6e16e44f040878296021a81fc0090805012e39e86db009507ee148851503f614aa818d1f70a364802707c47708ea383a3d5c7ab02e53b9e773849a89a313446205027800e407a7f3c10911623ada7cec8e314013e5e37192629f0f00240f446698e2a19a274ec61d161d2eb60bb8fcf1c612e9659b8b03167a1edc4e54a45974a2eb41af8a4494430d6c5104e099dd24c046a440b7809e0c0c05b4a01833206440b947db9236044445980e30629167e17f83011d3a22440d2456b8b3e0d6c1b98a008a3b14743ed8e090ad5012e8ea81fd1892012c213451d9c1214743ed48b586a2065c45a42f7815e0bda7bed3d90b722a9252ac35b14a93cc607384189e4b454419b4eef878e1962554c5b90b6e2aa2773cb5905924c9a237d28d08dd3b7e2dc90949d93129c0d24ec585fe37f212ec39304ba0c0c75bc17102de0692756c9bb28262bf248dc009123514e629c919703b50e761b0839c84031cf41008cae9c2f385c13b4e9d834a0d3439d4e8991660c52350ccfb0d410f0e37b83c29acf348413b4c09927609da5fbc4e109be28c25f8cbf71e0915c663e857097c72f8c604835b17e12fde6b38f0a8c9b) (ReplayFast.packedGroup 6 0x1d743d2929f13f2451c50a485590aa09da4fbc4e700aa310c21583fd23620f742498b57280d27ce24b8993886610e40658993282e2c445d04993952a3afa492c6d91d6e3cb44c9490386723dc2476c2690451215636d885490f73c6c71440c3818643c428a43a3913e0e8a40dc6ed23090a764348aa682030ce4999833680ab015429e81010bda161414e856905e710ac244429d80aa14f42f6853b020232fc179410180aa14f4288850f14de1ab4080829d15264b4214ec0550af2459a080c0550a7a0914288850f14de1ab44fb853b0db21bec75b8f950af2485c9b88433084e4c1c8d8406b9c4a17dc6d040558bda040489885ed00d60a748b08245020215fc2a8805504ee0964109881b05e73e54122921705e5206e9b6857f077621a468090550212041c79c890285e709dc36d8434853b01ac12285ed02020eec0df8267175a4a5c2b491b082031c7c02a806b10d209147cd810104ce485c14e862d0c4a46e448d921505e60e4410c86ad1c150bce340925b0452284c40d8924853b1c7c4348b4126e225c4476855123f610ca080c5ed00d64584080824480ab01ac2a1805505e6032c14e824485e701ac01b80550e3e150c79e8a0110d2091417981bf25a22b0480191351526240c492897085e701ac12280550a860a762f6810190d209dc10a825b155a15d421c40559e7a28047d6806b0bda21a42bf8d1526da15441229131242e00dc213805511e24b4421a406b8bda01ac065906b226241bc036406b8bda01ac43d82f280d701ac2f6901f000e0024005829d020221ee2a88f54853b0a742a1c19b1ed90a762f68d010d02189433681790d9e1b4479e8fad10d2069c80786f91192003c8468593087e0a74528410182021c7c8c28f3d14023eb42f6854307ca067498145438e3e21a4348916926e22d0480788ed084e10ca080cf3d1f5a17b41dd857f0202100c2a784590916110624991b085e701ac79e8fad0bda21a40ee82f301de0b4422083bb0afe34546ca854f109a122c7b444419f5a0bcc0778f3d09fe41bc62286f508810bce2f682f31a2a154c62f42f382f23cf450085ed10d2015447881f125a2064c17982e90a863c942bf4543a0de10e2179c6d10d9e18b437c857e80d717b443486bb02b63ecc01a903b0352041c16b82a5223e1b649b89065125216040ce85851f32333c2a185511bfe197c622849108d61dc40358c090172090c219841320e227cc43d8e971ce23b5c724833d05e521ee29a887b0bea188441b87830e5234a47658e652302366a4f9cd4d1e2e3b646d48e991ce6009419e89f2a0e33aec75c8e591d6239fc75185350b1a48da604c243181141be43488ed09fd41962f6903b03520b5c43483e5188a0eec68a8ccf20b7213475950558da21b3c3938e0a9a530ef401f80411a5140be0cc814912054036036808a9ee31f347b4c4931d653c469378eb291ef49bc47b4a5194263b1a40bc179048a1e0648d8228845b08b440b42a7854e14fc528422d845a1e0213ac8c904e93c167e881a482ef3ebc0bb4ce990d233a2764c0350489088611382210a32164c1ca83329ca3156489e4d2b8b6e34aa5cdc5b70b722e6a726cfd917e138de32e83369c43032c01d4e03821200da615c199029a3dc22cfc59f185537de289850f235937d60a190649aa3247c01d4cdb8dfe336a6a0c4a51c4134de048806c98a720140c49070910f17d40698c52902b06d4320832b23ad1fde2db88868d430cac35047ef8366017438b832b222642020c3c6410d3610f48a587ef0fe21fdc40a818720b534ae04f81b306564eac3a9c8350f861d4c3ee92f501852e3e38a870f171d3316a198fa0997f0f7c2c24c61a6e60c3c301852a955f35a47474aa791da2d02509cd510f9927b6649936c930b36a43608d92927f0244509481b98c2331440d840b197d1dc632889ec896b357471b44338862024421941d58cfe0f940ea44958bda15a215cc2b9259505960d6808d02c90d2649f8ace860316b469540b38e7a32cc0cb94368087010c3b84081862e02040df80b310d24b4489a90431e7a052c0a7833704de0d2409d830105a221946b2849519da28fc55385111ed1125696884951a810c06176826b060222b47b784b4915b125c9bf8492816702040df82671582280479e9003066e22b416882fd060209143f9803703e202cc69b48ad81020cdc968814f1e7a28044348179097e2b04133831705da077c1218349027612546fa91d5084e1f6224ac9851f5e10ac24a43499bc20206040826f066e22b436c88690152380c55782d105fa0bfc06681a5085e0d2424b4aaf8102380c456813b066e02a418b8091019a2abc2158df70db20c0c36581a504da35066a08c62955f024454a8aae9c0702046b24df784ca3d8c43891b09acb0c5c69d4aaf892e3c1a456c081062e02447888e031dad12d62178df683f72a5452e4081896a0cdc13380c9019a07ec168828905fa0bfc1808245006e1fcc0d280811a6e0f748d841fb819a032413384b5066e21a418b82ed03ba090c0fd86d9115a0f748ea8d0709d61bb418a8d8b0946469481c48ad8db20fac24984eb02563b2489e47d9915a2bac5898aaf0fb22cb20fdc2ed048612d40fd83dd14ab13c45fb8f0483f70bb40ee833710d207ec2788a5517ee3b4a456d07b15c22a9457a910d15f5163e68e8f171dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d5490784270dea51fa2b5c56b13c923de093830c88bb3aec75a845d1d61171e4ff89d085eb0bd41a8421b8b8e086a319cd150776333a292cec1145d08767518e85055a3b6206cc21d01b23ecc12240d9806203640658f39200e1494489830c8a4b3cec06c80cb24de2464319886911ee09dc114814d06aa149482d48f781b218cc10880cb123208a412d80d91e72401c92d830d00da0f84795926f125e23dc2139217154e43447f9884d1e212a9e9558fc720b523de06c80cb1232100420446338b32102210ec03101962464803806d01b23cac380826f11ee087431948f79e561c0413c8429044e0534489948722de32c2380cc8904f118ce7e6840881b30364065916120b903667d9809100da246482e83950e020e4406c80dd048a08a428885210c66512c33f88f6865b0cb47558ea70d7e3aa23f2c7e503e92a1e93a8ac485eb0e440c68199029a0bd251fca3f02e51e9e3d38a8717762d541ae8baa950f1aec543836b06ee2e8a292c5251f8d2a4e7808f1708c237a250ac25b1c75181e0488a151375167e7e18de88477181c2cf4239847208f411d8d6a94eb055c22c42399c8608e46b84a5189a634ca07cc0f926a6287207cc0f925b128ce6a192d4942b2bfc73d8afc815b14ac46480ac93f3327c925938093ef0a346db49f38d820e0a4d2c5ed12b714f4494494598da17fa461c62d053a310a45dc8690c5a3912457c62d11531c7c72748919f8e187c64b48559b16333418948178b0a404404547b587ba5172299c3dd0c090656299908b07b206523d9c65320091eae197827e8f33409c846478787ca00ea14bc1c903be077410982971ec91bce6c280031d4110f6251921687c714f42a883e324450dfe21e837f06f22ae221eca1d06e6288a1c1d181067a1e1c3da8382870b403c00b88a881bb21a406e81a3070a10f46e08ec709ce1b3c3689297276e091429f858981ae069c36490ed02f510f60d18eb2870b068c75981a3070a3e5402a881b200a125c21580dd037e10f41ff8ec6870b015440d90050926125c1c287210de61b649b880dd10d20f742c488ad031e067c0948f3d087a29d476488ba8b130e14390805501ba068c40d90050926162421a84771f0a447c3cc87ab177e1ec66e28e831ba51eae06e81a320311e667ca891b219224947f88035016a25122c4c0551036401424b84931f2a0f745ab438580aa206c80283850daa1a9c35681a301ba16243d58799092d1eae73e92671ba11e6624983dd1ffd1ce61ee84968b13015440d900501ba2ea21c2c6d50d523e540d180dd070a06fc21e84031d8d10f648d9002870b1b543548f9526e2068c06e8055070a10f40f4903f1d8d10f635681a301ba31f480c43858a1e15041218ec708060e1448c90410879150e937808a870b3e044ad84028347068c06e831884371aa485241a381ba1f3406e805510d21c7c329868f0c56068c35686a90d9e22e410581f902f23ecc40b420b9e7210fa0d1c0550e3e194c34786250c563e6c0d1839301ba21a40d388c11192234c6ba820b1496086c1c292d7219e150c13f924b00264ff22a1c30710d2277412280351e790e161eb8393045610fc8dd8197031e067c79e89130f5600d42f18435017238a46318b4b11220aec9d68d1b115e35ba10dd3b31fee049c21f420b891a2d5c4d28e508347015439c80dd0f99051e8398fc481bb015435d815b054a310c0d1821b09ce051c17282e904160e1442682f11eee509c7688efb1d2208ac06e87990f660e0c19e8f48870b3acc105c21b0346051c17486cf0da218a417281df00aa310c152886904561aec0ad84931eee21342a1838509f636ac29582470b12085472c8e7f1d460cf41c1820b0f061ec23d7cae120f62baa2a1c1a30a850e1610d80551886124c0d1814705d21b3c36882e503ba077c43483850f5e069c32a8475042a03c21c2c0551886051c249849703460b940ee926f10d2022c13b81bf200628cc0f841478346230c0e882ef04361b4436780551886139c0a38385048a1dce94b8ec6887b022c13b4385892621348d58854828f086c0d188c303a20bbc308805527fe139c0778c43054a3acc4268e8f1ede08ac9da81db0ee61ed427386bb02b63b446f18efb070a03540a38f6b087a205459848c38436139c07788c313e60b6470649f383460154621881b1d663cf445648c38436139c07781a300aa310c42691ab1d1e230c16c91a5092e0f7481948c385de1b443678e250926215681991db0cba47543d781a6843705e40d1c1a30db20b6c8668f39062201546218205909a37020d1c107021205bc0b881a30a32144442a80911b0e09a47d9889f048a022c10d88c3040921560848869020e21540108055188605c44f981a302de139c4fb82450b32085413b88ef01ae46c47f3849293ef1aa4288851910d20b8c121937112e2166c79383ff0856385a42ac0551886068c0b790f90d52146427384bf0436091417182d726e2206c2cd83f9086a099c9c0884d0fb1068e0b8816f02120154621885501224abc1348dff113e022c0f68417034632cc89e849317420faca0b8eb290ab2154065889f81ae417242ac055188627cc4fb843510aa2c441f5485589ce015462189f307ba124c5ab88690212041c21a82f7097e03cc42a9297276e09141718c09109a24940f681151d5a227c83d84e30f7e) (ReplayFast.packedGroup 6 0x8c0bc82091e1e3b5c78b86d915d21b0c526402381ae0584069810f0486034c0d48ed715d23c5c6d381c7020a407c011800b000e41ac7388b4f04c63a5c65f815f269a1a2c78442639ce2071476b8ae91a9640c4724803d1a4e08d67808a93075203548e8420981a624c20b0c5ed02c1071e0d481c682c314f406981c90d020582082c1a9020a071e10f8df0820b087c0824161a08e1c0c1dd9054820b36c40ae8edc81a70414069821f1e11057e738833d1a8608cc2d5412187ca339a082c0d3054a0b7416f8c6d10fe0f8c11a821f0a6a0482081c091138d034e43f82350bea0f8c636815f004e034c0e382df054a34740818da702ba3c4c1048cbf020a39c43aa872902c23bac1d2803f0a8e20f48e8880d08260fcc7b18ef6841308240818c6d10fe057c1f1823505be3c246d380d3038e0b4416e8a93050e3bac2398262850f369c6378a93050e3c4c784802701a6071c1d289ff08d6098a143cb4f00ee10f477b4263952631bc01388a309263c4c1438eeb0a8e00fc1d280d70cbe0cbc344867718ca341c65b8c551dee163c13180771c921cd440f8938850f11cc1ee84908413040c636801d046a0b7c78480d71b4e0b741eb8c4d02c231bc549843308e6108c4518c65091d058663683e302ba08d40af802710fe034c0e382a5197e34a40828e7105e21d648cc873d1dee39241d38077007a1cc2081c2df1a3a21fc11a83e318da0b74152810302433684360815d047e355c1c1840b1de64694778843d1cd5040e1f182350d820b7c68e887f18da0b7415281031b4a057411f8d570706102c8108f671cde10f477a410387c608d436082df1a3a21fc0af8c6d05ba0a9408181211aee16ac0b08001067a3674231828f1a8632246d141619aee16ac14341218d82009c069815d047e08246ab838308c639a473688830bea071c251812113e60584235845508a6005c290840282c3151c1d289ff22f601c43e589e9080504862398d5082070b7c68e8103054a31b411a83e3047e1b0443f815d1a860cec2fa815f004e034c0e382d104863364556918f048e3f8c01e8549254a22543bd81d3101e01c471c410387c608d436082df1a3a21fc2fa8c6d02be071c16e82a5062e040c231828f1b4610f46ce83a70b1604843b5880d0f3e20dc48e862105e24652090c5470a92366c3a78d6c82071b042fa802701a6071c44381030c4605840978837107231ac6338795104e247415c833f06d204846cf843d1b3a0e9c2c5946b101a17545f585450a92481a090c7e10bea071c1d4949122ee126490b8d9d0b1651ac40685d517d6152409045239f963f3211ac23505be3c5a11ac2d10d7e336429183e318da057c43f82df1b522c4411a802701a6071c7398eed067a163403a8fc9074a00fc87d4235846a08fc6bf46bf85be2372291c2df1e150f8e1f182df1db10f8e35f8ed507c63b44636887f02be364c6668ed71d96318c35f8ed50a7a17d401380d305a21a2c66c8e5f0b1a01d42918e4107ca40421f1c3e31da11afe636887f02be364c76b85f501a6071c1688ed11a9e333401386bf16223b2a35fc3a5007e151c66c93c51cbd057e0af801d1a79020604885850101057e6b78c6d10fe007416f815f1a9a0a942fa80d31a5e0cf49108d0e82bf35bc00e82df05ba351436c8d4d02be35240bc86be9a8b007416f8d4d1ade00746368d0f041235ac6a24d6f803a352a6b5c43d1695355e015815d110d33be677808090ff0b4443f4d53846a468a6a8c455002e51da6a1d0ef05711afe35f8a309a5317d48284d1b9e121b047854d0184ee33041324ccd8a6a3b5a660c24304f127ce7758e6513e6366a65fc15d0056034c2fa833d1f7a0412024c03300923dea45ac151116932de25193b7070931b616e8c6d1bd13226251928098db0b746ab82dd1982379c1688dc918da32fc65b82df1bd6322429a8b111bba0e942a38ccd19b2370a666c1c70b1a41148c04cc1843e31b66608cb7191231b416f82dd1bd60b441528ccd19b3485ca4382431f9933363608dc3081a0e0c0008de502b640b425184ea99830b741688dc8997f0b7c16e8deb05a217d40018d52996f0b746ef4c8985ba3752636c2dd1baa0b7411f8d5698bf032c48c4bbb860632ca428ca0110a12eb67638b4b0262377a5d5c14f02e52ea655493d896b7081c91548b98122010a129c5b904a514de45c86d683b714dc3f387e10eee20dc0ed85ad23c5040e06985f5020512c6258840b1b49285627380ee850f0b2c06985f5050d111e2238f6f053d12c65ad8dac834f04c44d1419ba41213c436886cf2416069a056c19b0961006600c80ac8b27164c50a44cd899a37d2120c3810481183e32b860e92a313545d4488b9f6235420d1c3170345098e131888a815f02bca22415182a2395a1acc15506b114564a8851494c3073c53044e39f1a138a514c8691981245e48b8fd28e130e4c38449dd8a7628a23edd37313b908060e58200801b00343ed4135826a32da414c869105121063908840896306342584a5390d2294a1b5c36b19b125c64348970975306dc85b4ba398a644b2476d00107de1aa44764129823e2864046895e814f04a405340c3837642a40614b55a2da43c2598cfc70c3e166a588c3dd15d710742194aad848633b2190c8b906412a9e4298437007527fe01f91a722f527962e086f093a3)) (q (ReplayFast.packedGroup 6 0x9467e8cf70d82334467b86bb000a10cc27480cf09462c4420f84a9092213cc89e849708aa192c21c85a5127e32ea067ccf7007f102c66e4025881a33da002ccf7024233c40028c5107ce339a002c025000a2424648402587ae1db439483b51256335a002c02519fa14d448e83d709f213dc4958cd7074a0ed42a38911007e1f4465d878b0486034c6658ca1230207142c68075240632b41dc8005067617c406782a092570f74673491d87ae33f467383e507ba0f9c67b8cd71a3a33c462884f7122232ec1da87d10eee242464881e31902034c665823f05962a1244fc89f1fd9242611e908a877b129c1e9430b819a0f4a0ebc3e91ee901062a384f909ee01040eb928707790c1618583050115231618c827f0f99113e0df849116ae44f4227814f07a522f65208b530b5a2f3244ac33d00050da65f18bb1174e0d845e341b9837250a209cc05d0366200c402875d1e7e04e40c48368803f099c00f489194225224538435d803e099c555401f95ee2a444e08b1b003e2c84448836f06ba2afc57386ad09fe1edc58f4891963627040da8091163a201c841401f963627040da801e900f1f0c40388a4911b06f40da8a108a8b151417d4887910e0dbc1bb8bc6910f2e141b98b4c91071a5435586f890ff169c931485d84ce00ea429c2391ab521462f686810b0914de866855f0a6d0ad665382b5056e242241fcb0120f62cd241ec1970c41035e06b8cb69073035c5dd419b81ae066a040c0d7010120de06b8c4e901b035c95047e581ae27923f0c0d71c551f3e06b8d308f93035c4a2432181ae0c822ffc0d70bfd0a9e06b82a68f4f035c6a0479f81ae22421c2c0d707091e5e06b88508f2b035c70e41d581ae075211dc0d7047502ce06b80b2814b035c052478f81ae2552073c0d701cd1df606b8fd08d4b035c352429b81ae0a6a05bc0d7016d1dee06b8aa083d7035c0f5476f81ae312203ec0d700f91dae06b8e0e8eb3035c7f3475781ae381a3aac0d71d6d1d4e06b8f30826b035c09a446f81ae11ba3a7c0d7107d1cee06b873a8e9b035c807459581ae16523a1c0d71fc91cfe06b8c848e63035c745472781ae3efa381c0d71f251bee06b8c788df3035c81146f181ae3fba364c0d71f6d1b0e06b8c968cab035c32a46bf81ae32d2332c0d718e9192e06b8c648c7b035c659404f81ae013a311c0d71651013606b804c8c43035c46245eb81ae22f22eac0d70f9d167e06b87968b1f035c364458b81ae2172296c0d710a5106606b841880d3035c03444fd81ae1dba23cc0d70e8511ae06b872688c7035c37c445b81ae17aa22ac0d70de103a606b80e8889b035c332444b81ae27f221bc0d709f90fce06b84368667035c199411381ae044a070c0d701c1069606b81a487c7035c6434201a53a08021e9c0d71e090f365f08bef06ba300a1e3c0d7039a27ea1d3c27b072b1844079820887272c343db89bc87233f6406b936f0e7d0e3e06b85ff04510da60d990b0856706e42db809f0ea621aa158c2b1056637aa19fcf7f161e136458542ed81ae2a9a16fc0d70332096422642dda7ba159c6d742d18c5218c429542b980160a4c766428787a6147c0104263883a0f3211ac60123bd082617680d305d107d60699074838f0244319884c8353107c219419393ea0de44d141618a921f920afc5c31d0103fe4e0899f01fe26d2085c473162202545919005242104163218668817b468450b409587ba12441ee843308462c44239847b08f20f1c04a8b9d092e4b7433f867b017a4a84364886908721b3c58c84e9146a14fc39581050f4e318a082c4170a8502f696e8497173a0e541c9819307221bec90880dd233629bc8c3859b08b6246c0b940959f56484a03dc6cf0da213ea03bc55318ed00f6069810e8047008c0698f13007a042c04a8077045646d4738801d0662352c17882fd00f6392203bc10b012a053401e91b500ee034c0f28a0125a237dc3804095807a39c476b8da7046600f47388ed7062e034c0118077021606a40af8e971f8205840e383411e2e3c042f98de901aa2a4c0ad81c51e2601d4015838f046a1d543ab80391e961f843a6844b012a02e404d84451a9602f4082888d1569071e5498ba682bf06a401e8e711dae034c8ee410b821606a40af416181a605820d4c0771bd23b5c06982b115d23a5c0b0cc9d0016492a0afc0d31dae01dc0af410b9e12034c03b8de91dae042c1658ed702bf167c50e410b807a3c5c3c791de820b0bc417e8f3480ef034c037807701a600f47388ed7020a3a5c8da91dc820b034c86d851303c608ac01e8e7100463c4c3588df70c7a3924178810480ef034c86d93410a26078c115803d1ce23b5c0118f1305663a5c3588df70c7a39241788077020b35bc03dc33b03ea1dfc3be87c91e8e01ec77b8bdf0826107441e8eea80ef034c085403d8c9600f477b80d31dae167c082824300ee28740bc929712b9041676b8ae904863ec201ec03d1e1101de76b80d303c643ac5748a84807b034c6d380771dae008c789803d020a352c1218aad03c607947a790eb21d239242cf852d0a2200245748247044e28743bc90430ba206fc660410581a624aa01ec0d312560f5c0118c4d007a192c6f4403d9a96034c76b8da702ba03cc0128243155a07947a790eb1c92143c0038ae9038600f41e984730469008e06981050352) (ReplayFast.packedGroup 6 0x1bc38f801d039e090c3a1852b006e07ac92586ad11ae17549d141eb802e0a4c11440eb8e3e073c07582fd04de061c05486ff04ca1ab49d3822081d70a7c075801703d5013606583eb019a0324215804d041e0692164d495007509d64d789a7064e268a139c53b08c616020edc4fb1f410406018860303b61444318853f02023f041508a0b002e09cc06e8227080607bc4ed8ec684e7076c3188031067104060a690cf03b618c4018860302020374481827904de095c04591db1ea60a7a0edc0310c06076c3908273256218e413a90cf05124a5ca0342758062180c0ed872104e6073c46086cf0d2a4ac488e820304ea0a8c06e87210d9e1a5432e8a01006209bc1329297088109d6005801300ca022a101c3090ab6080c009841884e7432c11ad25b02f108067a0921a83b700c430181db0c71030e04e80c283b70b5406e827883af0f241e2843283ab21a44604187848e0e5c4644175801205d2077c25b271100c6312862b0c5a1c7c43481870d5a433c01886830cde19fc2c480dd0d8a232451c8273123606fc3cb40318e3e3e6c0c3911f01de18b43128447219e1ab4434862b03aa3cec7af91b91946234401888df0b262ee421941d5830e18940a686ad10d218ac96881d50cca237c460843483ab061c0a692d10e3e18b431290cb219e1ab4434862b01ba076c397881911c9061e0c380dd03ae075401d41db8cda116c13a86a483ab076c0eb81870c5a075479e8f532496231475941db83ae061c06580dd0075075e0c3871f0c5a18ac31281d502f21b3c06e8869113216220eacfb303ae1c7c7cd81d50c5a246c38f874d08110756315886903ae0754316891b044207bc0c3871f1f36189425f86cf0e9a1a5446f88c910f62cfa0ebc1d524b61c7c7cd88690c5618b437a86fd0ca22394866865302de05c48dc858b033e0b7c2f4859a83ab061c06e41c5866207e460b41878c5a18ac0c381e50d061c7c7cd842f04de1a0c340867110d21894315862d0e3e232434a83330d9e1aa40bc8f391e56496c8dc891b22de121c110886504ca080491d8f9f174227545ba8b7316ba2de49948b76830f19c443486250c5618b438f81c511921a5419983310d9e07e40c341c58c5a07147d9891b048a1d0c11441c58d061a0433888690c4a18ac316817914023cf4367866511be230421a81bf01960cc42198f03177240dc39d8314830f05e479c925b06290006000818682f7000439b414580021d9a092c001102504864a68ecc819f2c8c36140858d1e2c8c329903c808314ec235852a807f14ec2a891c6805b139c3558a82805719fc40b402588ea1a52002d13d0f6a3dba000c02519ee001400083d7086500060028c6b007e0f5c000841f19ce125c2c786cf1b1900166358001000a32040168041010a00ac1df886919ae33dc67383e7091a0f9462880cf19e21f443a38777126a242465d8c910a7e034c11a8f3d21da05ec9e5402b98d600140168c81024a13cc27c899909ea30c44908923005613dc0448cf7081a00fc67584a319c60354673812107ce0f746788c5113fe335a092cc6b000a00b4020808509ea13cc27c8c31029e4b42042cc8109f213cc092808514d504964348429000213d4279808514f229f467b840d007e1694675841f07ea12a453f86d10d2a1954665853f23ea32441638a48808300b463584f709e6010453b8c2f085602344ce4041805a010427a84f709e630ec61784e7085230fca3c8c3c808300140208cea805b13dc2798c23005a13cc0028c8118d6299c042c15d199500b60028c81000213d42798025005a30942738c1b19ce0754678849719ae0ed43e88777000213cc3418a0f197603f44508bbd1922017c5ec402599d600946354041897e05e2016c001012a339a002cc6b000a00b467b803f09f21074582402d98d624ac002ccd7005a00143e88777008233da002c4f909ee00141db8c51007200c40eb404180023ecc8048c90805b000467883b50fa21ddc67b802d024a3142016ccf10a5e0214648802d047a010491d8c9a824b24247d98c90819f0ed40028c56810b3ecc000404f87ca525a002c4f909ee0512000cc6b024a021467e8cf70a6a001427a84f709e633740e28ce3075217cc22487e70fc61ccc3c587cb0866107466b833b1936000490b89371876328489e858d24ee143412391c28003049466e800519fa33dc0e28ce30866107466b841f08420214224840d19d61f8c3e5800109ee13cc25583f7019e282c619913d009e063c0cd8484809f0cec64d81c909ee013c0d29459116233c4019917b18a1033e27980ce838b33dc0e2840d19d507160928cdd010a13d427984a3186900060928cdd010a33dc67e8c91081a33ac0e28ce3094600040778cac800333f46488cf7010a049466e81c519c61034675843d1942000466541c5805a11240ed82c9199504962058cf6819f30dc3608cca810b339c67e8cf7019e071419e8ce308c2320467b800508660cf4279803f1622108420f917d0922125c905819b091605c409288690772021494b87710eb211343a48c29006a2f2c325852d1df10ee6665823f10d244f401f84f509e632841dc8c41171a0fdc12280350ee10ee627a84f30e3e139c8678419112a2fca19ec4f509e600fc2518079087a13a42758003223e32845f9833d19950cee27c84f712ad07160128cea819f))) (q (q (ReplayFast.packedGroup 6 0x46d2352c019107d04065808a9b0d4a09e449e810115dd1a960488013107d00b601682788d370c5c580943b163d1a4626b8b1e89cb27245178b01167a2ce41bc81b509ca16947f090968cff517c55d41ab90be0de486f81aa8b4f0e040d884dd0b4e21fc3718a728c7b05341448adc8c734eec9c793f70cb620aa080d11f012204041f7411d823a40d2300d217048917ce4d7832514c517c6287851903f2333a1abc35715c117a618181a48bc314742ecc211048915ce32785731e6d17568f68f511a3d171e0658f528b3f0ecc5b545998a1e146c3278e308b2f01bc0df87e08b1730a493a8bfe8b13170c2df85c11d2a4e6a1eac48d06710f461e8848d07a901de329828919c2262413380771f8d160e0488adb15520c6442683171aba26b447e8c431931156e32988e085ef1c3c15282f70cfa04e217bc2a50cfa0bdca278a8a85ef0bdc5b6809112e50bde9a482f6827304e48a642f792ea02445c142519162008417b83c904a2109a2a6cf630b3211ba2a1c0d31fbd14d630f884c8a57063c0cf8f390f9d1436146820889ff10fc18c44fb940a375227ccbc110da2f2227bc08f130113d60378a051b9d13ce05784e8898716942ec86630bc112de37686f50dfa449c23c429783ee0a5a15fc2bf057a37aa257cb230d661abc31f44ab83ba5152017c02f25dd126642c848780de3752242d1330b2d118e3c2846288e71a1433981ea88c314b42c140ed81da4d7222dd13d18e511561818c16889f27c459b84df1635070e0e190fe889b3fac19c444988c617541f5444796124b1220cca33259a4b52206c9c5138250ec4dd440b8c7a053c3b74309939616944e340418cda1bec020430596fa275c1958b6680cb0c5c2a18065060a1ac40bc8f3d062e17b44348019082e0c2420581df05b20a344608e670bde1a5445684a52065102e18b87cd1cea399a182c065062e17b41828fdf01160c243e690eb1ccd0c1618b854304de019416b828d01223fd418481f9062e00641828c63175a171a182c26f0b8621a4182852b0bde1bea182c179003217bc34a84a90ea1019603283171eee17b42058f3d006a49140c78091107a0c14733849288170c5c7bb840c80cb0c5c7bb840b00ca049c206c27f0925102e18b803503ba3cf44624065848602440328269062e0064045840b1f421bd43c283110fb612a479c440b84d2022c2f781da860f272c1958b0281531c747674019862e00640098869060e02a42cf8653063102a618b8019006202a2201c40310364012201c8691c890c1e45d8c428347046c99d401380320c5c018801301532c8c3d984ff0631004e0098317034609e4065878680270064018831700260c1c3494013880606fc00c80310e3e0c5c0d180cb04de00ec7cc80a923fe1b6436a93710f4e1244205895b081a113c728812b083a2494009440d862e182c18c440b803200c418b81a3182e476c51f83192932182a201c1a304f10c1e018871f191508d601886d880331f34434884d062e068c11a8f7709260c1c18788f7061a196c32b91f51e7a37ec00c826e860f068c2064235862e21340d18235142a102c20183070831110636786d10d291066456840d9b224d92201c1a3109a0c5c20583131e7a0b5c18b91db0926100a205c1a3109a197440d849305b2100e2179364846b1b64866938f1e7208d4188424d840e09321e9c4af07090ee606583aa876f4a441be882d227d0ed61088278875b2a1c55c43a9a57e00ea1bfcb230dfd0d96585901b15e50d5e4dc831f15990bb69ca88b68157153404893f105da0d5c2c98d630156032c6b2803a86af4624055c2ed0156107c8d842ed8866107c06480cd05d90cf623b849085db02443ce86f7033a4dc4204921307a6484215cc6f9081102ae04882671ee5004e32980130156001c008835711c23b3436d8091125214ec4ad819d057209bc4e182ef05410ae606680bc81570244055803712b64fcc8ed917923f502ae048865301561bbc37b854d0b9a09cc7d088750d2102ae0488f990ca64dcc8fd82ed0aa245e4020890723b63ddc0958473211a091c1ae845f033641344064013815602447cc819d0ca6002c00b801305020ae447088cd1d9a06340df8fc11252423429d85cd05da1a5425b8e4f0d710bb604886530dd61bbc34282ed086647ec2a885810a7a00dc19e83578022296219ed17904ce0a0a19dca850b522b1a17ed48b0c024cda16fcb0f06e62bca07fc091201903e607c80fe855307dc5b142938d1e2c8c110c6531b5506e638b81b8841f179c34a41eb8d2a23cc3a641cf80524fba050c2a9168a02820d7cac5039e2b0c10781af159613640f5420f839e2b0c5628ac7153e227450e84db10f21ffc4028fa9105e083c56586ab0e3e2ae480c8e6102aa1c1418b83190ac21bfc91587b3040e237c55e420f958e2b1454f85b91e2a28720e7cac7158a1264261820f04422b2c34d81ce84431c7c73081550d5a4bc2107cac5158e1c642618501100a20bc54f85b903d62b2c01888b70ac2206c8028317203107ae5638a9f0b720eb20e7c5a5143a0dfc539415599a60554511836515c105561b88a2081d70b5419c82d50c0618ac33880eb03d6055400581e90489055616a81eb0c0618ac33886830e3e073c92586ad06ae48ac34a815511a64a9c8d841eb85aa180c315867101d60cc417e82670062) (ReplayFast.packedGroup 6 0x44f435783310996034c39540db826e10941e4847b12e231ec0d281e111e1035e036881b062e10cc27384bf0bce21a40c7819102e2124406d8c7b01a6035c20e8b4b05ee377c1d680fd0819035e06b842681b7143c09b8dc7070a109a001c8690bda00c438f843301b6143c28c864f1f76000c0c7826f092204dc36d80d781ae122a001c8690bda00c438f91ff08660dc406d850f0a323eec03685e70a360c5c27384bf02b61aec0b188570aba1b540b98fb51fe2124413781ef227a02d4849883706625184626849b192a0a941c1800282c721a4018850f0a323eec09b854a81b709bc38f85e708660e8c34a86a710d217b401891ff06e21a340368333086e139c05a83b502e2036c1328227001215040698f4e81b70c5c25f8257257608240b18317097e3d3c004800b0e92116406d43b5886602d40368317097e179c35283b508ba4bdc95d832f04ba11bc06dc0db16960bdc1478e1b09ed036e06d924116d11176025931308dd0ed605a8ce518564c1c0d243a38062206a1b8c03108050d161da8d2085ef2c1c4b4805d138108ce93a8a2a835739541198d82830306640c8862082cf2aec74e8b06827b2a5c4d88a85153a0bdc5464103827a2c740818ac7138e2ccc4a8880b0f8a44ac57f410382ce040c13c4167963a04f4599816720922bfa0b3c167145a04f40818aff06c22bb40c0863d04ed060609e8aff163a2b6c0c08b3282cf271c58e813d02062bfc0b38aed0356050c59792ad04ed059e09e89c7163a1d2c57f413d95fe2cec09e8a2d138e059c56383710931059e57f8b3b027a28b44e38b1d02062ccc812902907462bb454c83170cae2b6a09ecb33003241ec57f410395fe2c74599810320f60c94563940f15b604f40b38013167613a424f875082cf28b427584f1204a3f6c576413d963a1d1c59988a510061ffc3f887f5027a2c9c248842b02ce28b4a418faf0811059e081811b0e3a059c81284cd209e2b1c5768b2f093e2b6a09ecb33114a200c3f5871d005a2c7408181b50e8604f45168167204a03ec5638aed0fd21194702861108762b6c22e413d8e8e12342198b1d16661d0c45287ff0f5a040ca1d832515b6004c5638f7702562f1459d827b101a2bb409e836106891d466638aec8e9705040d5474796661d1c3a18eb28e8f040c18b832515b62b1c32988db16761d1c26a8b1c8e8f1d1c759901b064a2b6c1b08ac700ee2bb23a3ce210e870c5c83d8b328e6f266c4a9832b13211cce003801103ee238214ac521052a08a2175ccd505d519560d280e914e90b3615282cc8317406c82c8c031faa3052012c18b0049179671b8492873b04ec32a8492856b09dc09f8278855b1a741ce42ab856a0aac16182ac89c317945df44c993422aaa016c4e1089e00b400c9038805b138422784bf09a6132459688770d5600b406e8f9527d2113417081788e5f2bf43f789c489c334b439784e116351cbe6968a2a86cb28941b2469789d6286454b84bf1516406c93a835f088e19f45448fdb1bad133626686e1034516fe21b86ad0d2e16fc53744ed8d9e13b2126ca550196093401d833901a600ec18b8307885e34ea126c42b1bc2093418b874b1e16138c81c86171749093613380911d662feca078e8f049a2aa418385a514a115c642683371d6513fe27f87cc87770eec2b842fb84860bba0e9c1d305f5170e24d932705760eaa148c0d301160a442e182d919da405c6bb8d931b0216ac963429181a6022c676826f0b8614fc16c8d9308320a448da81f91612375a2e1c0d304de022c2e18ced1b52198c2b08d1d01161744271872316461bfc39e8c950ade20744138da71aee364c4c28d528e5308fc8c546ed86e20dbc50c46b58d6a27aa101c6ed04051abe0cb88388d4b1bac35745f1832e1a922f2c2bf0f61020e37d8082815b0664056451f8a3e17c2009c09100250ea601e83a88b2717942c940e78332039a348c19f0d211c16170930888c30f94230463390d2341205bc0b71d99132e4348d5e874b032c5f44399874a27fa153c3990c650006265800083930724153445199b61a520a9c15308a11b560cc878e8d5f1bdc3d346a5829640ba34dc31714250a5e069829689671e5496843e38df612ca148c86905210f363b583e2831b0f345af40e7831a039a348c18f0ef90b163e6884d05120c32156c2ad058a36d2155cdeb0de60aac15a465b9dfe379a26fc5a509be13967f0941089c72cd434d81018cb6138c080869112de024427246919562138c59e81011c7e28ba32dc4e3020209a427244e38d222a6c58086a5020228bc0d886af0cb6201c271465b862e1f344268657a71e4fdc32d865710551a460808a2f0d221a9459c8101145e1b5440588788dab1f148428b008d5f2c7c5778101145e27248128b008d4b1a6c0488721020228bc46389c916022c7c812816715de2b241f786ad11b218c41d1884d27ee086465743a38e3a402c40587c507451a6e0808a2f1536136c1278b0082032c041268a9b02022cf41bb869a844f096c11386a90d2909363528b3d1602093456483730d37406c26a8b1e849b093434d827712de2c043528b3d163e13547fd92750f1218f4426469b960206f41268b390d4a2cf4133890d15610936048896f03761a9459e88670ffe3ea4580869b04d21ee44858ab10f120dcc04e8ac9109a338414481ed049a)) (q (ReplayFast.packedGroup 6 0x526410442e98276206c34a86ad0d56015417491db28ea2d5a174c60b0ea607743e782e887170e2c21583b4871710ac461838b07ee0ddc1cf8b3687ef0e2c2158606873f02440de837702063f5458b438b845622e21a0c0dd1bc1028e0518298831b178c1718d1c814710ac05183411dae06342db8d33073d0d062158267076a181c74381bd1751028e21580910b4a22e41338b1718b60c247438b2115e22cac5598527112e0e2c05187ff203a3ea41a090c2879312340958109022a14ac42684bf085603cc7638f6304460f2404884b4879310ac048941320f6274c5048a0301ba16dc1b88d32878f0424064843305ba14aa1dec0ab11fd0eee2ac812b176606921dac0910206181c83f89c5162606d4a1143af960626ec57e8af5151600b40db85b710fd0e8e54e82fd805a49d44e282fd16250e5e4df90c51d850e0e1958d10833f0244217819f012209141338a951f1e29721b8c1030b4a3b6c93a8b0286a70ef422c433d8ace138a199c4b11e250ca66918e3286274d946e0412d8bf604b217ec1b50fed067e0cf8a9885bb03cc3aa84970922045423d812b05ba13a400c80310e3e0bf4189832903c652646454329a6e247fc0f78fcd23f50c4e0488a9913a60ebc2cf42fd837e0374133805506624dc4357863301a64dea16ec755092204ac23d80cb067a21a424b84bf13a2107c25483f70c9614b43ac831907563dfa164c3dd0592109421942c987ba124423d875508660aee20e840882670174099410d821a3d6c70a8492852b0a5460282a0854f06d427242998122040a13fc96712b22bca13ac82924560544a0d8b9e84e7272c1b989b4833f35f43c882dd033e2daa0f9ceb31e0e198c785419f90fa33ec6be4199957e27041928af681f3396c15886f305963722030ceef0cfd013e03780f8807f0c9418d8a4e805726cc13a83290be500a616a804f1d6609cc712819907ae013c49782d51d6617b429d802b1a2a00fc7688d470052392c13f87750e8a018405c9171125e013c6a3804f0a7600ac2f68d151c8e14ec01585ed1a2a00fc0278e4b048e0b54759827303320f5c768819f05323d2c0f991f30a1638bc4258dec85333acc3b6827f1c49067e29d802b009e0b54759911d033d09fe15d802927da3c22139c02b0f9a0b640cf425f8b4a13645ed419f8bda00ac16a853b054e21320ccc02b2201048e38c85b90bbe1b7c731402b8bda00aa057d39101f603f45244041a0a6309a015c2d5005609dc0658371005602bc43480410cda19e418c862d0c4e1b1c1e386fb033209dc4938244815f02bc0208679009e14ec2c0827302461aac1d18c991e12169408141238cf20b5402784630c5a0982057c6790a7602bc2c082730d5a327c33c80af04e600ac027812306963e3c8d841238a7602bc2c0802b04ee032c0cc8123116a077412241238a7602bc33c896b005601040cc82fd048902be434802b04ee01040cc853b0aea277c14c8113015e180c9d883c705b20912057c3530856164a020c02b033219b433c82d526e601042ba93810c060f1c31f80af04ee10ac09190f9032e10fc3cc824482471cc448b81230625066616a804f059102be015866d05aa01042ba938105b2180c1e3824504dd010616a86790a76417c4b589290b0209cc7cc819d2376154402082d90c5a0a2416d86b9006e156c057843080830b5429d89290b0246ec33c827313ba1ab464f402b8cda0b54027853b00560664020905f125200ec42e91bb0626067c680826504260844470925b006d06660c3825f0ff901b605a9056808300ac497857500820b54027803b00da091c1cb853b0c060f1c31f8187048a1ad447a406d85aa013c01d8575008214ec3368247072e0ccc33c830f04fe097c2f58d8b08d612ac1224041848e0e5c336867905aa14ec02086fb04be3182015c92f009e0b54015803b00da097c2f5824480db00ac0368259009e0b54122803a80db0b54027806d0332098618c8eb28333091c1cb86270d8e0f1c3de406d85aa013c82f885d087100ae33c82d5009e14ec7d9888b0486099c036826127e624a46808199033e280417e8351005613fc3168e5d1da100ae16a802a85fb0b644824261809e222c1218fb305aa0ed41c1819f04c23acc12383970aea14ec08988f30cf211ac336804f11160b5427f82d903ba03c422983df05f90ed612383970aea19e412f8041009e46c21d1c2d5009e3aca1c1c247072e0b54027853b04ca1ef40c386c70c061a6c759406d848e0e5c036924f22ca00cc7a990670d8d0cce312818706650b56340838510a2013c16a842b09120b54340853b01224db468a8383009e305c29191b085ab17b449882e105aa21a4340853b1a2a15fc9b6854f003a0cdc13b82790776067c1328213006e3a221c2c0d3067100be0178dba870703ac31a437180560f94759402b9d6614ec01540e59c9a2fc40728ef2856b0ad429e851106e24234008822904890dc629e813e856b0fbc36c853d00aa0ad413380cd130602f217bc86911ce044a125c4db21cd04ce0dd92fb18a604ca0f0c6dd0dc6177a0c8c2d30e9d05ce344872482c72e4c83d8b9681f3186407c8dea826f0d8c3568a3c81b700c402a824a81af10e4001c0310db200c438f85e710d217b41b8800304d2400435486a71fd2035c018881b0866139c38f849101b61b540b98ff10916) (q (ReplayFast.packedGroup 6 0x2bdc2d281d6831b26b42828af681db26ec97e8803108613744268acf0f52190c9a7827b072a19a205ecba5008601440808039017a0de43db899e817b010c028810100724bb484f899e8167014401c8bf72035014657e8b37007228ac1bc8299135a024476d803917ee1392021c0910206010c01c87bb135a02445c48afd166e32f42724043817a02cc01c8091135a019c2d38381222213740288801049e2f9c3c68043227609045ad8c0a80cf019c51140bd8072111c5188847160502ce54e80391432444440587c510be2a2a028c85b222220043b084dd20da08dc1a3404381220c0201cc0910072014402180510072024408180bd0166034c18b803900fa0c1a05ec5a91c25014605e80c9016603b436c80510eaa3c2403e940a80a302cc05e80ed0db2139c06981bf226a3cf4784826b00a103b605e80b305c218a479e92d101da014478440bd817a06fc0598fcf20860b4c62a40bd81660c5c01c80910206106477e87af20c600b41b58afd054e2712059c0b3002600e445c80bc83170f7423d8490817b00e405e826e8247024408190e106b902f609180bd036e068425f80c90166004c01c81bf0196024442e818d0206410c33a93d91faa0f1c371842b03162a3c1cf83ae817b048c06480b3002600e40df80cb017a21740e58a9717f6410c33a838b078d075e30b862e834302cc0918039002606fc7e781a103970244081841915fa2cdc0da844f09c906860df8fcf024602cc0098039036e0636048810308324f6462d81598dc637e2091c0390166004c4d889c51c022d0a05ec03904dd02ce01c8091020634ec038c5a91d71014603e85e5115900e602883410122040c03880cb02b206fc02881f100724b440a790031e7a2b04133822b0172034c1318601226642ec1998b4b1c524dac19e864b236102965528cc315e9028e64c836106ad01c602880551bc10146133805100e20374118407185a6098c035cf8f18c5014607988690196056406481bf04ce024405180510ac200a42c28055014a01ac7e78675097e01c410382171166040c25a9061024624ec1b8407184c623a4893406b814a028c04880511f3200a4133822b02b60a9405c80b3048608a4716807100d502ce048805100aa028c7cc80b3037e099c0cb80bd014a00a44348263048a14f416b8ccf1d66346c64c40b381223e640658159037e099c259838f0be24fc412240a5814602440288f99033a01542c280ab019206fc1e3852d096619d42bb4051814603240df8267014a072c0288497078e482c34484b30cea1212028c1cb05a6032c052818d0486028c4348159019206fc133815b054a02e40288915066e02cc0eb875900e238940d08da080a30c5c065818d0486056406481bf1112099c115815b054a02e41268755069e38945d08da100a217dc0388286849b06fc12641cb814a06fc13381cb049b3f3c3f984088397032c05280a3049a21a40ac80c90eaa094410b8dfb116601445d081ca84a3099c3f991b083af294c0eb8ce8849b032c121886902b203240df888904ce0f1c24884b30cea17fc0a787f311aa094421940a5814621a40658159037e2224133826301ba093424b83c7092212cc05288f1048a0b5c3d581d7029621a43b88ce9236e03b2131c0d30489093612280d305c61a4c7598bfb1d1e04045d286171e15028e05183dd07be098c12280d305c60374349824c84c7028c1ee842b183d028e2158263048a028c1f28c1e84c7028c02a85610856099c12182d7236a3a1c227809102062aa417640a3819605640df888904ce02441f580a30926098c069824305ae03741e491b51eee1c94052840b19d1098e06583eb092621a406481bf048a098c7e782170eb1098e21581bf0196099c1228f6307d6124c0ac888904c60f24052840884c7124c0df833708b604ac259838f0a4203b20acc1dd1c05028e06580a301b60fac1d882670122040c2158aa910d223bc6f0844f0212098c0eb8dfb02b221a410b827484c7113c6f081bf04ce0244081842b155205647e788f917be13a47ee909c82b3040c74388970a0234cc8d887ff0b4a0fb43eb8415162d028e115807d091a056401680a282b303240df807d1f9e410c33a83c709d210ac2468158846302440818c5b0b4a3b5a0e6c02d00fa13c40e6422f84c610220e6c07d019607341b284331e1a35241ec82bb1dd1073603e842b039a111c1da41cd891a0f74215807d039a0334064822b04ce08c40698dc10b06194c14089f71fb208ba118c443019602e47048e26845f10240ee87cf08be19ec1e78e5d1da5073658d8a2720362bda0e5d02b069d01f61178ca5039604ec06681cd04ce310c43480d302fe19dc3258703048a1aa4356838f08f601f20e6c0cd045e32940e5871f027618b404882310dea2c8c35680d302fe305c13781cd044e1c0c2ff847b0f9108c609d871f0c5a206c34a422f83961c7c09d862d07ca1a2c29686ad01920334117887507ed08be06680c907ca0ba424841cb845e1a2c31681cb027614b4048855306420ad435483e512b632a420680190461103629686ab09d61b62117c22f091a329462180cd0276034c32586a90d561ab4206886104ce01f4122440d845633b40f7422f819a329438f862d01961cf42488c8b0eae0c5c069826704ae0d3c1178d3a876b02440818bf90b520ed21fbc60b0ea6) (ReplayFast.packedGroup 6 0x24e0498b03064a272a049c0371dca024c03e837d0b5a13640db87650245024e03e837d0b5a02440498a071412056450384d9076e18744e0409380fa0df401b808192163b9203ec03700cf19f469d40438122010c54c8317019601f4040843301260ccc033841d0fa616ea049c0810866462401b8043062e3b8c06680c90082087c08782d50d0e08ec6fe408180860c5c01b8ee3019a01041eb8067021e0b5477780370662087c2bc85750d0e0b54087842b0ca61be43938ec50895019e03e8067066501f601b8043062e024454c856100fa019c5eb909308560e8c1d7407d87ae04f2033c041006e0cc43298043062e3b8c06680911532019c34186890b2a16ec3c885a508561be4200844b0012246c17f8f4f1a69019e12a8037066202441378317019612fc849842b07d63d8c136804d0aaa0712021c09100862e2402fc0370122134457e89c5166e00b415381028087010c048830100be024444b8b470a0220043ea8067242606fc020865f006e032c06481a500ee46c45a586830d16062c19883331a3a3134178830302c2392203bc3ed081d019e5a381bf008200dc78f86770d121a2c198840902ea05e413782c910d2078c2e5875b02fe07aa02fc091060200dc51e8d990126019c5324043862e00dca1d8043110e0c5ca1d809106ba3b7c08140438122145a020c037067100e61dd84910d2616645b28e30806f010402f80d3006e0914021862d066e0b5407583170c52032406682671f1e02042158c1f07ba116c0748353081100de020805f05aa010c07580d3062e18b401c89ad006e10ac8cd819e806f017c02180410c5a0cdc02f80d300ee032c01b8433008221a416a804301d618a4316813b01920334137807d09261cfc1f58c1f070e03c203ec0d1025600140fb865480bf010c020862d019601f401d849301420b6402f8e13109a088c66c8ec68143010c02080cb00fa00ec8cd842b01423d8c31681ef1c25028603b82e510d2010c020862d019601f401d8493012200e4050840726ca2134059822c814318b4249863102761b3c36884eb073a1a5428c859b0cba11d40738a3480fb01dc02180410c5218b4318813b007221a403e919b092610ac05082e5048a3d8c05386cf0da213ac1ce869502a6086432e82a2814f010c020807d233610ac05082451ec61022050c0a10082010c316807d0926017c05c86cf0da2099c6d540a180860104316807d0926466c1ee80cb014e010c020886900fa466c1ee862d092602442b4813b0cb20b4431881dd05b210ac03b80390196028402180410c5a01f4249805f0173010c020862d040902861e186d109d61dec0ab847d08ea12f4a478c5880fb010c020862d012201f402080a105b2010c31680cb085602e41f59475018e15c205cc029008102861798043008218b4048807d8b0a264a03bc043008218b404882e105b60b8c03b822b00fa02e42c28eb30ae2503ca0b82f11eee0cf471290d11e423a6c0508f1c817301f403b804105c60b6c215824504ce3e2c8d8407d80ee010c02082e105c60b6c316919b092610ac7bb884d048a099c7c58ec680ef010c02082e105c60b6c31680cb0076124c7bb8e13109a060a028cec71f9a088a020c04100ee087c02891b080ef010403e807700a2010c02080d31c5a00e41eb88a9054a032c04880b91c522d2c9fa8e1303de1b2c11c4077808600e40488077017a22bc2c240bd80ee010403ec04300a2206c18b808100fa4a2a040c091092e07ea03bc0410086099c069824500a21b6401c80cb115213ac19b8fdb00ee33bc16985fb1eb208a428c8fa101a221c41d2407787ca46c2028c0430072014457588af007201044d680d3062e032c7ce83370102296c169819e80a3010c02086d901a600e421588a91ec609b419b8245008604ec04880c9019a17a460b4041808600e403b80bd03ba1b6402080c9019a3b1c275803909461f3c7524041808603b436c84bf085601dc05e81df00a200e44d68869109a01041f283df038e442c16b8aae80830244a078bfb0a0e1ffc3eb804102022374086c66309c504061f6826709c60e0c1cb40418a0e1ffc3eb833307da099c613804107062e6a076c051019602442c280ed1d66503c426941717420cf42ac841d066503b60288496817b010c065803b00fa125c01c8043103601dc065803b00fa0f7436c80bd041210ac2758e1301da129c30680c9061503b624983dd115a44f44a0884d1ec6088a05ec035021901de02180cb012201dc01d807d0926384c0c181ef109a02ce36591da80ef0b9c17780e30086206c02880cd04ce01dc24b86d9048a010c01c8433236210743f9843d0a9a18e4241812c80ef033406480510086206c01c842b0db209147b191b109d6124c4a081a5094e22b2028c04300fa3112021c03900ee014414c804304ce28c44d6890d143501de03b8561020101de0768b03007201dc72e80b280ef02f401c81cd01da2c0c02880431bb20c5c03b8c98820303b401c89ad05320144021826703822aca076c05109ba487c14c80430b4a099c0288039135a3df414c40bd80a20a640218039020202f458189ad01da2bcc2eb85b904ce2a92076c0390086014414c80bd02022c0c51180ed031a26ec97e87ff0fea13744d6842b15ea16dc26784c315f6127c72e418d820226ec97e88011076288c26e818d0dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x40ec2ea822b1d223c2c7128f090bea0adc29c86c11da102b60488013014e067401b80a12076033406492e70e76270c0d282ff1d66004c01b80a12076024405382670b0a389478582c3035d029e0098037014240ec17940a181423bcc01593cc8143033401580370122040c1ae81990b722bdc44680a701421272053c369208610b2050c03703320284560803881432bdc01b819900721584048810306ba16e401b81990056032c84a923d0f861f74050842b07d60ec42d290a1185902862b080a10026099c06680c9005600dc0658091283e1a4c1988f030e7e13f428d814f0d7e2e8460e40a1814203340bc8bab005613a2050d1a5006e0664015842d007101f628e8dd4808710ac20040418fbe24b201cc03700de00ac6ea8bf7008100ae01b80390672004c133803900561a0c338871f0026032c43480430df6003c03e86d70d561ab43f98245207e327203ec6cf088211240d44043805600c401b806f00720c5c20484bf1bbe007c93a8a048083007c9718a04807300dc01c87cd0026037401b803f807e13d493a84bf1b8100e601586250c5601040c386fd0e3e004c06e80370122032406680290c3e010c18c93730502237c01c848d00e21cc49f485db290a13aa038c3190dfa4e042ab869a808300ac312871f0026037401b80c9019a00a402086950d561ab4276873b00860c647bb8a4b08560ae2021c0a120f600fa020c6530cde0982015c02b003222a401580370f9900ae0158041085600dc36c93711c9e066c38f83391d6501060208013006e010c36c9371097e45fc22680dd24ea13d2028c3fd07fe14447c34043806e3b1c19c801317ca1c7c02080c9019a099c5eb927526e2240411d8b911c36008c7774041806e00ac01f803700560ce45f28a57003e121a015c013006e06fc7ca826701ba032436c937106720cc422684bf0e3e036c35686a50476363c248842b0fb1008e01a85968027008c0208013008600dc00c802b0db212fc028901b1dc9014609b8b408047010c01b8071015a34ec05980af014e02b401b8071016602bc69d826f0086010406680c90e3e47fc02883310ca601f40d2814b029e089c3a68c6303de16ac11f802280fb00dc038807d015a02cc79e80ae816700dc021804100fa03340648dcf1bc6377c19883390b2a1c7c32980b3034a04ac248842b12020ff2059c3e31ec102b60388013006e02444468b811786040c059835c80fb01f40208043006e01bc0648925037e02443698dc108123f3c056407d806e010c03780c90b2e00d4020891b00e202442739371017202f41ff8eef13ce0cec03e40bd88560b7205cc043006e3acc8d88749089902b67e68455066101c683d80128083004c02180370122010401889ad00e202b493a943b09b6040c1ae8a19148e02ce2d485b91ac102b60218041006200dc03780ad002501c60218041006200dc037801300e202b600f80ad1ba901c602180410062004c03886ed064a406c42384d3135501c60218041006200dc00980cb143a00c418b806f0e3e211c26d837506c604dc03886d718323ccc37f93af175901060208298814f0ce46e087730445010601580410856004c05380b3152e16a4a108b128167029c0158041085618440098043006e02b40df80c901662d444ec8b8b06b620545b08b87223e19d409590128167004c01b80910b520dbc4f3807c815b1bb467c40a7805601042158013008600dc93a8bd709b602b405385db06c502b6015801324ea2f5c25f8041085606fc0bb40a7837a286443189a90f6e29b2015c013008600dc00c89cf0056029c4234041808216ba053c6ed00560dd46dc4071939a093c4d1403f80de373c00fc0af1121004e03880c9037e007c6038b6b006e029c2cb803500263f3c2048fcd03dd004e021801f16d6301c03880a7019200dc2cb8035002606fc01f40a7812230342d48037176a281c07e8de880e300dc037801f176a281c60380fd1476375201fc75503de060c0539297066a50248d8401f937600dc048801f176e2d2401f8a4300de28146ac403f803e010c00980372031007e0db8043006e2a2c00f803f0e3e194c14c80b3037e004c01880c923fe01c425f850710061d7405c80fd19be04540d2814902964dc423c80ad124a375415886530e3e0a3c1378227047e06aa05cc5a9024501c603880b3807e010c38f8037016612fc0378a050dae04dc6ea40b3853200fc54581b7008600dc28388030fd602cc09b837b1682297c3088a0508d102ce01b806f09f501c60218235007f024408181b7265a20043b08a8b008600dc01f8037067201c201fc01902d600aa00fca8b006e024400f8335063a01c4609888517a9007e01b83311516010c01b8091003e3acc00c846d00de28142d48df0803f2a2c0db8043006e024400f8019063600fc2368bd1265a135c400876111f5007e021871f006e13d40df803123fe032414d822301de0f3405382ab1872007c64740a780621c7c8ff80ef01c2249448d91b91036114411390ba8143401401884f481270c943e34081a0fe3b9203ec4f91769010e01b8091008601f445e8eb9006e01f45658093006e02841bb8080814301f401b8ab8812700dc33e407d808601f404980a10b5a0df475440a1812601f4021809101420c0475c40a1812601f404880a12096311a050c07d06de024c02185a91d51) (ReplayFast.packedGroup 6 0x4c4b640d980262522068c01308690036329800c819b28f409b86d68197090c6b340c9802609e2063cb7f1f1d0316328810a801f21a4354862b001e23ac94e85c9086502f6391803b244e3f1c134822081730a446d98d3f1b2d02ce3908429110502be19384e2815b1adc9bb40ab97464bf2001caf300062c2a00dc5bf1489000e83d80ab00260c5ca0b80030bda194c00d86c5148a41fa055c393161e194c83d8317125a17b4913907f09220d845e28ae2814f035c24b40a586720372050c0130871024608c8647024a17e417c4015a6ca19f454e80151bad014e029855d07a1020e1eb860509350126009889e8073020c05280390bda179c2f780458f9a0c647e386fe807300e4053804500922e2c5b587170122015c69b8d0308520282024c039014e011404880ab1a6e3c6402440ab9a6e0f9c2148039014e011402b8eb300320c145c79114807300e4041cd3700930f9c7594039803234dc0538049008a024402b842900723384048851500ae2fec05485090106201439b8f3f2235020e054850909a620044058f4310761f144c683a101061b344cb403995022b542698038814f011469b857b07ce489c6108653113610bc6eb8eb2809301146768d37249e029402481ef26ca3aca022c045008f02440238445247609a448c82e5211e457c1228519051208a2024c0470af61c8c3cf4045812221a469b80a501ba2464134804901b237ec02280ad0af61a4a024c04905de0b9430180a5005202447a980dd1a6e21a405387230bfa37343958fc705d609140bc83e10a963fe490840a7814a09a406e80a719c2024402b8eb3015633fa053c571014b0f9c69b40499a6e0f9c69b8091088a10a402282690092090c48c8f5301ba029c0ef8869015a1c8c2fe843f0ae63734625869319aa250c5988faf097212fc75980571aba02944b140ad8122015c7598cff058a02ae5fd802d0149029e1f48d36814b029438e870f1605020e4ca8c0f01063002052c501100a202c79f87c5014901ee4b2807a814b06ec062809d15662a943888aa281432dac4bb886f16f5020e054911480f7259c80d896c80d314944cf405f80f6423a026d0ed0391010e04690dc808300b40478fa68073253c3cd8a8101523d0a01bc01304ed00ae2f6817c8047185c4084013805601340118037066203340648013242606940958491085612fc18b80a0802700ac0268091004605cc0098267019a032401b803901d2010421983d50721010602680cd005602440118173019200e41e6841f081100e6009803700460cc4015804d012205cc13380cd019200e42158491227a363c211823a80731024219805f009a008c33b8037005602440b98317019a165402183cf02ea147401c402380be01340098267019a032401b80a706320a043298041085612340cc80690cf6008c5e780a508ae02ac2048f61010502ae026805f008212340528457002600dc05383190ca60334064828104ce008c5e780690cf61bac772802b0122225c0cc84d30a021ffc3eb842b24220fb402181af01563442052c05f002600dc05383190ca60334064828104ce008c5e7804d00d219ec3758ee50056024444b80410332134c28087ff1f5210ac34d88c51b6e07b40cb86910106484402181af014a02ae48d82bf2035020e658891b08bd008e03486eb009a01042158013006e029c18c82670056008c46294871b6e0d640cb869109d232c2011c04d00be0104246845700d219ec3758013014e00dc0cc80c90106090c0118dbe8107004c0348f2f00be013433d86ef00820f741f28037014e0c643299373019a032414082670a82091414a875f0abd01a6026804100be0f942158013006e029c18c8653019a032414082670056024434786f113f2327c3fc94552702173c37f834b0489010602f8013006e029c18c80cd01920a04133806900820ef472986ff015a0d3423c4041802600dc0538041081210cc02f83190ca603340648281009a099c01584f105ba2b044fc4069806e029c02084090866017c18c8653009a1bbc34291fb02161242020c037014e10cc18c805f009a033406480cb083a020c342804100d23b82041c433083e017c01b80a70632194c02680cd0192020c05540ad809a00dc0538319019a0324055cebd0349029e02f804d0056029c342867307ca02ac34a8ec71b1a3702053c04d0026099c01580911d8e370425f8b110772029c2158bfd02c6162c2dc85a51a66342a053cdc1097e0286015809102063bf41b882fd0c0d017e015803701220ce43e68dc1097e18dc80c8efd09c60dc496f404d8122040c0538317009a1844015802d06e2017c93a80a0814f0134308801304ce00ac01b809102063acc3e68ee5005a028480d8273064a06ba050c02d13762c0c2d281b700d73e5c4c5404d8026099c01b80a1014e02bc19c83311f22194c03580ad032e04ac17f83550166091402685190f0102b606680c9062a02e498586750d6101ae05980cd0192004c13380af0d5e00dca3a80cb014e2e841f580a11c6a0ce430d802b01220914056827100d502b633a87f32439013601b80af0662029c05680cd0196013435f8ba1069d02e60098267019a032401b81a5062a270c12292670a420e3a059c0370192008c05040af806e029c75980ad862e1a4c3e640a7815a024400980a70b0a197c06580370142)) (q (ReplayFast.packedGroup 6 0xf2c0fe4007806200ec7b182692456022c7518dc11cb217bc8bf84a300fa076c0c980070022100428881e9054a3ae46c48e7f250a3ac2018c057016e00ec7b1922b04d217b401885ef20be0f9c1f080390066015c02f80ad18e2458c29f804722be02a405c80ca808f011c47b8f7a81532a0409d872d01523232056c039120213c44c7405f8072017c48081f306d9017e01c803300ae31c48b1853f015a1aac541805f017209f40c588f707f6008205cc4bf135a2a0409d872d19720302056c0391cb900c682f83e7007200c452a403b80764afc7ab853d0752022c00485890aa60564230403b886603fc04585891a1202b401d80b91a2600f4076810f255646740d58312821f110c6e08129052103b607f808b0b1217bc01e917f019f34ec9b286ff1bad02e62f78134815b002c00b89ef03cd00f605681ef01721c8c01e822b01da022c067858917ea043c875837e81db417c1f385ed123e1a4a067c22b017200f401d808b0b12047c07680090022464406740ed845600f405c803b0116162408f826f0a6602b468b822301da079c1548511080210a481540ed807a02e4115803b0116162408f8723015a088c00380350d861d240bc80ec823f154c7ab853d001206ba05cc0ad007a047c11185ed0172417c1f38d7a817307bc11580b9011e05d208fc0ad007a088c11581ef03ca3f7c0878f4f0116144401d80090a66100468b8429282d00f605681ef015a08ac2a180d3007a07947a7851100121004214841d0842345c0018bf5033503fe44d80ef8a22317c20040ed8456047c05c40ad81de03b47b1842904563f3490b86b7275e46642f785ed068601f407f8169015a19944db833101a60fbc19f905f065208f46b940ad86720cdc056811e82d319dc24b40ef9ec610a482f822b062e0d0c04540ed9ec608ac7e692170d6e03b4214905f062e04f401d40ed805a3d8c2148f7f1ec610a482f91990bda3252075c0f124ea036a074cdab0e0e07f204fc17517f602a45aa83db01862e5404f809d220e2e643db89e081cf03b407590b50f6e03bc00980e6817f2d9c0748b6b013e3f5c05f8b710e2a004c5b7414b814e10cc6c6813c81f3129403e40d781924ab401b40b79e2234e2022c2af1a7900c6007869280031c2c32081a3000205a4a2987ed0ba6199a00dcc69265a1b943354013801e004c00d84031186028200dc01301a6006c837937b001e206c71e8b4102961e4c38f8901065e0f742658031008a33b4476825719e9011612281ef10c100c60698037027e0322009c01b001e2d0414e8b23062e206c36c84bf0d5a4dc438f8331002610a40598e4f075a007e63188dd1dde0b2c6ef891b02de05c43a78035288e09a405b4013801e006c5a0829d1646206c9458331062e1b6425f80c9006e007c018817f01a2004c6fb825d01f20eb2018c00f006e006c5a0829d1646206c94583310d4e0f740b5401f801e22a200dc00f01ae22a2007c187001e18b4018801f0141003e312862b03aa0114866800f01661022007c031008a4334316801b008a1c7c36b81a90c4a18ac0ea82f7034e2e84007822e8353189431581d50b1e069c34182f70c5a00c400f808b253a1aac33780451a1a3a4c00dc01b131d069e937818784aa01163158625008a07540c3803682271c64046802e808b18b4367871f0226163c33280451d65010e0d68042832f077c9bd406d8b9a01b20c9c6fd0405033e39180ce82bf065c064415d94c2062a0a9c317118904f621487e4819b39dc17a40018e16000203ec5ef041d01c610090f0807f389c78693231dd100be7c4818521cd007e00f84f10cde1a0c1f28441027a16f4068401f8cf61a0c1ee83e5005e007c01f863b02be11aa01fc62502d60c6401f401f805e01bc337867b0d0612340388625003e00dc21481d5110612ec686401f9bca06340a9801f140a1324281871d100a41fc83d80c31e7e0af40ae81a70ff501c6037863b248e064c23580711b9d00be037867b0d060f9c1ee83e5091a0f5c32f85130a7e18ac01780cd0326375403e842d090213042298def035237cc2a381c68327054c00f8a0509922294402907f20f63cfc15e87fb0262064a066c3e707ba0f94246865f019a007c502907f0bc228f2066c07d039203346ea41c98456084466484c11bde34646f9948d1b79041697e880310861e9438a83230232497c08283a722ad071e71190bf0cb501fe25191e92462148423b92b900fe1d547ac41a99bca06a470882bd1c3106a616382c11d4d032e9f481a8805f073c01740138026032a053c013014d01ee009807a838b004c13f4061802601820c0c01303010706009834481af004c06b41bf90d20b420d7c86908e506ae43484ae8187004c06141a990d214da094c0130251057e009815e834321a46fd419f802634020cdc0130e0106664348854832f004c604418d8026145205bc013016d062e4348cce823f004c08f4183802630420bec01312c505de009882482eb004c67f416b90d21c220b1c8691eb90566434840482af21a44ef41538026251a0a7c8690c7d052e43488ea829321a4471413d90d2237a09dc013129d04de43488b2825b004c4bf41238026261a010c8690041042e009895e8203004c4b040f18026259a077c01312f503b6009897681d7004c4a540e9802625ca073c01312f10386009897c81b7) (ReplayFast.packedGroup 6 0x138a039c0bb00b2016c45388ab03760c5c38c92fb22ae200c3ff880b01fa03dc42187d7000a034c19784e3112615942b18073011302ec0448af9114e22ac579873507321dd420d880915ea0efc70f40738dca1b9c2d98f4d028a184c0399014811f016402d88a7115606ec18b8337159e197c1c6809f017605ec03987350efe207c0488c7f011e31a2048c38d00b2016c7d48719027206ec04a85b9011620c412980910b1a14bc0e14095811e025204fc05900b61c6409c81bb00e2030c04c87350efe207c0478e63012b177429792050a8a15b2047c6e50b6a074a045c1472435020e09f803680fb095c12c833724a228a203ac4e104120012027c131005d012e193888e80773dbc39c913c800b2afc0258a85158a001455c807d0f9a49d2002c04f157201f403a8ac5002600ec070812324ea406c1b08005025900ee03a8a9f00fa2b140298ab9037a141c40587c510d63fec0278013156e001618b8bdd04220c6437586f7048a00140668b231e7a055c4d2853d0075013e0278a1c80fb134c5624075848e00da027c04f1592004c55c8ac50362014c26b850710161f1442f8aca80af158c2da9242809f2b1455c90e30cbe1f32026c08d0495012e02985a9005a2b14080903510021f540478410808f452492f86a10a923d12019c01306710046008905e803b084401b4011803a00448e58f10803b004400e83e70066472c0c091630a7e493c1218037005201343de815d0a69007648f8011803e0f9c019801d0302493c0088c93009900460198c5f07ce007492782430022077c0c085710332058c2c8804c8023171c62f924f008e00cc00e8011048641d4289804b053e238440d84b7009d012e2708abe80230074121804707ce469430480330096493c62f82250021012e02b80b7234a24cc1048ffd13c5011e73b803307ce493c2e3927f1ef6034c0ef88f7008e012c30f857080cf08ac00f40038006035a032c00302e5017e00181c080a7000c081405180060c22026c003033d012e00189ec808f000c0af404180063b6a01fc003096900f6001819c8077000c2be403980061c9201bc003006d007e00180c8802f000c050401580060342008c13706190026001940e800f28ac93a8a22800b11ac026801328a9000e001800701a60012003c011000e46c400483dd24de2d2c2f683330ba238a40ca8a36800b000c0028338802300140088385000500462f685e3000e000c8d8926f045600241eb8b4b06662f5c18b85d104de03ac123808f0ef207bc12b88528013001c8d88497000b002400283d700061a0c32f926f002217b468e80070666174471485d50ade20843bb8eef03b1004600380030812002433b807d0bce1c8c0028b1918c6004c069848d114600442148683062e0cc4326801f14d100462568b9c800b00440018317000e004c5eb8f7f01d63bf402e80048023001c82f8b4a800b27143dc81c48007001c76380070022005c0458561000610a42f7800511ba198c2718e670526194c1348dd71aba2b4c020817c800b001c20480112362000c1ee808b0852005432f8493109a001432e80f916ad005600b800307ae174400a856f10421ddc0038409002246c4271800f0bce17bc3378b190072106463140398456422c7148fb318c62eb46aa4017800e005a001c0070006005e2f683328007001c2048011011600542b091b10866012c00183d9146e025484388dd018a043200ac011000e2d2a008d05f07ce00268d880078bda001c004842920be170401e808b002217bc00a8ba10106005c13480390fbe03a42788fa30026123a01cc0070852170482f80111742052c09e920b09223ce41e9848a802f313464a8ba10756022c2e8826f068619f41239461054a163403a820d108a1e0c993882328d62d6492291911906002c39481351e7a372a00ac0070bde10a4001800920be022c01e80150f22370413480e8802b001c214803a802310740034009801217b4003842920be10745d08016801300240088269000e170432580c7002a098c0084017800e0c5c214834e802b001c2f6841d0852417c00a83310fbe000a00ac3310012004c00385c10e46363437f4009800e10a419b800309c60c5c2148015001241ec0e24015862e00b4004818d01d641ec05589ba80131cbc06d40079ec6001c1228009002300f46b240098012004401e85ed0072286402b80bf01ce030479f87c110be005400b4011802200f40038f631b82011c1228e128023001c7b18245007a4d9421980070bda022c1eb8011054a197c05e8053007e011e01e8007011616243918f6322fe0914067403f8baa00b401f403b800640aa018c02d01d6060c0468232802f1a5c6e04011807a001c7b1824500cd00261428007800e034c689801704d200c4200800900223312018c5190a2214a200bc00701a6014400b800908021acc9cd833906621c8c1f986c90b2a26da00bc00701a600c40288f63193a407c0f48d1d0a1e144428984010022005c915884106720cc4150865f0e460bc432989b7062a0f4448d8f3d0a3a34f476a849b02c23902018c0ef03e9001e00383ff18be00ec00382691d5e022a003cf63007600c404584170bda48ac2c48269008e001c02f8065086602a40ba8069011a027c23f80b28153004c2788e5d131d01960458ba107d602f4a0b405f80ca0fac219404783fe))) (q (q (ReplayFast.packedGroup 6 0x483f89c48043135c07d802e801f0d847fd400d871206ec3878617267e135483d907f00d651043ff86610d7a174c092400b837606dc06c400980023574051890b1931000e00784bf01e6000400484e90006002c0068d5c8017003c18b80f3001612fc00484f102e2484c01b8149034a0424274801f026e084c12280871f6639dc0ef807f07f612a4307851f1e450026009801902ea01a45fd81130011003e00780170042014c25f80f3006e0004075927505662c4c6ed8f69007e0efc7d1402180a612fc00984e9000600040c68a0d1dfa00843d7400f897e002c079800f065e000493a803e801f002c16980d3003e020c438400d86ae3a3464c400b804a002c00f8037067219dc01380650662000418b800d01e6091409f825b0422064418a81150055002e01b800d004e03cc000800f0c6e19bc33d891b237200cc00580e301be04840a980288067007c00080f3048a04fc12d821108f20c3c34d8029a0f600fa007c005001a003c00f802700020f940798541048a04fc10a821118fa2ebc08a802b064a15ac014402b80a641ec1d989c4805302040004027803e00cc06e806e801f01bc82f800d000a00d4007802700563b9c36c82df131d009e007800d003e0014013803d006e3ca42ec9266804f417c0078035001a001477c892d004d003e82f800d000a00a43828497001e00042e18b0f125a0dcc7514035a0be003400f8005006a091401c80290e0a170a01ccee7007a00ac00e82cc806b12fc006801f006a184424b800f161e24b401b8001048a08441568ae2806b007c01a80dd125a059c75d4035806a003400f8245014e00e43aa8259006d00e617f8ad0806b029c01a849102562b4201ac00d003e09143aa8259000a417c0228f8f00c1009e36c832d07562c3a006c037006a044406f801f0486033473b806f21923ecc0e8800501e6054c000818d20f6009c1c2833100262c6c006836704ba0e6c76987bf0f422b5c167402781ba0d9c10e402587ba005a011c3d7002d00861b084de8037006c24b884d062e006c880905f1629006e0118001015e0014010810900ce4d94747884d00360c5c0128f3922aa00dc013813f061a244c0724027a2aa3ecc07240258046000405780050042019c9b2884d00360c5c02480370212041c0588755024e04dc1098245010e39dc0ef851f10663ee2011c001015e001400d84928043019c9b28001015e00140bc84bf109a00dc31e817500322fec7fd84e30f6e3de200dc31700ce00649b2884d1eee006c01c8023004200ea011c84d062e476c033808326c9008673b81df02f200942e2801480373ddc14591db1ede442c14183c5027e39dc0ee829702f2008403c8bd280032bf4016801b1606009c57d808f1376008c02980f1206a200c3f5865f15ee185c000809708ce2be4567843b0075009e581805301e240d4402882f0376007c04785a50e1a2a949568ae10d3a29ec4c540239376023c00d8b03002a014c0789035100a20bc40087d510061fc400b80270b4a1c348348aa515f202d42e683bf00ee109a00dc08f0046288c02980f1206a1ffc3eb81bb0032017400d402787620054209808f01e6008c511805301e240d4402882f002e0f5c58185a50e1a2a942d086db0f462b3c0bc84e902f2023c32f84a3227a124c784402380a603c481a88051e7e008c0218af48047015c570814100a603c481a88010ec205940798873154a056c0138afb0046055472e88030fe2023c02683f500be2b3c08289ba80bf017c05a801f011e197c20e8063092a442c01482091ad22bda031c1971e4607e4514405f8c521432026c01f002e086c36d806d07620efc1e08197069206fc2868f22804f229c029801707ae03c44558873154a015c57090350ffe1fd489083ed26c205044028f3f10021d8440187f1011e1c4c0218c5d009a05941f88af5004e026c06a86db0dd20ec41df8d7880af014c0789035100a20bc79f88010ec2200c3f8801f0456005c1eb808f0e26229c455808b023a48ac5528afb00ae050c0218c5d009a059457a80270136026402f8063094209241f6843b01aa376c36d86e9121e0ec46bc4063804e1a7c35181e10aca203c3b487410e6a03d4031402380a603c40388ae100062bec039903510021d840118a2302864562011c05301e201cc81a88011076007c0388ae100062bec01b808f21aa2c0c0118af680e7007c0388ae100062bec01b84c7098a288c86a8b0280e3014c047871301e201c451181411f4901c600f80f10376014c01685070ffe1f5c400883b19562c0c02a8ed500bb014c07881bb003e005c1eb808f0cbe26ec00c80dd01560e1419c805d00b601641528189022e046c0388af9011216dc039408b840e007c07880530422022c552408f802e03c44dd81b300a600b457e808f160616945ed806b0a6223f42da85b3114e22ac1eb90fd0c2a2bda047c01309c501ce57a83bf005a26ec08c812f25fa2b3c401913d0fd62bdc21d846480bb2bdc02e83170e324bec8ab880301fa03dc421800501a601cc4498af901e2071402c805b114e22ac0db871900e20f6c00d809915ea0e6439a83bf0eea202470f4073862e1c64078915701fa001497d8805105e200c3d280f70ffe138c197808e80bb03c402e81b7062e1c6457b92fb22ae200c3ff880501fa03dc3d2882f000a023c039832f0036) (ReplayFast.packedGroup 4 0xa343298733048a099400881df03ba1ac40fc8b63175a0fe4791401b805a014c47c814d0c7a08445ee8add15be054434c86eb0b4a097c4c585610c22021200cc00b0002001c0da8013002e00b4006800500ce01ec085817d0c7a00da00bc053005a141c40587c510fa0002009c00d000a002c00081b500ce001c0298041166e036c54b802d213200dc2728a2b1d0e053431e821106a2357456c827b106a21ac08c86e522b500360058001036a001c02982a5005a00340208b3709a21392006c5870001001e0058013000a0034000832500a61c6c016800702da024c04680da8027005c00080670016014c00984e31c260cac0168019016e006c06d88bf14564eac02c805b011a06e469287bf0f86061404e80990cae1e943b18165008e2b6200dc7b700010066009800b00ce384c00b8337005a000400984e3065600dc3db80311a4a1ab4144884e802f000400580530032004c00f8023006e138c02a80dd069e1edc0cb80d32072036c6798d2b164a2c4c1df807d0489003600980a5003d002e00b800d004a000400982731aaa271402989cb216a267c47c80671362053487c814f0016014401687b900d60c5c01b861116462f72006c02509c6019c4d88001138a036402989c10096223c0068005062e006c42689cb133e195c1af89b8804b)) (q (ReplayFast.packedGroup 3 0x233c46580150b9a00447bb8311001e2cac79e86e50c8a19240798e63026643f2008c6530e662fb42e680108007002c00081b5002600b40038017065600340298019006e001418b831f09c6006c00486530e662fb42838805105e220442486e50b62000c58b800f0023004412b8213087e068479e400f801600040da8013000e005c195800d00a6006401b8005062e0c7c271801b0012194c3998bed23763ddc188851f01062cac08a818f1e7207742388623076213ca001c02d00a62f6c2b088810b6206d42838805105e21243298bed001e01ac57286110d26008c00880750622000c79c402384ae0bec001820a8023) (q (ReplayFast.packedGroup 2 0x1c6c0338007005a005c18f901b003e000c72e8177003a48ac01b84ef048e00240078a31143e169447e806b051216cc7c18e9e801f02340278c5c801300b40298e790b4a28c4590808d0041000e0068005000e002c00081b50026005c1958317063e138c00c8053006e006c00486530e36000c2d285a30b3a) (ReplayFast.packedGroup 0 0x9800d000a002c00081b500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30240 : (runProg 6 (evenMask 217) (s30240,get4 s30240 0) p30240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h34 h38 h44 h70 h76 h84 h88 h94 h96 h98 h102 h104 h106 h112 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30240 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5001 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5730 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),Z7215,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4104 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1256,Z5192,Z1256,Z1256⟩,⟨Z2235,(R (R Z6131 u34 34) u98 98),Z2235,Z2235⟩,⟨Z3112,(R Z7573 u44 44),Z3112,Z3112⟩⟩,⟨⟨Z480,Z4452,Z480,Z480⟩,⟨Z1371,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6622 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),(R (R (R Z7757 u34 34) u98 98) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4815 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1520,(R (R Z5399 u106 106) u112 112),Z1520,Z1520⟩,⟨(R Z2696 u84 84),(R (R (R Z6961 u34 34) u70 70) u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z5061 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u104 Z2007 104),Z5774,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2987,(R (R Z7249 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4204 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1286,(R (R Z5209 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2319,(R (R Z6311 u34 34) u98 98),Z2319,Z2319⟩,⟨(R u63 Z3137 63),(R Z7632 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4633 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2534 113),Z6755,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R (R Z7846 u44 44) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4906 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),Z5519,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u38 Z2763 38),(R (R (R (R Z6996 u34 34) u44 44) u70 70) u98 98),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1100 u24 24),Z5103,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2089,(R Z5865 u112 112),Z2089,Z2089⟩,⟨(R u63 Z3024 63),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4240 u20 20) u84 84) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1302,(R (R Z5229 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2349,(R Z6474 u44 44),Z2349,Z2349⟩,⟨Z3195,(R (R Z7680 u44 44) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R Z4716 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1455,Z5314,Z1455,Z1455⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6837 u94 94) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1797,(R Z5562 u112 112),Z1797,Z1797⟩,⟨(R u127 Z2840 127),(R Z7071 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3617⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1165 88),(R (R Z5144 u96 96) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,(R Z6054 u70 70),Z2146,Z2146⟩,⟨Z3080,(R (R Z7439 u44 44) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z437 65),(R Z4300 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1330,Z1330⟩,⟨(R u38 Z2366 38),(R (R Z6546 u34 34) u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3237 63),(R (R Z7732 u94 94) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R (R Z4770 u20 20) u84 84),Z690,Z690⟩,⟨Z1504,(R Z5359 u112 112),Z1504,Z1504⟩,⟨Z2647,(R (R Z6906 u70 70) u94 94),Z2647,Z2647⟩,Z3452⟩,⟨⟨Z909,(R Z4958 u76 76),Z909,Z909⟩,⟨(R u104 Z1851 104),(R Z5655 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7131 u34 34) u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5009 u76 76) u96 96),Z1038,Z1038⟩,⟨(R u38 Z1933 38),(R (R Z5737 u96 96) u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2955 113),Z7226,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4140,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1262,(R (R Z5196 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2240,Z6184,Z2240,Z2240⟩,⟨Z3116,(R Z7587 u94 94),Z3116,Z3116⟩⟩,⟨⟨Z502,(R Z4470 u96 96),Z502,Z502⟩,⟨Z1382,(R (R Z5271 u20 20) u84 84),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6714 u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3264,(R (R (R (R Z7761 u34 34) u44 44) u98 98) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R Z4827 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5412 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2700,Z2700⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R (R Z5067 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 Z2062 104),(R Z5785 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2998,(R (R Z7254 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4210 u20 20) u84 84) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z5214 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2329,(R (R Z6409 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4656 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R (R Z5301 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u113 Z2539 113),(R (R Z6769 u34 34) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3318⟩,⟨⟨Z758,(R Z4913 u76 76),Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5528 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2769 38),(R (R (R Z7000 u34 34) u70 70) u98 98),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R Z5111 u112 112),Z1141,Z1141⟩,⟨Z2104,(R Z5871 u112 112),Z2104,Z2104⟩,⟨(R u63 Z3035 63),(R (R (R Z7360 u34 34) u98 98) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4248 u20 20) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1306,(R (R Z5233 u20 20) u84 84),Z1306,Z1306⟩,⟨(R u38 Z2353 38),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3200,(R Z7687 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z5329 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R (R Z6844 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,(R Z5581 u112 112),Z1809,Z1809⟩,⟨(R u127 Z2849 127),(R (R Z7097 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3642⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4000,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1212 88),Z5156,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R (R Z6062 u34 34) u70 70) u98 98),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z3094 u44 44),(R (R Z7447 u34 34) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1337 u94 94),(R (R Z5252 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z6552 u34 34) u44 44) u98 98),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z7737 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,(R (R (R Z4777 u20 20) u84 84) u106 106),Z695,Z695⟩,⟨Z1508,(R (R Z5366 u96 96) u106 106),Z1508,Z1508⟩,⟨(R Z2669 u20 20),(R (R Z6915 u70 70) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3465⟩,⟨⟨(R Z914 u84 84),(R (R Z4972 u76 76) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1863 104),(R Z5661 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 Z2902 104),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1051,Z1051⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R Z5749 u96 96) u112 112),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨Z2965,Z7234,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z266 38),Z4188,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1268,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1268,Z1268⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6195 u34 34) u98 98),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3120,(R (R (R Z7592 u34 34) u44 44) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4500 u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1390,(R (R Z5286 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z6727 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R Z7765 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4852 u96 96) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5420 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,(R (R Z5072 u20 20) u84 84),Z1083,Z1083⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5828 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3009,(R Z7263 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4224 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R (R Z5220 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2340,(R Z6432 u44 44),Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5305 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2543 49),Z6784,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3323⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R (R Z5535 u96 96) u106 106),Z1765,Z1765⟩,⟨Z2806,(R (R (R Z7029 u44 44) u70 70) u118 118),Z2806,Z2806⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5125,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,(R (R Z5991 u34 34) u98 98),Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R Z7395 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4252 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1316,(R (R Z5237 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u38 Z2357 38),(R Z6519 u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,(R (R (R (R Z7692 u34 34) u44 44) u94 94) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4740 u76 76) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1494 u94 94),(R Z5336 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2623 113),(R (R Z6876 u44 44) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3395⟩,⟨⟨Z864,(R Z4940 u76 76),Z864,Z864⟩,⟨Z1814,(R (R Z5601 u96 96) u106 106),Z1814,Z1814⟩,⟨Z2859,(R Z7113 u44 44),Z2859,Z2859⟩,Z3651⟩⟩,⟨⟨⟨Z194,(R Z4036 u112 112),Z194,Z194⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5174 u106 106) u112 112),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R Z2214 u44 44),(R Z6088 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,(R (R (R Z7451 u34 34) u98 98) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z455,(R Z4356 u112 112),Z455,Z455⟩,⟨Z1341,(R (R Z5257 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6559 u34 34) u98 98),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R (R (R Z7743 u34 34) u44 44) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z710,(R (R Z4783 u20 20) u84 84),Z710,Z710⟩,⟨Z1512,(R Z5372 u96 96),Z1512,Z1512⟩,⟨(R Z2673 u20 20),(R (R Z6930 u70 70) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3491⟩,⟨⟨Z935,(R Z4976 u76 76),Z935,Z935⟩,⟨(R u38 Z1880 38),(R Z5692 u106 106),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2912,(R (R Z7165 u44 44) u118 118),Z2912,Z2912⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1058,(R (R Z5057 u20 20) u84 84),Z1058,Z1058⟩,⟨(R Z2001 u40 40),Z5762,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,(R Z7244 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4194 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,(R (R Z5205 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2295,(R (R Z6254 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3124,(R (R Z7596 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4550 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1395,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2530 113),Z6744,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R (R Z7789 u44 44) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4879 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1619,(R Z5484 u112 112),Z1619,Z1619⟩,⟨(R u113 Z2745 113),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z3845,Z88,Z88⟩,⟨Z1093,Z5078,Z1093,Z1093⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5851 u106 106),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R Z3015 u106 106),(R Z7290 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z353,(R (R Z4232 u20 20) u84 84),Z353,Z353⟩,⟨Z1298,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1298,Z1298⟩,⟨Z2344,(R (R Z6454 u34 34) u98 98),Z2344,Z2344⟩,⟨Z3175,(R (R (R Z7650 u34 34) u98 98) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),(R Z4696 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5310 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2550 49),(R (R Z6819 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3328⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1788,(R Z5540 u96 96),Z1788,Z1788⟩,⟨(R u63 Z2815 63),(R Z7042 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨(R u88 Z1158 88),Z5136,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R Z6032 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z7424 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4270 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1323,(R (R (R Z5243 u20 20) u84 84) u112 112),Z1323,Z1323⟩,⟨(R u38 Z2362 38),(R (R Z6536 u34 34) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7696 u34 34) u94 94) u98 98),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4751 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,Z5350,Z1499,Z1499⟩,⟨(R u113 Z2634 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3417⟩,⟨⟨(R Z888 u20 20),(R (R Z4948 u76 76) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1828,(R Z5613 u112 112),Z1828,Z1828⟩,⟨(R Z2881 u24 24),(R (R Z7126 u94 94) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4072 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5183 u112 112),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2223,Z6120,Z2223,Z2223⟩,⟨Z3108,(R Z7484 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z471,(R Z4428 u96 96),Z471,Z471⟩,⟨Z1364,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7747 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4797,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1516,(R Z5378 u112 112),Z1516,Z1516⟩,⟨Z2687,(R Z6937 u70 70),Z2687,Z2687⟩,Z3498⟩,⟨⟨Z961,(R (R Z4987 u76 76) u112 112),Z961,Z961⟩,⟨Z1913,Z5707,Z1913,Z1913⟩,⟨(R u49 Z2930 49),(R Z7191 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z5004 u76 76) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1922 u102 102),(R Z5731 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7216 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4108 u76 76) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1257,(R (R Z5193 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2236,(R (R Z6132 u34 34) u98 98),Z2236,Z2236⟩,⟨Z3113,Z7577,Z3113,Z3113⟩⟩,⟨⟨Z483,(R Z4456 u112 112),Z483,Z483⟩,⟨Z1375,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1375,Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6656 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7758 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4819 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1525,(R Z5400 u106 106),Z1525,Z1525⟩,⟨(R Z2697 u84 84),(R (R Z6969 u70 70) u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z1071,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1071,Z1071⟩,⟨(R u104 Z2009 104),(R Z5775 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2990,(R (R Z7251 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4206 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5210 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2326,(R (R Z6312 u34 34) u98 98),Z2326,Z2326⟩,⟨(R u63 Z3138 63),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4635 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5298 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u113 Z2535 113),(R Z6759 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z754 79),(R Z4907 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),(R Z5521 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u38 Z2765 38),(R (R (R Z6997 u34 34) u70 70) u98 98),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1103 88),(R Z5104 u96 96),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2096,Z5868,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R (R Z7351 u94 94) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4242 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1303,(R (R Z5230 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u38 Z2350 38),(R Z6476 u44 44),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3196,(R Z7681 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z4720 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1456,(R Z5316 u96 96),Z1456,Z1456⟩,⟨Z2594,(R (R Z6840 u34 34) u98 98),Z2594,Z2594⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1799,(R (R Z5568 u106 106) u112 112),Z1799,Z1799⟩,⟨(R u127 Z2841 127),(R (R Z7072 u34 34) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3618⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3982 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1168,(R Z5146 u96 96),Z1168,Z1168⟩,⟨Z2155,(R Z6056 u70 70),Z2155,Z2155⟩,⟨Z3086,(R (R Z7442 u94 94) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4304,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1334,(R (R Z5248 u20 20) u84 84),Z1334,Z1334⟩,⟨Z2367,(R (R Z6547 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R Z7733 u34 34) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R (R Z4771 u20 20) u84 84),Z691,Z691⟩,⟨Z1505,Z5362,Z1505,Z1505⟩,⟨Z2652,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2652,Z2652⟩,Z3456⟩,⟨⟨(R Z911 u84 84),(R Z4966 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1852,(R (R Z5656 u96 96) u106 106),Z1852,Z1852⟩,⟨(R u104 Z2891 104),(R (R (R Z7132 u34 34) u44 44) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1045,(R (R Z5010 u76 76) u96 96),Z1045,Z1045⟩,⟨(R u38 Z1934 38),(R Z5744 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2956 113),(R Z7227 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,Z4144,Z261,Z261⟩,⟨Z1264,(R (R (R Z5197 u20 20) u84 84) u96 96),Z1264,Z1264⟩,⟨Z2241,Z6188,Z2241,Z2241⟩,⟨Z3117,(R (R Z7588 u34 34) u98 98),Z3117,Z3117⟩⟩,⟨⟨(R Z506 u76 76),Z4484,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1387,(R (R (R Z5273 u20 20) u84 84) u112 112),Z1387,Z1387⟩,⟨(R u49 Z2509 49),(R Z6716 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7762 u34 34) u44 44) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4836,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5413 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6974 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R (R Z5069 u20 20) u84 84) u112 112),Z1076,Z1076⟩,⟨(R u104 Z2063 104),Z5788,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3002,(R (R (R Z7255 u34 34) u98 98) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4211 u20 20) u84 84) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1291,Z1291⟩,⟨Z2330,(R (R Z6410 u34 34) u98 98),Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z7642 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4660 u106 106) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z5302 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u113 Z2540 113),(R Z6777 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3319⟩,⟨⟨(R u15 Z759 15),(R (R Z4914 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5531,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2772 38),(R (R Z7007 u70 70) u118 118),(R u38 Z2772 38),(R u38 Z2772 38)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,Z5112,Z1142,Z1142⟩,⟨Z2107,(R (R Z5915 u34 34) u98 98),Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z7365 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4249 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1307,(R (R Z5234 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2354,(R (R (R Z6495 u34 34) u94 94) u98 98),Z2354,Z2354⟩,⟨Z3201,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4735 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,Z5332,Z1491,Z1491⟩,⟨(R u49 Z2610 49),(R (R (R Z6846 u34 34) u98 98) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1811,(R Z5583 u112 112),Z1811,Z1811⟩,⟨(R u127 Z2850 127),Z7106,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4004,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),(R Z5168 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2189,Z2189⟩,⟨(R Z3096 u44 44),(R (R (R Z7448 u34 34) u44 44) u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4344 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1338,(R (R (R Z5254 u20 20) u84 84) u112 112),Z1338,Z1338⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6555 u34 34) u98 98),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,(R (R Z4778 u20 20) u84 84),Z696,Z696⟩,⟨Z1509,(R (R Z5369 u96 96) u112 112),Z1509,Z1509⟩,⟨(R Z2670 u20 20),(R (R Z6921 u70 70) u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3467⟩,⟨⟨Z915,(R Z4973 u76 76),Z915,Z915⟩,⟨(R Z1868 u98 98),(R Z5662 u96 96),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u88 Z2903 88),(R (R Z7136 u34 34) u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1052,(R (R Z5051 u76 76) u112 112),Z1052,Z1052⟩,⟨Z1977,(R Z5750 u96 96),Z1977,Z1977⟩,⟨Z2968,(R Z7236 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4190 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1273,(R (R Z5202 u20 20) u84 84),Z1273,Z1273⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6196 u34 34) u98 98),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3121,(R (R Z7593 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4504,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1392,(R (R (R Z5288 u20 20) u84 84) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7766 u34 34) u98 98) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4855 u96 96) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5454 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1084,Z5074,Z1084,Z1084⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R Z5839 u106 106) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R Z3012 u106 106),(R Z7284 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,(R (R Z5221 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2341,(R Z6444 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R (R (R Z7647 u34 34) u44 44) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4680 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5307 u20 20) u84 84) u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2545 49),(R Z6791 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3324⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,(R Z5537 u96 96),Z1770,Z1770⟩,⟨(R u63 Z2808 63),(R (R Z7034 u70 70) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R Z5127 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5992 u34 34) u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z7413 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4256,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,(R (R Z5239 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u38 Z2359 38),(R Z6532 u94 94),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3224 u118 118),(R (R (R Z7693 u34 34) u94 94) u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4744 u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1495 u94 94),Z5337,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2624 113),(R Z6888 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3397⟩,⟨⟨(R Z885 u20 20),(R (R Z4941 u76 76) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1815,(R (R Z5604 u96 96) u112 112),Z1815,Z1815⟩,⟨Z2860,Z7117,Z2860,Z2860⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4040,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5175 u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2217,(R (R Z6096 u70 70) u118 118),Z2217,Z2217⟩,⟨Z3105,(R (R Z7452 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z459,Z4360,Z459,Z459⟩,⟨Z1343,(R (R (R Z5258 u20 20) u84 84) u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6560 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7744 u34 34) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4788 u96 96),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1513,(R Z5375 u106 106),Z1513,Z1513⟩,⟨Z2678,(R Z6934 u70 70),Z2678,Z2678⟩,Z3493⟩,⟨⟨(R Z940 u20 20),(R Z4977 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1887,(R Z5698 u112 112),Z1887,Z1887⟩,⟨(R u49 Z2920 49),Z7167,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1059,(R (R Z5058 u20 20) u84 84),Z1059,Z1059⟩,⟨(R Z2002 u40 40),(R (R Z5770 u106 106) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2981,(R (R Z7246 u94 94) u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4196 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,(R (R Z5206 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2312,(R (R Z6255 u34 34) u98 98),Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z7624 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4624 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),Z1397,Z1397⟩,⟨(R u113 Z2531 113),Z6749,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R Z7809 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4887 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5486,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2750 u118 118),(R (R (R Z6992 u34 34) u70 70) u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1094,(R Z5084 u112 112),Z1094,Z1094⟩,⟨Z2083,(R Z5853 u112 112),Z2083,Z2083⟩,⟨(R Z3016 u106 106),Z7298,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z354,(R (R Z4236 u20 20) u84 84),Z354,Z354⟩,⟨Z1299,(R (R Z5225 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2345,(R (R Z6455 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3177,(R (R Z7651 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z591 u44 44),Z4700,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1447,(R (R Z5311 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2569 113),(R Z6824 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3335⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,(R Z5541 u96 96),Z1789,Z1789⟩,⟨(R u63 Z2826 63),(R (R Z7043 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3614⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,⟨(R u88 Z1159 88),Z5137,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z6036 u70 70),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7429 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4284,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,(R (R Z5244 u20 20) u84 84),Z1324,Z1324⟩,⟨(R u38 Z2363 38),(R (R Z6538 u34 34) u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7724 u44 44) u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨Z1501,(R Z5352 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2635 113),(R Z6901 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3418⟩,⟨⟨Z889,(R Z4950 u76 76),Z889,Z889⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R Z5647 u112 112),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7127 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4076 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨Z2224,Z6124,Z2224,Z2224⟩,⟨Z3109,(R Z7486 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z472,Z4440,Z472,Z472⟩,⟨Z1366,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6566 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R (R Z7754 u34 34) u44 44) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4798,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1517,(R Z5393 u112 112),Z1517,Z1517⟩,⟨Z2690,(R (R Z6941 u44 44) u70 70),Z2690,Z2690⟩,Z3500⟩,⟨⟨Z963,(R Z4988 u76 76),Z963,Z963⟩,⟨Z1917,(R (R Z5713 u96 96) u112 112),Z1917,Z1917⟩,⟨(R u49 Z2932 49),Z7193,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R (R Z5005 u76 76) u96 96) u106 106),Z969,Z969⟩,⟨Z1923,(R (R Z5732 u96 96) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z7217 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4112 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,(R (R Z5194 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2237,(R Z6152 u44 44),Z2237,Z2237⟩,⟨Z3114,(R (R (R Z7578 u34 34) u94 94) u98 98),Z3114,Z3114⟩⟩,⟨⟨Z484,Z4460,Z484,Z484⟩,⟨Z1377,(R (R Z5269 u20 20) u84 84),Z1377,Z1377⟩,⟨(R Z2477 u44 44),(R Z6688 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R (R (R Z7759 u34 34) u44 44) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4822 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1526,(R Z5402 u106 106),Z1526,Z1526⟩,⟨(R Z2698 u84 84),(R Z6970 u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R (R Z5063 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u104 Z2010 104),(R Z5779 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,(R (R (R Z7252 u34 34) u44 44) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4208 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1288,Z1288⟩,⟨Z2327,Z6404,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R (R Z7638 u44 44) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4636 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R (R (R Z5299 u20 20) u84 84) u112 112),Z1406,Z1406⟩,⟨(R u113 Z2537 113),(R Z6762 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u79 Z755 79),(R Z4908 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5522,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2767 38),(R (R (R Z6998 u34 34) u70 70) u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1127 u70 70) u94 94) u118 118),Z5105,(R (R (R Z1127 u70 70) u94 94) u118 118),(R (R (R Z1127 u70 70) u94 94) u118 118)⟩,⟨Z2099,(R Z5869 u112 112),Z2099,Z2099⟩,⟨(R u63 Z3030 63),(R (R Z7354 u34 34) u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4244 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1304,(R (R (R Z5231 u20 20) u84 84) u112 112),Z1304,Z1304⟩,⟨Z2351,(R Z6486 u118 118),Z2351,Z2351⟩,⟨Z3197,(R Z7683 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),Z4724,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1470,Z5327,Z1470,Z1470⟩,⟨(R u49 Z2596 49),(R (R Z6842 u34 34) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1800,(R Z5569 u106 106),Z1800,Z1800⟩,⟨(R u127 Z2846 127),Z7095,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3984 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1181,(R Z5147 u96 96),Z1181,Z1181⟩,⟨(R (R Z2158 u34 34) u44 44),(R (R Z6060 u70 70) u94 94),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3089,(R (R Z7444 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z441 65),Z4320,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1335 u94 94),(R (R Z5250 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2368 38),(R (R Z6548 u34 34) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3241 63),(R (R Z7735 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,(R (R Z4772 u20 20) u84 84),Z693,Z693⟩,⟨Z1506,(R Z5363 u96 96),Z1506,Z1506⟩,⟨Z2658,(R Z6908 u70 70),Z2658,Z2658⟩,Z3460⟩,⟨⟨(R Z912 u84 84),(R Z4967 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z1861 104),(R (R Z5659 u96 96) u112 112),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u88 Z2892 88),(R (R Z7133 u34 34) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5011 u76 76) u96 96),Z1046,Z1046⟩,⟨(R u38 Z1944 38),(R (R Z5747 u96 96) u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2958 113),(R (R Z7228 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4146 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1265,(R (R Z5198 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2276,(R Z6192 u94 94),Z2276,Z2276⟩,⟨Z3118,(R (R Z7589 u34 34) u98 98),Z3118,Z3118⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4492,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,(R (R Z5275 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R (R Z6720 u70 70) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z7763 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4838 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5414 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6977 u44 44) u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,(R (R Z5070 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u104 Z2066 104),(R Z5822 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3004,(R (R Z7256 u34 34) u98 98),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4212 u20 20) u84 84) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z5216 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2331,(R (R Z6411 u34 34) u98 98),Z2331,Z2331⟩,⟨(R u127 Z3154 127),(R (R Z7643 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4664 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1415 u20 20),(R (R (R Z5303 u20 20) u84 84) u112 112),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2541,(R Z6782 u94 94),Z2541,Z2541⟩,Z3320⟩,⟨⟨(R u15 Z760 15),(R (R Z4917 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5532 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2773 38),(R Z7013 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),Z5114,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2108,(R Z5956 u70 70),Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R Z7368 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4250 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1308,(R (R Z5235 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2355,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2355,Z2355⟩,⟨Z3203,(R (R (R Z7689 u34 34) u94 94) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),(R Z4737 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,(R Z5333 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2621 113),(R (R Z6847 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4938 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,Z5585,Z1812,Z1812⟩,⟨(R u127 Z2852 127),(R Z7107 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4028,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1224 88),Z5170,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2204,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2204,Z2204⟩,⟨Z3099,(R (R Z7449 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1339 u94 94),(R (R Z5255 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6556 u34 34) u98 98),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R (R Z7740 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,(R (R (R Z4780 u20 20) u84 84) u112 112),Z697,Z697⟩,⟨Z1510,(R Z5370 u96 96),Z1510,Z1510⟩,⟨(R Z2671 u20 20),(R (R (R Z6922 u34 34) u70 70) u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3488⟩,⟨⟨Z917,(R Z4974 u76 76),Z917,Z917⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7140 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,(R (R Z5052 u76 76) u112 112),Z1053,Z1053⟩,⟨(R Z1998 u40 40),(R Z5751 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2971,Z7237,Z2971,Z2971⟩⟩,⟨⟨Z268,(R (R Z4191 u20 20) u84 84),Z268,Z268⟩,⟨Z1274,(R (R Z5203 u20 20) u84 84),Z1274,Z1274⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6216 u44 44),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3122,(R (R Z7594 u34 34) u98 98),Z3122,Z3122⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨Z1393,(R (R Z5290 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R Z6737 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R (R Z7767 u34 34) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4857 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5456 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R (R (R Z6987 u44 44) u70 70) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1085,Z5076,Z1085,Z1085⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5843 u106 106) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3013,(R (R Z7285 u44 44) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4229 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,(R (R Z5222 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2342,Z6448,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4684,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z5308 u20 20) u84 84) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2546 49),(R (R Z6808 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3325⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1786,(R (R Z5538 u96 96) u112 112),Z1786,Z1786⟩,⟨(R u63 Z2811 63),Z7040,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3602⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1155,Z5128,Z1155,Z1155⟩,⟨(R Z2131 u106 106),(R Z6012 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7421 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4259,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1318,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1318,Z1318⟩,⟨Z2360,(R (R Z6534 u34 34) u98 98),Z2360,Z2360⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R Z7694 u34 34) u94 94) u98 98),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4747 u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1496 u94 94),Z5339,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2632 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3412⟩,⟨⟨(R Z886 u20 20),(R Z4942 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1817,(R Z5605 u96 96),Z1817,Z1817⟩,⟨Z2870,(R (R (R Z7118 u34 34) u94 94) u98 98),Z2870,Z2870⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5177 u106 106),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2218,(R Z6100 u70 70),Z2218,Z2218⟩,⟨Z3106,(R Z7459 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z460,Z4376,Z460,Z460⟩,⟨Z1349,(R (R (R Z5260 u20 20) u84 84) u96 96),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6562 u34 34) u98 98) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7745 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4792 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1514,Z5376,Z1514,Z1514⟩,⟨Z2681,(R (R Z6935 u70 70) u94 94),Z2681,Z2681⟩,Z3495⟩,⟨⟨(R Z941 u20 20),(R Z4978 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,Z5701,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z7186 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,(R (R Z5059 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u104 Z2004 104),(R Z5771 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2984,(R Z7247 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4198 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R (R Z5207 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2313,(R (R Z6256 u34 34) u98 98),Z2313,Z2313⟩,⟨(R u63 Z3128 63),(R Z7626 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4628,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1398,Z1398⟩,⟨(R u113 Z2532 113),Z6751,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z7834 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4890 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R Z5510 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u38 Z2756 38),(R (R (R Z6993 u34 34) u70 70) u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5087,Z1095,Z1095⟩,⟨Z2084,(R Z5857 u112 112),Z2084,Z2084⟩,⟨(R Z3017 u106 106),(R Z7305 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z364,(R (R (R Z4238 u20 20) u84 84) u112 112),Z364,Z364⟩,⟨Z1300,(R (R Z5227 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2347,(R (R Z6456 u34 34) u98 98),Z2347,Z2347⟩,⟨Z3186,(R Z7655 u44 44),Z3186,Z3186⟩⟩,⟨⟨Z618,Z4708,Z618,Z618⟩,⟨Z1452,(R (R Z5312 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u113 Z2571 113),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3341⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,(R Z5547 u112 112),Z1791,Z1791⟩,⟨(R u127 Z2834 127),Z7049,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3615⟩⟩,⟨⟨⟨Z159,Z3884,Z159,Z159⟩,⟨(R u88 Z1161 88),(R Z5138 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2142,(R Z6044 u70 70),Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z7432 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4296,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1328,(R (R Z5245 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2364,(R (R Z6539 u34 34) u98 98),Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,(R Z4761 u106 106),Z688,Z688⟩,⟨Z1502,Z5353,Z1502,Z1502⟩,⟨(R u113 Z2636 113),(R Z6902 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3434⟩,⟨⟨Z907,(R Z4951 u76 76),Z907,Z907⟩,⟨(R u104 Z1849 104),(R Z5648 u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7128 u34 34) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4080 u76 76) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R Z5187 u112 112),Z1236,Z1236⟩,⟨Z2225,(R Z6128 u94 94),Z2225,Z2225⟩,⟨Z3110,(R Z7567 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z475,(R Z4444 u106 106),Z475,Z475⟩,⟨Z1369,(R (R (R (R Z5264 u20 20) u84 84) u96 96) u112 112),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6567 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7755 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4799,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1518,Z5395,Z1518,Z1518⟩,⟨Z2694,(R Z6943 u70 70),Z2694,Z2694⟩,Z3501⟩,⟨⟨(R Z964 u84 84),(R Z4989 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1918 u102 102),(R Z5714 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R Z7197 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1023,Z1023⟩,⟨(R u38 Z1932 38),(R (R (R Z5734 u96 96) u106 106) u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2953 113),(R Z7222 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4124 u20 20) u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1260,(R (R Z5195 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2238,Z6168,Z2238,Z2238⟩,⟨Z3115,(R (R Z7583 u44 44) u94 94),Z3115,Z3115⟩⟩,⟨⟨Z491,Z4468,Z491,Z491⟩,⟨Z1381,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R Z2478 u40 40),(R Z6713 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),(R (R (R Z7760 u34 34) u44 44) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4825,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1553,(R Z5404 u112 112),Z1553,Z1553⟩,⟨(R Z2699 u84 84),(R (R Z6971 u70 70) u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1074,Z1074⟩,⟨Z2029,(R Z5783 u112 112),Z2029,Z2029⟩,⟨Z2995,(R (R Z7253 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4209 u20 20) u84 84) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R (R Z5212 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2328,(R Z6408 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z7639 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4640,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,(R (R Z5300 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u113 Z2538 113),Z6763,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3317⟩,⟨⟨(R u79 Z757 79),(R (R Z4910 u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R (R (R (R Z6999 u34 34) u70 70) u98 98) u118 118),Z2768,Z2768⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5108 u106 106),Z1129,Z1129⟩,⟨Z2102,(R Z5870 u112 112),Z2102,Z2102⟩,⟨(R u63 Z3031 63),(R (R (R Z7357 u34 34) u44 44) u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4246 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1305,(R (R Z5232 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2352,Z6492,Z2352,Z2352⟩,⟨Z3198,Z7684,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R Z4733 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z5328,Z1471,Z1471⟩,⟨(R u49 Z2597 49),(R (R (R Z6843 u34 34) u44 44) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R Z5571 u106 106),Z1808,Z1808⟩,⟨(R u127 Z2847 127),(R Z7096 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3620⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3992,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1211 88),(R Z5153 u112 112),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2159 u44 44),(R (R (R Z6061 u34 34) u70 70) u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z7445 u34 34) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2384,(R (R (R Z6551 u34 34) u44 44) u98 98),Z2384,Z2384⟩,⟨(R u63 Z3245 63),(R (R (R Z7736 u34 34) u44 44) u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z694,(R (R (R Z4773 u20 20) u84 84) u96 96),Z694,Z694⟩,⟨Z1507,(R Z5365 u96 96),Z1507,Z1507⟩,⟨Z2664,(R (R Z6912 u44 44) u70 70),Z2664,Z2664⟩,Z3463⟩,⟨⟨(R Z913 u84 84),(R (R Z4968 u76 76) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1862 104),(R Z5660 u96 96),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7134 u34 34) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R (R Z5017 u76 76) u112 112),Z1048,Z1048⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R Z5748 u96 96) u112 112),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨Z2961,(R Z7233 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z263 38),Z4180,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1267,(R (R Z5200 u20 20) u84 84),Z1267,Z1267⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6194 u34 34) u98 98),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3119,(R (R Z7591 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4496,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1389,(R (R Z5276 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4848,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5417,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6978 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R (R Z5071 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u104 Z2075 104),(R Z5824 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3006,(R Z7260 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4216 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1293,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1293,Z1293⟩,⟨Z2338,(R (R Z6412 u34 34) u98 98),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z567,(R Z4672 u106 106),Z567,Z567⟩,⟨Z1424,(R (R Z5304 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u49 Z2542 49),(R (R Z6783 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3321⟩,⟨⟨(R u15 Z761 15),(R Z4919 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5534 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,(R (R Z7028 u44 44) u70 70),Z2775,Z2775⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),(R Z5116 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2121,(R (R Z5990 u34 34) u98 98),Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R (R Z7390 u44 44) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R (R Z4251 u20 20) u84 84),Z406,Z406⟩,⟨Z1314,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1314,Z1314⟩,⟨(R u38 Z2356 38),(R (R Z6516 u44 44) u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,(R (R (R Z7691 u34 34) u94 94) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z648 79),(R Z4738 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,Z5335,Z1493,Z1493⟩,⟨(R u113 Z2622 113),(R Z6854 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4939 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5587 u96 96),Z1813,Z1813⟩,⟨Z2855,(R (R Z7108 u34 34) u98 98),Z2855,Z2855⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4032,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5173 u106 106),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2212 u44 44),(R (R Z6084 u44 44) u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3100,(R (R Z7450 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z452 65),Z4352,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1340 u94 94),(R (R Z5256 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6558 u34 34) u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7742 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R (R Z4782 u20 20) u84 84),Z704,Z704⟩,⟨Z1511,(R Z5371 u96 96),Z1511,Z1511⟩,⟨(R Z2672 u20 20),(R Z6923 u70 70),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3489⟩,⟨⟨Z934,(R (R Z4975 u76 76) u112 112),Z934,Z934⟩,⟨(R u38 Z1873 38),Z5686,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7141,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1057,(R (R Z5053 u76 76) u112 112),Z1057,Z1057⟩,⟨(R Z1999 u40 40),(R Z5752 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2977,(R (R Z7243 u44 44) u94 94),Z2977,Z2977⟩⟩,⟨⟨Z300,(R (R Z4192 u20 20) u84 84),Z300,Z300⟩,⟨Z1277,(R (R (R Z5204 u20 20) u84 84) u112 112),Z1277,Z1277⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6232,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3123,(R (R (R Z7595 u34 34) u98 98) u118 118),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z513 15),Z4512,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,(R (R Z5291 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4858 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1618,(R Z5469 u112 112),Z1618,Z1618⟩,⟨(R u113 Z2744 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3842,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1086,(R Z5077 u96 96),Z1086,Z1086⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5849 u106 106) u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z3014 u106 106),(R Z7286 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z349,(R (R Z4231 u20 20) u84 84),Z349,Z349⟩,⟨Z1297,(R (R Z5223 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2343,(R Z6452 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z7649 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4693 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5309 u20 20) u84 84) u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2548 49),Z6817,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3327⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1787,(R Z5539 u96 96),Z1787,Z1787⟩,⟨(R u63 Z2814 63),Z7041,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3603⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u88 Z1156 88),(R Z5134 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),Z6019,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7423 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4268,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,(R (R Z5241 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2361,(R (R Z6535 u34 34) u98 98),Z2361,Z2361⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R (R Z7695 u34 34) u94 94) u98 98) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4749 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1497 u94 94),(R Z5341 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3415⟩,⟨⟨(R Z887 u20 20),(R Z4944 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,(R Z5606 u96 96),Z1818,Z1818⟩,⟨(R Z2880 u40 40),(R Z7120 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4064 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5179 u112 112),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2219,Z6104,Z2219,Z2219⟩,⟨Z3107,(R (R Z7481 u44 44) u118 118),Z3107,Z3107⟩⟩,⟨⟨Z463,Z4424,Z463,Z463⟩,⟨Z1363,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6563 u34 34) u98 98) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7746 u34 34) u98 98) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4795 u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1515,Z5377,Z1515,Z1515⟩,⟨Z2684,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2684,Z2684⟩,Z3496⟩,⟨⟨Z960,(R (R Z4980 u76 76) u96 96),Z960,Z960⟩,⟨Z1912,(R Z5704 u112 112),Z1912,Z1912⟩,⟨(R u49 Z2927 49),Z7190,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,(R (R Z5060 u20 20) u84 84),Z1065,Z1065⟩,⟨(R u104 Z2006 104),(R Z5773 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2986,(R (R Z7248 u34 34) u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4200 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R (R Z5208 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2318,(R (R Z6310 u34 34) u98 98),Z2318,Z2318⟩,⟨(R u63 Z3136 63),(R Z7628 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4632,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1400,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1400,Z1400⟩,⟨(R u113 Z2533 113),(R (R Z6754 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R (R Z7844 u44 44) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,Z5518,Z1629,Z1629⟩,⟨(R u38 Z2761 38),(R (R (R Z6995 u34 34) u70 70) u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,Z5088,Z1096,Z1096⟩,⟨Z2087,(R Z5859 u112 112),Z2087,Z2087⟩,⟨Z3018,(R (R Z7322 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4239 u20 20) u84 84) u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1301,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1301,Z1301⟩,⟨Z2348,Z6462,Z2348,Z2348⟩,⟨Z3194,(R Z7679 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z620 15),(R Z4712 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1454,Z5313,Z1454,Z1454⟩,⟨(R u113 Z2576 113),(R Z6835 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3351⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1796,Z5550,Z1796,Z1796⟩,⟨(R u127 Z2837 127),Z7052,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3616⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1162 88),(R (R Z5141 u96 96) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2143,(R Z6052 u70 70),Z2143,Z2143⟩,⟨Z3071,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4298 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z5246 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u38 Z2365 38),(R (R Z6540 u34 34) u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3234 63),(R (R Z7726 u44 44) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R (R Z4768 u20 20) u84 84),Z689,Z689⟩,⟨Z1503,Z5355,Z1503,Z1503⟩,⟨Z2645,(R Z6905 u70 70),Z2645,Z2645⟩,Z3437⟩,⟨⟨Z908,(R Z4952 u76 76),Z908,Z908⟩,⟨(R u104 Z1850 104),(R Z5653 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7129 u34 34) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4092 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R Z5189 u112 112),Z1247,Z1247⟩,⟨Z2230,(R (R Z6130 u34 34) u98 98),Z2230,Z2230⟩,⟨Z3111,(R (R Z7568 u34 34) u98 98),Z3111,Z3111⟩⟩,⟨⟨Z478,Z4448,Z478,Z478⟩,⟨Z1370,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6568 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z7756 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4814,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1519,Z5396,Z1519,Z1519⟩,⟨(R Z2695 u84 84),(R Z6945 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3505⟩,⟨⟨(R Z965 u84 84),(R (R Z4991 u76 76) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5716 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7200 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30240 ok30240)
