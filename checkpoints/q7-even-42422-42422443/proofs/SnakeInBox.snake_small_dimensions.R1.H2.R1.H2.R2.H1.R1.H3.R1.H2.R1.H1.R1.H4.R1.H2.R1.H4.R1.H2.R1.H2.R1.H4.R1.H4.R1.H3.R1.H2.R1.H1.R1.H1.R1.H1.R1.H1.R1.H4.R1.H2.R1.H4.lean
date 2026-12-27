import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92362466721816) (lf 57349) (lf 57349)) (node (lf 10847144912192706764834) (lf 138546787221556) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100344827939109294114897932) (lf 936825693676011532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056439) (lf 936852084371357756) (lf 2056439) (lf 2056439))) (node (node (lf 5033517067) (lf 138546787516440) (lf 5033517067) (lf 5033517067)) (node (lf 925713) (lf 981901273039798348) (lf 925713) (lf 925713)) (node (lf 51132995624981) (lf 801722104780570644) (lf 51132995624981) (lf 51132995624981)) (lf 3211569)) (node (node (lf 12013707411) (lf 774711498374479912) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1826852) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 990893079265738788) (lf 123709890978005) (lf 123709890978005)) (lf 3514795)) (node (node (lf 103914386186389) (lf 954857684640104492) (lf 103914386186389) (lf 103914386186389)) (node (lf 42336097181701) (lf 8117233999950018412552) (lf 42336097181701) (lf 42336097181701)) (node (lf 68727597867093) (lf 7305739413381651562546) (lf 68727597867093) (lf 68727597867093)) (lf 774698304234946576))) (node (node (node (lf 2483134469) (lf 954857684640038936) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 1117015860944044084) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412365) (lf 828739305035202572) (lf 53331750412365) (lf 53331750412365)) (node (lf 17249050873) (lf 990906273405468740) (lf 17249050873) (lf 17249050873))) (node (node (lf 86321394720907) (lf 7379472334386467536924) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 136347495825484) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 945837291111743508) (lf 135804116164807) (lf 135804116164807)) (lf 3350935)) (node (node (lf 85771907383428) (lf 92364077432872) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104750433446281258) (lf 14966784056) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 794719) (lf 108858899480612) (lf 794719) (lf 794719)) (lf 3375481)) (node (node (lf 8117414157133615939732) (lf 8043681230626878980140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583378350214) (lf 765686708007419912) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13872528070710259515448) (lf 120958225186866) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 927820693310439440))) (node (node (node (lf 11208302727) (lf 900819985864507416) (lf 11208302727) (lf 11208302727)) (node (lf 7315234859) (lf 1008906379606097974) (lf 7315234859) (lf 7315234859)) (node (lf 53331750363153) (lf 909804097791148044) (lf 53331750363153) (lf 53331750363153)) (node (lf 3490065) (lf 13288505414) (lf 3490065) (lf 3490065))) (node (node (lf 1187983) (lf 1134992876326256668) (lf 1187983) (lf 1187983)) (node (lf 93089501971846011145191444) (lf 1008926170815397978) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003542139083) (lf 8117513229723985657876) (lf 138003542139083) (lf 138003542139083)) (lf 3375433)) (node (node (lf 84626873552489231146975240) (lf 900812289551695912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126002723126591642) (lf 14966931530) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564941984) (lf 7674674288259443916838) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3441023)) (node (node (lf 1826971) (lf 8265105209906579554348) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 828737106011947016) (lf 1663051) (lf 1663051)) (node (lf 16846119099) (lf 101162318069816) (lf 16846119099) (lf 16846119099)) (lf 8043681215233716191248))) (node (node (node (lf 92918464454791) (lf 119852807847960) (lf 92918464454791) (lf 92918464454791)) (node (lf 11476983951) (lf 1008916274136842312) (lf 11476983951) (lf 11476983951)) (node (lf 1728595) (lf 909808493555646484) (lf 1728595) (lf 1728595)) (node (lf 3440927) (lf 14093746258) (lf 3440927) (lf 3440927))) (node (node (lf 114908697059465) (lf 981870486714155036) (lf 114908697059465) (lf 114908697059465)) (node (lf 828762948696850582) (lf 1004418175020449804) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605909) (lf 93465736462372) (lf 68725718605909) (lf 68725718605909)) (lf 3424599)) (node (node (lf 14698111123) (lf 9298113868637915480104) (lf 14698111123) (lf 14698111123)) (node (lf 103916399599773) (lf 120953527591004) (lf 103916399599773) (lf 103916399599773)) (node (lf 68727060930637) (lf 11140956198) (lf 68727060930637) (lf 68727060930637)) (lf 702640710196887568)) (node (node (lf 10805813393) (lf 1008908577555300404) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 909801898767892488) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153060609606779068) (lf 120958627840056) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 954842293356625936)))) (node (node (node (node (lf 1106053) (lf 954855485616750616) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 1117005965339246644) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 7674593209172499939340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958111) (lf 990895279899902012) (lf 1958111) (lf 1958111))) (node (node (lf 13624254603) (lf 6862945485923151052828) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 1135023662652096588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045637) (lf 7453313349478921994260) (lf 64327672045637) (lf 64327672045637)) (lf 3391797)) (node (node (lf 12013756563) (lf 774711499985092648) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 1004413778718703654) (lf 3825541145) (lf 3825541145)) (node (lf 121510733455517) (lf 12616957988) (lf 121510733455517) (lf 121510733455517)) (lf 3342691)) (node (node (lf 88521223348365) (lf 1135001672419278892) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868501719538221060) (lf 828737101985251336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13724918087124272185396) (lf 828760195756130354) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7600833256674315042832))) (node (node (node (lf 4630814725) (lf 94565516541976) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 837769591349788726) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434569) (lf 846753703007846412) (lf 62127843434569) (lf 62127843434569)) (node (lf 3187075) (lf 115456506216516) (lf 3187075) (lf 3187075))) (node (node (lf 95117487743109) (lf 7895981168451274506268) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 954876378217087054) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 81371645640724) (lf 999917328870719638) (lf 999917328870719638)) (lf 3473729)) (node (node (lf 116558702747780) (lf 1116985074618105896) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648939) (lf 14966816828) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 990902974870536228) (lf 1843423) (lf 1843423)) (lf 3539321)) (node (node (lf 270363) (lf 9298059827641410191404) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 6789203534629336137736) (lf 1646665) (lf 1646665)) (node (lf 1693423836756607032) (lf 846777889579302968) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 1008885487811067920))) (node (node (node (lf 11208417415) (lf 1116992771199516696) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 963872580610654266) (lf 3020201997) (lf 3020201997)) (node (lf 101553310987325458780586000) (lf 936825695555420172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3375385) (lf 120959835799626) (lf 3375385) (lf 3375385))) (node (node (lf 1171591) (lf 7822257242551085383708) (lf 1171591) (lf 1171591)) (node (lf 30239992635415) (lf 666607518017028104) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 9933062164) (lf 120410684874907) (lf 120410684874907)) (lf 3457357)) (node (node (lf 10330428900450345582600) (lf 927833887450169384) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107771) (lf 14966980688) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 846767996659007526) (lf 942183) (lf 942183)) (lf 756683904919994384)) (node (node (lf 999887088542466190) (lf 9298140892434703007788) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 99740291179273090748661770) (lf 846751503984590856) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 70926889558125) (lf 108863999754296) (lf 70926889558125) (lf 70926889558125)) (lf 9298059812248247402512))) (node (node (node (lf 110512261111941) (lf 138546787221528) (lf 110512261111941) (lf 110512261111941)) (node (lf 11409866894) (lf 954873079682203720) (lf 11409866894) (lf 11409866894)) (node (lf 120410953392339) (lf 81371645378580) (lf 120410953392339) (lf 120410953392339)) (node (lf 3195173) (lf 14764900444) (lf 3195173) (lf 3195173))) (node (node (lf 114909770817673) (lf 1134992876326453276) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107986125593821334) (lf 122604942622732) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 891810587452260388) (lf 68725718605853) (lf 68725718605853)) (lf 3391835)) (node (node (lf 8043618171440365453450) (lf 8265123222106065813544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916332482716) (lf 6936606350433440595976) (lf 103916332482716) (lf 103916332482716)) (node (lf 13429734148749316948012) (lf 846770195682263082) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 9297861653864642740240)) (node (node (lf 303139) (lf 954873077803057204) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 9127690248) (lf 59928551710733) (lf 59928551710733)) (node (lf 1056887) (lf 909830483788464188) (lf 1056887) (lf 1056887)) (lf 1134986279256981520)))) (node (node (node (node (lf 1204359) (lf 1116985074618007576) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 116555749425204) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 6936804511016068513804) (lf 114912858300559) (lf 114912858300559)) (node (lf 8658067553) (lf 13288128580) (lf 8658067553) (lf 8658067553))) (node (node (lf 13624500363) (lf 7895963154052764991516) (lf 13624500363) (lf 13624500363)) (node (lf 12483739827) (lf 1117010363385823308) (lf 12483739827) (lf 12483739827)) (node (lf 12544308438262509764628) (lf 828743702544842772) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3424567)) (node (node (lf 29139004497941) (lf 8043555127638289121320) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297257) (lf 93465736896554) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218653) (lf 108856349327396) (lf 139103322218653) (lf 139103322218653)) (lf 3441009)) (node (node (lf 121506840682637) (lf 8264961094718503436332) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151028807) (lf 9127100424) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147495) (lf 846774594265645106) (lf 8121147495) (lf 8121147495)) (lf 8264916043329066860560))) (node (node (node (lf 81373256810629) (lf 102258474123288) (lf 81373256810629) (lf 81373256810629)) (node (lf 90068884532266470469812234) (lf 954863182198439990) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 990868890010025996) (lf 62127843434513) (lf 62127843434513)) (node (lf 3326211) (lf 120953527566404) (lf 3326211) (lf 3326211))) (node (node (lf 702640716170477700) (lf 9150359765465805717532) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524332597) (lf 1135020364117442638) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 111060607123476) (lf 1794139) (lf 1794139)) (lf 3178821)) (node (node (lf 5838921751) (lf 8264961092519480180776) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 945864779774967878) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 114356457701412) (lf 1843297) (lf 1843297)) (lf 3391869)) (node (node (lf 188431) (lf 1008900880974053420) (lf 188431) (lf 188431)) (node (lf 44535120437257) (lf 801715508247674888) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056315) (lf 8117414170323392626744) (lf 2056315) (lf 2056315)) (lf 7379517363785671557136))) (node (node (node (lf 1122313) (lf 109956263641112) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 1116994970222952506) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085573265) (lf 990868891083964428) (lf 123709085573265) (lf 123709085573265)) (node (lf 3375389) (lf 115462680232016) (lf 3375389) (lf 3375389))) (node (node (lf 1140973577) (lf 9297996768450533867548) (lf 1140973577) (lf 1140973577)) (node (lf 11437512781245968597014) (lf 9127583752) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675162) (lf 846767993437601828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490127)) (node (node (lf 3959660571) (lf 92366493548584) (lf 3959660571) (lf 3959660571)) (node (lf 4094074925) (lf 115455969452114) (lf 4094074925) (lf 4094074925)) (node (lf 2039977) (lf 11140628518) (lf 2039977) (lf 2039977)) (lf 900799095143333904)) (node (node (lf 270365) (lf 1135001672419770412) (lf 270365) (lf 270365)) (node (lf 119860593516682) (lf 9127362568) (lf 119860593516682) (lf 119860593516682)) (node (lf 114852675792889672658288700) (lf 8117477220718175928376) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981863889644388368))) (node (node (node (lf 900812293645844612) (lf 1008922871206674456) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 368681) (lf 1117002666804641864) (lf 368681) (lf 368681)) (node (lf 119861130461395) (lf 765693307761541140) (lf 119861130461395) (lf 119861130461395)) (lf 3326245)) (node (node (lf 936836693155233932) (lf 954848890426392604) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136309) (lf 9932890132) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 97863783039012) (lf 68725987057741) (lf 68725987057741)) (lf 3244381)) (node (node (lf 51131384569877) (lf 9150593959243499175976) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150084252) (lf 630578722407284744) (lf 138551150084252) (lf 138551150084252)) (node (lf 1958095) (lf 7453376411968333201450) (lf 1958095) (lf 1958095)) (lf 756683907336044560)) (node (node (lf 10773132750418941878306) (lf 1135017065582231604) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 59929625501773) (lf 666609715228344332) (lf 59929625501773) (lf 59929625501773)) (node (lf 1007727) (lf 103361341325372) (lf 1007727) (lf 1007727)) (lf 900805692213133336)))) (node (node (node (node (lf 1409359877) (lf 837764092583575576) (lf 1409359877) (lf 1409359877)) (node (lf 3825541157) (lf 1008926169741606964) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125265038) (lf 7674674273965792755724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1056889) (lf 990902974870536260) (lf 1056889) (lf 1056889))) (node (node (lf 42333143965709) (lf 9150341751067296202780) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286643) (lf 1135026961187029068) (lf 33538930286643) (lf 33538930286643)) (node (lf 120960574963860) (lf 103364025614356) (lf 120960574963860) (lf 120960574963860)) (lf 3391803)) (node (node (lf 83418980840614172431630340) (lf 9297933724652820332584) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136351858475176) (lf 1004417078058942514) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520860) (lf 120952453627940) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178869)) (node (node (lf 121508719730837) (lf 9297996777246626889772) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821732469624815622) (lf 7674593206973476683784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712130775) (lf 108863597101106) (lf 16712130775) (lf 16712130775)) (lf 819734300642934800))) (node (node (node (lf 2617368583) (lf 123151745187864) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 100063074943030) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192781) (lf 891789699281633292) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 111063962566726) (lf 3293449) (lf 3293449))) (node (node (lf 774704907479523460) (lf 85767007666204) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538661720085) (lf 9298167936022699835476) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 8117504222524730900500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293509)) (node (node (lf 14429642887) (lf 7822257249148155150376) (lf 14429642887) (lf 14429642887)) (node (lf 846779546229620890) (lf 990900776048754758) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12987084341976450596896) (lf 950308) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3539325)) (node (node (lf 1319055) (lf 8265069181109560524844) (lf 1319055) (lf 1319055)) (node (lf 114912455614601) (lf 7674674271766769500168) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389615675) (lf 936849882932084792) (lf 8389615675) (lf 8389615675)) (lf 9297996761853464100880))) (node (node (node (lf 79791760605864921497911300) (lf 1117002666804314136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12617883818) (lf 9150539925943575281722) (lf 12617883818) (lf 12617883818)) (node (lf 114912791167120) (lf 828743699055018004) (lf 114912791167120) (lf 114912791167120)) (node (lf 3490077) (lf 990906274479308880) (lf 3490077) (lf 3490077))) (node (node (lf 5435957257) (lf 900805694897848348) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 1004384090159480844) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 828755793682972708) (lf 53332555817045) (lf 53332555817045)) (lf 3277139)) (node (node (lf 10537361547) (lf 927833889731887144) (lf 10537361547) (lf 10537361547)) (node (lf 8389107757) (lf 884831) (lf 8389107757) (lf 8389107757)) (node (lf 7315742795) (lf 7674755353052736733222) (lf 7315742795) (lf 7315742795)) (lf 1116971880478343184)) (node (node (lf 6509830169) (lf 1116992771199516724) (lf 6509830169) (lf 6509830169)) (node (lf 44535388921925) (lf 108860778528776) (lf 44535388921925) (lf 44535388921925)) (node (lf 139105067049149) (lf 936849884811231288) (lf 139105067049149) (lf 139105067049149)) (lf 1134986279256686608))) (node (node (node (lf 1006739467) (lf 1117012562409111576) (lf 1006739467) (lf 1006739467)) (node (lf 7583670289) (lf 981897974504865868) (lf 7583670289) (lf 7583670289)) (node (lf 119861130453138) (lf 7305712375291212873748) (lf 119861130453138) (lf 119861130453138)) (lf 3326247)) (node (node (lf 5570207763) (lf 981870488190664732) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 122607492284452) (lf 31339772715033) (lf 31339772715033)) (node (lf 51132995575837) (lf 891813885987192868) (lf 51132995575837) (lf 51132995575837)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 9298275998224501112872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 6789068426640514777096) (lf 581699) (lf 581699)) (node (lf 7852679251) (lf 936842188229836842) (lf 7852679251) (lf 7852679251)) (lf 8264898028930557345808)) (node (node (lf 1368103) (lf 119852807847988) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 828739301008506892) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105595) (lf 909830486070214716) (lf 2105595) (lf 2105595)) (lf 85769423388696))))) (node (node (node (node (node (lf 90117) (lf 819747494782369816) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 954876376337989684) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523139655) (lf 9395535884) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056431) (lf 12617351228) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 1135043453861691416) (lf 9597722763) (lf 9597722763)) (node (lf 1369155862324903952) (lf 1008922871206674508) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 64327135158341) (lf 801722105317441556) (lf 64327135158341) (lf 64327135158341)) (lf 3244337)) (node (node (lf 14161191059) (lf 6715389554328785485864) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 7248535588) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 101162317971492) (lf 139103322218715) (lf 139103322218715)) (lf 3539297)) (node (node (lf 103914386186381) (lf 1008900880973856812) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953868503918762827842) (lf 666607518889443336) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 68727597867061) (lf 7453313365971596410930) (lf 68727597867061) (lf 68727597867061)) (lf 6715389541134645952528))) (node (node (node (lf 4630618117) (lf 963864884028997656) (lf 4630618117) (lf 4630618117)) (node (lf 12416524455) (lf 136347495825460) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 846753700323491852) (lf 62127843434573) (lf 62127843434573)) (node (lf 17249050849) (lf 114356457701444) (lf 17249050849) (lf 17249050849))) (node (node (lf 95117487743115) (lf 774704902915325980) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661834773) (lf 138546787516492) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 9932668948) (lf 118211661586583) (lf 118211661586583)) (lf 3375425)) (node (node (lf 116558702747794) (lf 954855485616848936) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104750433446281242) (lf 1004413780195098684) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778331) (lf 108859436351524) (lf 778331) (lf 778331)) (lf 3424633)) (node (node (lf 8117414157133615939724) (lf 8265042159511796252716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113263121064070) (lf 7674611221371986198536) (lf 113263121064070) (lf 113263121064070)) (node (lf 13872528070710259515448) (lf 11946328114) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 954842291477315600))) (node (node (node (lf 13355786375) (lf 100060658843672) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 7822320309438543102010) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 909804098328018956) (lf 62127843385361) (lf 62127843385361)) (node (lf 3277077) (lf 114362765934666) (lf 3277077) (lf 3277077))) (node (node (lf 13892722831) (lf 819740899189112860) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337364) (lf 9298167939321234718810) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733373595) (lf 945837293393559572) (lf 121510733373595) (lf 121510733373595)) (lf 3424585)) (node (node (lf 10330428900450345598996) (lf 7600959370658021179432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 111057922941002) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005126304) (lf 828753598149492774) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539327)) (node (node (lf 1237135) (lf 963864885774172204) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 7453331357280361742344) (lf 50033081294923) (lf 50033081294923)) (node (lf 138555311210682) (lf 101162854940728) (lf 138555311210682) (lf 138555311210682)) (lf 8265042144118633463824))) (node (node (node (lf 110510650499207) (lf 123151745384472) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040419495) (lf 109958679593032) (lf 16040419495) (lf 16040419495)) (node (lf 50033618231379) (lf 936830091722522644) (lf 50033618231379) (lf 50033618231379)) (node (lf 3490079) (lf 14093811794) (lf 3490079) (lf 3490079))) (node (node (lf 88520417976457) (lf 1008892084881031196) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986675685277862) (lf 9396019212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398294557) (lf 828760191729549348) (lf 51133398294557) (lf 51133398294557)) (lf 3490135)) (node (node (lf 12550627467) (lf 8265105207707556298792) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021037) (lf 630578717038575624) (lf 139100906021037) (lf 139100906021037)) (node (lf 68727060930605) (lf 828755794488393770) (lf 68727060930605) (lf 68727060930605)) (lf 7379400270195359711248)) (node (node (lf 15100813469) (lf 102262098051124) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 114358336749576) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104999932092) (lf 12348915768) (lf 139104999932092) (lf 139104999932092)) (lf 9298113855443775946768)))) (node (node (node (node (lf 1138821) (lf 963862685005709336) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 963886874261880884) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929432590) (lf 747674511205515276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153058960071049438) (lf 103361878523964) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 13624270987) (lf 7379454319987958022172) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 981902372551442508) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995510293) (lf 7674674278363839266836) (lf 51132995510293) (lf 51132995510293)) (lf 3424565)) (node (node (lf 14161240211) (lf 7600833269868454576168) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 14966636582) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 990895278289027108) (lf 139103053766813) (lf 139103053766813)) (lf 3178861)) (node (node (lf 103914654638229) (lf 7379517379178834346028) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953868503918561476612) (lf 846751500763168776) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13724936101522781667380) (lf 7674692309255023198258) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 7822194185559232315408))) (node (node (node (lf 9463472261) (lf 1116987273641295896) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 900819986133090358) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 909804095509397516) (lf 44535523123217) (lf 44535523123217)) (node (lf 3252619) (lf 14764703812) (lf 3252619) (lf 3252619))) (node (node (lf 95118293082253) (lf 8043555121041219354652) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 963883577471844430) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 108861583835156) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3506497)) (node (node (lf 1237015) (lf 7379517376979811090472) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 778308) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 111057922768932) (lf 1827035) (lf 1827035)) (lf 3187075)) (node (node (lf 270359) (lf 927836086473424940) (lf 270359) (lf 270359)) (node (lf 44535120453701) (lf 801715505026449416) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712130745) (lf 7453331383668640809016) (lf 16712130745) (lf 16712130745)) (lf 79172353818640))) (node (node (node (lf 13355901063) (lf 102259682131992) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 981886979388571706) (lf 7315234853) (lf 7315234853)) (node (lf 101553901283135817486237712) (lf 120955675049996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3408153) (lf 13556875338) (lf 3408153) (lf 3408153))) (node (node (lf 1695887) (lf 8264979100320919928860) (lf 1695887) (lf 1695887)) (node (lf 11437233557518980268054) (lf 74773166325768) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 138003407855771) (lf 990873289667346452) (lf 138003407855771) (lf 138003407855771)) (lf 3490125)) (node (node (lf 1269787) (lf 954855485617045544) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 114356994695248) (lf 33539064504349) (lf 33539064504349)) (node (lf 13060808272824844697634) (lf 891803990382641190) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 774698303697911824)) (node (node (lf 1318945) (lf 1008900882047959084) (lf 1318945) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 891787497708224520) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727329366109) (lf 891813888537444408) (lf 68727329366109) (lf 68727329366109)) (lf 927820693310636048))) (node (node (node (lf 110512261177481) (lf 1008919572671741976) (lf 110512261177481) (lf 110512261177481)) (node (lf 15973302438) (lf 963880278936961096) (lf 15973302438) (lf 15973302438)) (node (lf 118211795902611) (lf 747678906567671828) (lf 118211795902611) (lf 118211795902611)) (node (lf 3227941) (lf 950380) (lf 3227941) (lf 3227941))) (node (node (lf 720655664502898824) (lf 927827292662120476) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 122604942688268) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 936846584397053988) (lf 53332555767885) (lf 53332555767885)) (lf 3440987)) (node (node (lf 1286173) (lf 981877085260431400) (lf 1286173) (lf 1286173)) (node (lf 138551150198956) (lf 630578719186059272) (lf 138551150198956) (lf 138551150198956)) (node (lf 13429788191944845393964) (lf 891806189405896746) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 6346436645261274316816)) (node (node (lf 319523) (lf 1008916274136809524) (lf 319523) (lf 319523)) (node (lf 51132727140421) (lf 9127755784) (lf 51132727140421) (lf 51132727140421)) (node (lf 1056879) (lf 936852081955340348) (lf 1056879) (lf 1056879)) (lf 756690501989793816)))) (node (node (node (node (lf 1204363) (lf 1134999473395925016) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1117009263874179124) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967751) (lf 828739301813977100) (lf 131405666967751) (lf 131405666967751)) (node (lf 1056893) (lf 108858899480644) (lf 1056893) (lf 1056893))) (node (node (lf 7453250302387237781643) (lf 8043537106642709839900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12215279762) (lf 1135024762163740748) (lf 12215279762) (lf 12215279762)) (node (lf 121510330785941) (lf 828743703081713684) (lf 121510330785941) (lf 121510330785941)) (lf 3506487)) (node (node (lf 46731190542357) (lf 8264916056523206393896) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630952) (lf 1004406082942500914) (lf 12416630952) (lf 12416630952)) (node (lf 139103053717661) (lf 111055641018404) (lf 139103053717661) (lf 139103053717661)) (lf 3457393)) (node (node (lf 121508719763613) (lf 819749697698054188) (lf 121508719763613) (lf 121508719763613)) (node (lf 43435608825863) (lf 74774038741000) (lf 43435608825863) (lf 43435608825863)) (node (lf 8121147479) (lf 11945934898) (lf 8121147479) (lf 8121147479)) (lf 774698308261478416))) (node (node (node (lf 1105927) (lf 109955995041816) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 963870381587398710) (lf 12550774955) (lf 12550774955)) (node (lf 53331750395977) (lf 76973062258700) (lf 53331750395977) (lf 53331750395977)) (node (lf 3350935) (lf 120954064437316) (lf 3350935) (lf 3350935))) (node (node (lf 774698310208405636) (lf 9297933718055750565916) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 963886876006727764) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 909808495837659156) (lf 51133398278219) (lf 51133398278219)) (lf 3195205)) (node (node (lf 12282159251) (lf 819747498674798632) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 1004418178912763974) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600452128) (lf 114356994572324) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3416479)) (node (node (lf 10551960966120767406094) (lf 94565516804140) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1477224663142154248) (lf 6936804508817045258248) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8389615731) (lf 846777892263657528) (lf 8389615731) (lf 8389615731)) (lf 819734302119346192))) (node (node (node (lf 40133852274697) (lf 954873077803057176) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 1135009369000869946) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085524113) (lf 76973599457292) (lf 123709085524113) (lf 123709085524113)) (node (lf 3391773) (lf 120960238452816) (lf 3391773) (lf 3391773))) (node (node (lf 1140957193) (lf 900805692481929244) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 14966390792) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 91264028819492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211601)) (node (node (lf 6107144219) (lf 1116985074618302504) (lf 6107144219) (lf 6107144219)) (node (lf 4094074909) (lf 122609640243282) (lf 4094074909) (lf 4094074909)) (node (lf 1646761) (lf 91266713419814) (lf 1646761) (lf 1646761)) (lf 79169937670160)) (node (node (lf 6509830173) (lf 100060658843700) (lf 6509830173) (lf 6509830173)) (node (lf 13826089098) (lf 74774039003144) (lf 13826089098) (lf 13826089098)) (node (lf 114852675792889672121417788) (lf 909828287046959160) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1008885487811264528))) (node (node (node (lf 900812294115631238) (lf 116555749425176) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583670313) (lf 1135017065582559304) (lf 7583670313) (lf 7583670313)) (node (lf 981902380739747986) (lf 6789203541226405904404) (lf 981902380739747986) (lf 981902380739747986)) (lf 3162407)) (node (node (lf 936836693155233928) (lf 9150539909450900865052) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825655849) (lf 14966489108) (lf 3825655849) (lf 3825655849)) (node (lf 53332555702301) (lf 97864319909924) (lf 53332555702301) (lf 53332555702301)) (lf 3277149)) (node (node (lf 85835946946058649289785356) (lf 9298167911833444024360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499769) (lf 666607514057605128) (lf 499769) (lf 499769)) (node (lf 8657969261) (lf 7674737340853250474026) (lf 8657969261) (lf 8657969261)) (lf 7600815242275805528080)) (node (node (lf 10773096719422698307588) (lf 113254932774964) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132727140365) (lf 7453151215494289850380) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007711) (lf 891816087560699964) (lf 1007711) (lf 1007711)) (lf 85767007469592)))) (node (node (node (node (lf 2483101701) (lf 900814488306286616) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 119854284357684) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092016033906830) (lf 101164465455116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8657969249) (lf 111057922768964) (lf 8657969249) (lf 8657969249))) (node (node (lf 81000834017446539126980612) (lf 9297915703657241051164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 123152819290188) (lf 31339638579237) (lf 31339638579237)) (node (lf 14765695124) (lf 846758101591228436) (lf 14765695124) (lf 14765695124)) (lf 3440955)) (node (node (lf 83418980840616371454885892) (lf 819747494782468136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16644513960) (lf 14966734898) (lf 16644513960) (lf 16644513960)) (node (lf 1135028616763703452) (lf 7248314404) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3277173)) (node (node (lf 121508719730829) (lf 900814488574951468) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393167559) (lf 91268592222216) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712130743) (lf 891810590539431986) (lf 16712130743) (lf 16712130743)) (lf 837748699420852240))) (node (node (node (lf 4765048839) (lf 7516618776) (lf 4765048839) (lf 4765048839)) (node (lf 102266125508746) (lf 1116992771199696950) (lf 102266125508746) (lf 102266125508746)) (node (lf 53331750395921) (lf 7674755338759085572108) (lf 53331750395921) (lf 53331750395921)) (node (lf 3244301) (lf 114362497499206) (lf 3244301) (lf 3244301))) (node (node (lf 1171471) (lf 1008892084880834588) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 1117009263874408532) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439179) (lf 936830093601931284) (lf 121510733439179) (lf 121510733439179)) (lf 3342661)) (node (node (lf 14429905047) (lf 8264979106917989695528) (lf 14429905047) (lf 14429905047)) (node (lf 1126003273486450858) (lf 108858899685446) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890896033) (lf 120953527566372) (lf 123709890896033) (lf 123709890896033)) (lf 3359103)) (node (node (lf 1826977) (lf 927836088755142700) (lf 1826977) (lf 1826977)) (node (lf 13490512009) (lf 101164197019656) (lf 13490512009) (lf 13490512009)) (node (lf 8255135803) (lf 945857082321043512) (lf 8255135803) (lf 8255135803)) (lf 900799095412162576))) (node (node (node (lf 79791760605869319544422404) (lf 113254932774936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611226252) (lf 1008908578629353530) (lf 11611226252) (lf 11611226252)) (node (lf 123159329751184) (lf 846758097832935444) (lf 123159329751184) (lf 123159329751184)) (node (lf 3522845) (lf 990906275016179792) (lf 3522845) (lf 3522845))) (node (node (lf 82209907356971112272592904) (lf 927827290380402716) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 122604942032908) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 846770192460890148) (lf 53332555817037) (lf 53332555817037)) (lf 3391829)) (node (node (lf 12550643867) (lf 8265096200508301541416) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 1826924) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 909818391442309158) (lf 7315742763) (lf 7315742763)) (lf 1134986279256260624)) (node (node (lf 270353) (lf 900822184887795764) (lf 270353) (lf 270353)) (node (lf 59928820162635) (lf 891787500258377736) (lf 59928820162635) (lf 59928820162635)) (node (lf 141304224522429) (lf 936849885348102200) (lf 141304224522429) (lf 141304224522429)) (lf 7822347307946563190800))) (node (node (node (lf 2885787659) (lf 123152819290136) (lf 2885787659) (lf 2885787659)) (node (lf 335889) (lf 1008919572671742028) (lf 335889) (lf 335889)) (node (lf 1744981) (lf 7453286327881157722132) (lf 1744981) (lf 1744981)) (lf 3162411)) (node (node (lf 5570453523) (lf 9298140883638609985564) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 122608834625572) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 909828284765110308) (lf 68725718556701) (lf 68725718556701)) (lf 3440993)) (node (node (lf 85837127663780156267462668) (lf 819749693805723692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 666607516205088776) (lf 614467) (lf 614467)) (node (lf 7852679219) (lf 11409391658) (lf 7852679219) (lf 7852679219)) (lf 756683909751963664)) (node (node (lf 30239321546759) (lf 123151745384500) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 76970377641996) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105591) (lf 114361826410556) (lf 2105591) (lf 2105591)) (lf 1116978477548142616))))) (node (node (node (node (node (lf 90119) (lf 900812289282998296) (lf 90119) (lf 90119)) (node (lf 12282306727) (lf 1008919572671742004) (lf 12282306727) (lf 12282306727)) (node (lf 100949364644900102929465414) (lf 76973061996556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056415) (lf 12617416764) (lf 2056415) (lf 2056415))) (node (node (lf 10403029131) (lf 6346436651858344083484) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 116555749425228) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 6936804515414115024916) (lf 46734814781461) (lf 46734814781461)) (lf 3162419)) (node (node (lf 12013723795) (lf 6862963506918730334248) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 1004396186532397094) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890977949) (lf 101162854842404) (lf 123709890977949) (lf 123709890977949)) (lf 3162467)) (node (node (lf 121506572230797) (lf 94565516607532) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 666607519426314248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528305913909) (lf 101167015591986) (lf 66528305913909) (lf 66528305913909)) (lf 7379472327789397770256))) (node (node (node (lf 2483200005) (lf 981879282806915096) (lf 2483200005) (lf 2483200005)) (node (lf 11342766217) (lf 138546787516468) (lf 11342766217) (lf 11342766217)) (node (lf 44535523155985) (lf 7453331359479384997900) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249018081) (lf 14093533252) (lf 17249018081) (lf 17249018081))) (node (node (lf 95118293049483) (lf 7600833263271384809500) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524299827) (lf 1135043453861691468) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116066455) (lf 990873288056537108) (lf 135804116066455) (lf 135804116066455)) (lf 3408193)) (node (node (lf 116558232961156) (lf 1008898681950601256) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104750433446215706) (lf 1004418178241675324) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778327) (lf 936859778536783908) (lf 778327) (lf 778327)) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 900814490990870572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117661167575174) (lf 765686710691774472) (lf 117661167575174) (lf 117661167575174)) (node (lf 1693419988264583224) (lf 990889782341763122) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 963849490866274320))) (node (node (node (lf 11208351879) (lf 954863182198259736) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 900822187572265018) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192721) (lf 114358605185036) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293461) (lf 8117504252211544850506) (lf 3293461) (lf 3293461))) (node (node (lf 1171595) (lf 7379535384781250838556) (lf 1171595) (lf 1171595)) (node (lf 93091568025198314593222676) (lf 1135030259722092640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003542139035) (lf 120956211920916) (lf 138003542139035) (lf 138003542139035)) (lf 3162443)) (node (node (lf 10330428896601853558792) (lf 8265042157312772997160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124085) (lf 122609103372362) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564843680) (lf 7453331373773036159014) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 7516618787)) (node (node (lf 1826967) (lf 8265123224305089069100) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385855918146) (lf 103363220307976) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2072701) (lf 7453376419664914595896) (lf 2072701) (lf 2072701)) (lf 900799097828081680))) (node (node (node (lf 110512261111943) (lf 7516815384) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 8265069196502723313736) (lf 16040419471) (lf 16040419471)) (node (lf 102158438020456222141603906) (lf 9932406804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 3522847) (lf 990907374527807570) (lf 3522847) (lf 3522847))) (node (node (lf 114908697043081) (lf 85769423781916) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675685277846) (lf 14966423564) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605901) (lf 846774590507466788) (lf 68725718605901) (lf 68725718605901)) (lf 3539287)) (node (node (lf 14698111115) (lf 963862686750916648) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 6567671468958578475016) (lf 139100906021021) (lf 139100906021021)) (node (lf 68726792233005) (lf 101166478721066) (lf 68726792233005) (lf 68726792233005)) (lf 702640711807500304)) (node (node (lf 15100813457) (lf 1116994970222805044) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 8117504215927661133832) (lf 59929625469003) (lf 59929625469003)) (node (lf 140754468700348) (lf 12348981304) (lf 140754468700348) (lf 140754468700348)) (lf 1008885488885170192)))) (node (node (node (node (lf 1204357) (lf 1008898681950502936) (lf 1204357) (lf 1204357)) (node (lf 100066833784966) (lf 981901273039798324) (lf 100066833784966) (lf 100066833784966)) (node (lf 114912858300615) (lf 97865930522636) (lf 114912858300615) (lf 114912858300615)) (node (lf 8658067577) (lf 909835981346619460) (lf 8658067577) (lf 8658067577))) (node (node (lf 11476885643) (lf 756690504405811228) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 1008923970718318668) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 7748461254658811691028) (lf 64327672045589) (lf 64327672045589)) (lf 3359031)) (node (node (lf 14161436819) (lf 7822194198753371848744) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 1004400584847409194) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 103361341259812) (lf 139103322218709) (lf 139103322218709)) (lf 3244397)) (node (node (lf 121506840682645) (lf 819749695282135084) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 74771354386440) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 103366038880306) (lf 2023543) (lf 2023543)) (lf 7895981161854204739600))) (node (node (node (lf 10000343173) (lf 1135001672419213336) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380184383522) (lf 8265042165009354391606) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 62128917192783) (lf 936825693676273676) (lf 62128917192783) (lf 62128917192783)) (node (lf 3285391) (lf 884804) (lf 3285391) (lf 3285391))) (node (node (lf 95118293049477) (lf 8264916049926136627228) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538930286629) (lf 1008919573745631310) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 891794097865015316) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522881)) (node (node (lf 3691192343) (lf 819747496258879528) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 1826884) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 13959299108) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 221207) (lf 963864884029259820) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 97865662087176) (lf 40136939708425) (lf 40136939708425)) (node (lf 17249018041) (lf 7674692312553558081592) (lf 17249018041) (lf 17249018041)) (lf 1116971880478572560))) (node (node (node (lf 13356032135) (lf 954865381221548056) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 1008908577555447866) (lf 7315365933) (lf 7315365933)) (node (lf 123709085573321) (lf 9396125708) (lf 123709085573321) (lf 123709085573321)) (node (lf 3424537) (lf 990902975944425546) (lf 3424537) (lf 3424537))) (node (node (lf 1187857) (lf 837755300114546716) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695334) (lf 909801897895477256) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956933029675210) (lf 81371645968404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359055)) (node (node (lf 1946378259) (lf 981877083783921704) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860085) (lf 14093639762) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 909818389160558630) (lf 6912794663) (lf 6912794663)) (lf 79168327057424)) (node (node (lf 2214830105) (lf 9298167914032467279916) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 909801896486141960) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329366077) (lf 7674755362948341383224) (lf 68727329366077) (lf 68727329366077)) (lf 954842291477512208))) (node (node (node (lf 756683911430455428) (lf 113257214492696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15973302414) (lf 981894677446475848) (lf 15973302414) (lf 15973302414)) (node (lf 120410819158163) (lf 7453232284685629177876) (lf 120410819158163) (lf 120410819158163)) (lf 3260709)) (node (node (lf 7674566190327676371080) (lf 8043735265026314502172) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 81370236092436) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057749) (lf 11945787428) (lf 68725987057749) (lf 68725987057749)) (lf 3490139)) (node (node (lf 15944730714125) (lf 9298140890235679752232) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198940) (lf 8117197971152999383048) (lf 138551150198940) (lf 138551150198940)) (node (lf 1957999) (lf 936842186350690346) (lf 1957999) (lf 1957999)) (lf 756683905725431824)) (node (node (lf 352291) (lf 109958679560244) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 74774576201736) (lf 59928820162629) (lf 59928820162629)) (node (lf 1056863) (lf 12617023548) (lf 1056863) (lf 1056863)) (lf 774704900767711256)))) (node (node (node (node (lf 80273610948740) (lf 94561490010136) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825541159) (lf 1135023662652096564) (lf 3825541159) (lf 3825541159)) (node (lf 113813078204559) (lf 7305739392490930634764) (lf 113813078204559) (lf 113813078204559)) (node (lf 8658034801) (lf 936859778536783940) (lf 8658034801) (lf 8658034801))) (node (node (lf 1155085) (lf 8264898035527627112476) (lf 1155085) (lf 1155085)) (node (lf 12483715218) (lf 1008926169741606988) (lf 12483715218) (lf 12483715218)) (node (lf 14765695186) (lf 7453331363877431509012) (lf 14765695186) (lf 14765695186)) (lf 3522871)) (node (node (lf 46732801155093) (lf 774711502401011752) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 1004411580500721714) (lf 16644513974) (lf 16644513974)) (node (lf 1008927827197329564) (lf 114354578554916) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3482023)) (node (node (lf 103914386137229) (lf 9150404810258172526636) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 74774575611912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147447) (lf 97863783186482) (lf 8121147447) (lf 8121147447)) (lf 9150359758868735950864))) (node (node (node (lf 2617319431) (lf 5100699672) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 981884780365316150) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418185) (lf 76973599129612) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 7785513028) (lf 3178761) (lf 3178761))) (node (node (lf 774704907479523466) (lf 837755296490618908) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325255864357) (lf 981901274516242516) (lf 64325255864357) (lf 64325255864357)) (node (lf 104575551798932480008470554) (lf 909808496374530068) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3227973)) (node (node (lf 14429642899) (lf 9150404808059149271080) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 13288333382) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 14764703780) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3473789)) (node (node (lf 1319067) (lf 1116987273641558060) (lf 1319067) (lf 1319067)) (node (lf 1477224663142137864) (lf 828737102790721544) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8389615723) (lf 846777892800528440) (lf 8389615723) (lf 8389615723)) (lf 7379535378184181071888))) (node (node (node (lf 40134926082057) (lf 1008916274136809496) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059277) (lf 8265096210403906191418) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159329751240) (lf 747678904554389524) (lf 123159329751240) (lf 123159329751240)) (node (lf 3440925) (lf 13959528528) (lf 3440925) (lf 3440925))) (node (node (lf 44531361882121) (lf 7600959364060951412764) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 990866691188293640) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 11140382756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244369)) (node (node (lf 6107389979) (lf 1134999473396219944) (lf 6107389979) (lf 6107389979)) (node (lf 8389107765) (lf 14764728412) (lf 8389107765) (lf 8389107765)) (node (lf 16711753897) (lf 91267250290726) (lf 16711753897) (lf 16711753897)) (lf 954842291477086224)) (node (node (lf 2214797329) (lf 954863182198259764) (lf 2214797329) (lf 2214797329)) (node (lf 14631395466) (lf 74774575874056) (lf 14631395466) (lf 14631395466)) (node (lf 114852565098911132447113276) (lf 7748569360841078079544) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 79172354015248))) (node (node (node (lf 900812294115631236) (lf 1117009263874179096) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 368657) (lf 954876376337989708) (lf 368657) (lf 368657)) (node (lf 117661972979858) (lf 6936777493816350752788) (lf 117661972979858) (lf 117661972979858)) (lf 3211559)) (node (node (lf 1204243) (lf 9298113862040845713436) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 81371108990996) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 846777889042399268) (lf 68725987057693) (lf 68725987057693)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 1116985074618597416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1441222253529727008) (lf 6124985639985762959368) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7584194641) (lf 891806191956049962) (lf 7584194641) (lf 7584194641)) (lf 7822176171160722800656)) (node (node (lf 10773132748219717271556) (lf 116553870311476) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928820162573) (lf 81373255860236) (lf 59928820162573) (lf 59928820162573)) (node (lf 974959) (lf 7674755365147364638780) (lf 974959) (lf 974959)) (lf 954848888546885656)))) (node (node (node (node (lf 4630585349) (lf 94563100622872) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1117012562409111604) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 8117396131735627300876) (lf 1712209) (lf 1712209)) (node (lf 1056881) (lf 111058459639876) (lf 1056881) (lf 1056881))) (node (node (lf 81000834017453136398098442) (lf 774704901304713244) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339638579221) (lf 1117015860944044108) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672278) (lf 909808493555908628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506491)) (node (node (lf 117108525670547) (lf 837761893560385576) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 122607492759602) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 7785185316) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3309941)) (node (node (lf 6936696433977169445004) (lf 7600959372857044434988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113812943986823) (lf 747672312182259720) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577650871) (lf 909824988512075826) (lf 16577650871) (lf 16577650871)) (lf 900799095143563280))) (node (node (node (lf 9597689991) (lf 136347495333912) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 1135007169977614390) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 111060070252556) (lf 62127843418129) (lf 62127843418129)) (node (lf 3260685) (lf 936857581392625734) (lf 3260685) (lf 3260685))) (node (node (lf 5301739535) (lf 85769423585308) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 1135023662652325972) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 936830094138802196) (lf 138003542139091) (lf 138003542139091)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 837761897184313384) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126003273486450842) (lf 1004418179181199434) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564942032) (lf 120954064437284) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3383707)) (node (node (lf 1269911) (lf 9150512896649229615148) (lf 1269911) (lf 1269911)) (node (lf 14027399305) (lf 8117396129536604045320) (lf 14027399305) (lf 14027399305)) (node (lf 16980599003) (lf 12348588088) (lf 16980599003) (lf 16980599003)) (lf 7600959357463881646096))) (node (node (node (lf 79791760605869320014209030) (lf 116553870311448) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103365704237196) (lf 1135009369001164858) (lf 103365704237196) (lf 103365704237196)) (node (lf 1008921229322158224) (lf 81368424153108) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3359007) (lf 114356994801744) (lf 3359007) (lf 3359007))) (node (node (lf 79724190736521) (lf 954848888547278876) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 1004400582834143244) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 936842186350477348) (lf 68725987057755) (lf 68725987057755)) (lf 3424597)) (node (node (lf 14698127515) (lf 954855487496159272) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 950367) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181262891) (lf 936839989206581286) (lf 7181262891) (lf 7181262891)) (lf 6198808649475800924176)) (node (node (lf 6509830161) (lf 102259682132020) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921869) (lf 7674755336560062316552) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754468946140) (lf 115461069619256) (lf 140754468946140) (lf 140754468946140)) (lf 8265069165716397735952))) (node (node (node (lf 5033271307) (lf 1117015860944044056) (lf 5033271307) (lf 5033271307)) (node (lf 925737) (lf 113257214492748) (lf 925737) (lf 925737)) (node (lf 51132995625029) (lf 7674647256766074994708) (lf 51132995625029) (lf 51132995625029)) (lf 3244331)) (node (node (lf 10134659219) (lf 1008892085954936860) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 122609640030244) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718491165) (lf 936849882931986468) (lf 68725718491165) (lf 68725718491165)) (lf 3473761)) (node (node (lf 85837127663781805736230924) (lf 900814488306352172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 7453151213295266594824) (lf 680003) (lf 680003)) (node (lf 8255332403) (lf 93466273873962) (lf 8255332403) (lf 8255332403)) (lf 9150341744470226436112)) (node (node (lf 56628540153895) (lf 7516815412) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625468941) (lf 891789696731217932) (lf 59929625468941) (lf 59929625468941)) (node (lf 2105583) (lf 8117504244514963456060) (lf 2105583) (lf 2105583)) (lf 1134992876326060056))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 92364077334552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 113257214492724) (lf 11342766215) (lf 11342766215)) (node (lf 100948774286038799349235726) (lf 747674508521160716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023663) (lf 990895279363031100) (lf 2023663) (lf 2023663))) (node (node (lf 11476770955) (lf 756690502795198492) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 1117009263874179148) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 828743699860488212) (lf 64327135158293) (lf 64327135158293)) (lf 3309875)) (node (node (lf 14161207443) (lf 7379472340983537303592) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 1004411579695415334) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766869) (lf 936852081955274788) (lf 139103053766869) (lf 139103053766869)) (lf 3228003)) (node (node (lf 121508719730843) (lf 1116987273641361452) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953832472922519257092) (lf 801715503818375176) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68727329169461) (lf 828760195219259442) (lf 68727329169461) (lf 68727329169461)) (lf 774698305845559312))) (node (node (node (lf 4630683653) (lf 1008900880973791256) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 1135043453861691444) (lf 12416524425) (lf 12416524425)) (node (lf 53331750412361) (lf 7674692288364302270476) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 990907372917112900) (lf 3162371) (lf 3162371))) (node (node (lf 86321394720901) (lf 7822194192156302082076) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 8265096221399022469198) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 81371108769812) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3440961)) (node (node (lf 954848892909928580) (lf 92366493351976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 12617244732) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778319) (lf 13556596772) (lf 778319) (lf 778319)) (lf 3506553)) (node (node (lf 8117414157133615890572) (lf 9150485875051465343020) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117661570228358) (lf 765686711228645384) (lf 117661570228358) (lf 117661570228358)) (node (lf 1693423836756623416) (lf 97864320385074) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 981863889644191760))) (node (node (node (lf 13355835527) (lf 100063074762776) (lf 13355835527) (lf 13355835527)) (node (lf 4094009381) (lf 954865381221695546) (lf 4094009381) (lf 4094009381)) (node (lf 101553901350691461298487368) (lf 8117504218126684389388) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3326229) (lf 936859780415881290) (lf 3326229) (lf 3326229))) (node (node (lf 13892706443) (lf 837755297698627612) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 630578720997998600) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 9932996628) (lf 138003407855819) (lf 138003407855819)) (lf 3293515)) (node (node (lf 10330428900450345598984) (lf 900812291967615016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 13959422032) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 7674692302657953431590) (lf 876647) (lf 876647)) (lf 702640708586242064)) (node (node (lf 1826959) (lf 981879284283686956) (lf 1826959) (lf 1826959)) (node (lf 99739700883462732043010058) (lf 8117414143935113560072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727732019261) (lf 7674737348549831868472) (lf 68727732019261) (lf 68727732019261)) (lf 9150485859658302554128))) (node (node (node (lf 92918464454789) (lf 136347495530520) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040386703) (lf 927851481917931592) (lf 16040386703) (lf 16040386703)) (node (lf 102158438002440724053245970) (lf 81371108507668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3178789) (lf 14764834908) (lf 3178789) (lf 3178789))) (node (node (lf 114909770817677) (lf 1116978477548535836) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107986675685179542) (lf 76973062479884) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398229021) (lf 97861098684452) (lf 51133398229021) (lf 51133398229021)) (lf 3359067)) (node (node (lf 14698373275) (lf 9298122875837170237480) (lf 14698373275) (lf 14698373275)) (node (lf 139100905906333) (lf 6789032397843495747592) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314407980) (lf 828755797172748330) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 7822122127965194256400)) (node (node (lf 123156108116112) (lf 1135009369000722484) (lf 123156108116112) (lf 123156108116112)) (node (lf 51132458688525) (lf 936823496532164616) (lf 51132458688525) (lf 51132458688525)) (node (lf 1056891) (lf 990893080339775544) (lf 1056891) (lf 1056891)) (lf 1116971880479064080)))) (node (node (node (node (lf 1138823) (lf 92366493253656) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1008922871206674484) (lf 1384489) (lf 1384489)) (node (lf 131405666967755) (lf 801717706734059532) (lf 131405666967755) (lf 131405666967755)) (node (lf 8658067569) (lf 936857579513495620) (lf 8658067569) (lf 8658067569))) (node (node (lf 13624369291) (lf 7822176177757792567324) (lf 13624369291) (lf 13624369291)) (node (lf 102266796662930) (lf 117655261069388) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327135043605) (lf 101165002326036) (lf 64327135043605) (lf 64327135043605)) (lf 3408183)) (node (node (lf 1220629) (lf 7895981175048344272936) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 1004418177033715754) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890928797) (lf 103361878130724) (lf 123709890928797) (lf 123709890928797)) (lf 3285391)) (node (node (lf 103914654638221) (lf 8043600165833586163756) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834058006599) (lf 936823494652755976) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147507) (lf 8117414167024857743410) (lf 8121147507) (lf 8121147507)) (lf 8043555114444149587984))) (node (node (node (lf 10000375941) (lf 100059182432280) (lf 10000375941) (lf 10000375941)) (node (lf 10994736873683535806474) (lf 900819988549009462) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412305) (lf 9395798028) (lf 53331750412305) (lf 53331750412305)) (node (lf 3318163) (lf 950340) (lf 3318163) (lf 3318163))) (node (node (lf 6346382602072256233604) (lf 774704905331245084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538930286613) (lf 1117005965339525198) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 7674755343157132083220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 5838675991) (lf 7822239234749645635624) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 909835982755938374) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 990906273405468708) (lf 1827023) (lf 1827023)) (lf 3375485)) (node (node (lf 221199) (lf 981879282807177260) (lf 221199) (lf 221199)) (node (lf 44535120453641) (lf 801715507710803976) (lf 44535120453641) (lf 44535120453641)) (node (lf 140754200477880) (lf 103366441533496) (lf 140754200477880) (lf 140754200477880)) (lf 1134986279256490000))) (node (node (node (lf 7305658333200028598407) (lf 1116994970222805016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 102262098198586) (lf 7315234829) (lf 7315234829)) (node (lf 114912858284177) (lf 9396191244) (lf 114912858284177) (lf 114912858284177)) (node (lf 3490073) (lf 111058459918410) (lf 3490073) (lf 3490073))) (node (node (lf 1140973581) (lf 9150422815860589019164) (lf 1140973581) (lf 1140973581)) (node (lf 11437512781245968695318) (lf 945830694914506760) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8191345281055680184474) (lf 828753594659684388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440975)) (node (node (lf 1946378251) (lf 1008898681950797864) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 14966997074) (lf 68723570860061) (lf 68723570860061)) (node (lf 2040009) (lf 936839987327434790) (lf 2040009) (lf 2040009)) (lf 819734300642705424)) (node (node (lf 2214830097) (lf 1116987273641852972) (lf 2214830097) (lf 2214830097)) (node (lf 14631420107) (lf 936823494653018120) (lf 14631420107) (lf 14631420107)) (node (lf 114852675792889672658419772) (lf 111063023042616) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963849490866470928))) (node (node (node (lf 900799099506311300) (lf 1117005965339246616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15973269646) (lf 1008916275210747976) (lf 15973269646) (lf 15973269646)) (node (lf 120410953375891) (lf 7674593213570546450452) (lf 120410953375891) (lf 120410953375891)) (lf 3309861)) (node (node (lf 936828446616682632) (lf 8265096193911231774748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 1004411578487455764) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555767837) (lf 990889780730806308) (lf 53332555767837) (lf 53332555767837)) (lf 3539291)) (node (node (lf 18143888187405) (lf 1008898683024703528) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135011022429847708) (lf 630578721870413832) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584211023) (lf 93465736675370) (lf 7584211023) (lf 7584211023)) (lf 7379454313390888255504)) (node (node (lf 417827) (lf 1117002666804314164) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 6567707499954620760076) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 990895278289092668) (lf 1007735) (lf 1007735)) (lf 85765396856856)))) (node (node (node (node (lf 1089541) (lf 819749693805658136) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 117655261069364) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125297806) (lf 7453313345080875483148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8658034785) (lf 13556596804) (lf 8658034785) (lf 8658034785))) (node (node (lf 42333143932939) (lf 756690506821730332) (lf 42333143932939) (lf 42333143932939)) (node (lf 102266796662930) (lf 119854284357708) (lf 102266796662930) (lf 102266796662930)) (node (lf 14295908500) (lf 7674692292762348781588) (lf 14295908500) (lf 14295908500)) (lf 3359035)) (node (node (lf 46732801187861) (lf 9150359772062875484200) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475176) (lf 1004413779524010034) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 557092) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3506545)) (node (node (lf 121506572181645) (lf 837764096207568940) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 747672309497905160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986667575) (lf 97864320057394) (lf 7986667575) (lf 7986667575)) (lf 9297933711458680799248))) (node (node (node (lf 4764803079) (lf 116553870114840) (lf 4764803079) (lf 4764803079)) (node (lf 102815948431499) (lf 1008906378532192310) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388905489) (lf 7674737324360576057356) (lf 44535388905489) (lf 44535388905489)) (node (lf 3211529) (lf 7674755370644922777670) (lf 3211529) (lf 3211529))) (node (node (lf 774704907278172292) (lf 900805692213329948) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 1008922872280514644) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 114359142055956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260741)) (node (node (lf 12282159239) (lf 837761894768394280) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 14966898758) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095471648) (lf 884772) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506557)) (node (node (lf 1319063) (lf 1135001672419475500) (lf 1319063) (lf 1319063)) (node (lf 14027399367) (lf 7453313342881852227592) (lf 14027399367) (lf 14027399367)) (node (lf 8389615707) (lf 909828284765208632) (lf 8389615707) (lf 8389615707)) (lf 837748700628860944))) (node (node (node (lf 79790579942186610048679940) (lf 109958679560216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103365704237196) (lf 954865383100809274) (lf 103365704237196) (lf 103365704237196)) (node (lf 1008921229322158224) (lf 801722100888141844) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3473693) (lf 13959594064) (lf 3473693) (lf 3473693))) (node (node (lf 5435957261) (lf 7822320292945868685340) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669491) (lf 74774039224328) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 91266713174052) (lf 1810525) (lf 1810525)) (lf 3162451)) (node (node (lf 10537361555) (lf 8265069178910537269288) (lf 10537361555) (lf 10537361555)) (node (lf 4094009373) (lf 14967079004) (lf 4094009373) (lf 4094009373)) (node (lf 16644636840) (lf 891803992932794406) (lf 16644636840) (lf 16644636840)) (lf 79172353589264)) (node (node (lf 270361) (lf 100063074762804) (lf 270361) (lf 270361)) (node (lf 119860593516682) (lf 7674737322161552801800) (lf 119860593516682) (lf 119860593516682)) (node (lf 114852675792886373586534460) (lf 114361557975096) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1116971880478769168))) (node (node (node (lf 1138699) (lf 1117010363385823256) (lf 1138699) (lf 1138699)) (node (lf 925741) (lf 963883575726948428) (lf 925741) (lf 925741)) (node (lf 119860996235410) (lf 801722102096216084) (lf 119860996235410) (lf 119860996235410)) (lf 3309863)) (node (node (lf 3422724115) (lf 8265123215508996046876) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 122606955348004) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556749) (lf 101159633616932) (lf 68725718556749) (lf 68725718556749)) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 1134999473396514856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 6567707497755597504520) (lf 565315) (lf 565315)) (node (lf 13577380161132323242064) (lf 891806192492920874) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 8043537100045640073232)) (node (node (lf 10773132750418740527108) (lf 117653516156980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 59929625468997) (lf 666609717912698892) (lf 59929625468997) (lf 59929625468997)) (node (lf 14093889000144529899614) (lf 8117477222917199183932) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 1008892084880637976)))) (node (node (node (node (lf 1409392645) (lf 927836086473162776) (lf 1409392645) (lf 1409392645)) (node (lf 3825541129) (lf 123152819290164) (lf 3825541129) (lf 3825541129)) (node (lf 44535523156041) (lf 828739304498331660) (lf 44535523156041) (lf 44535523156041)) (node (lf 1056865) (lf 13959299140) (lf 1056865) (lf 1056865))) (node (node (lf 81000834017453136398098436) (lf 6715389547731715719196) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864371) (lf 1135030259721961548) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248573974) (lf 936830091722784788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522875)) (node (node (lf 117108525670533) (lf 900812289283096616) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584825526706189451290) (lf 846777891391242296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 13288128548) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 7822320301741961707564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117661570236615) (lf 747672312719130632) (lf 117661570236615) (lf 117661570236615)) (node (lf 2039929) (lf 936846586813218866) (lf 2039929) (lf 2039929)) (lf 79169937899536))) (node (node (node (lf 10134560903) (lf 138546787024920) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 954863184077553718) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192777) (lf 8117477196528920117260) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326221) (lf 13288439878) (lf 3326221) (lf 3326221))) (node (node (lf 9731956871) (lf 1116978477548339228) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 8265123247394833252438) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439131) (lf 115458653700116) (lf 121510733439131) (lf 121510733439131)) (lf 3293511)) (node (node (lf 31337759285257) (lf 9150422822457658785832) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003273486385306) (lf 13556768842) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1013431976714698912) (lf 7785512996) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408255)) (node (node (lf 1269903) (lf 954857686519414828) (lf 1269903) (lf 1269903)) (node (lf 114362699792520) (lf 828737105475076104) (lf 114362699792520) (lf 114362699792520)) (node (lf 16980598971) (lf 990893079265837112) (lf 16980598971) (lf 16980598971)) (lf 7896107262643771342864))) (node (node (node (lf 79791760605869320014209028) (lf 117653516156952) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12617883788) (lf 927851479636213832) (lf 12617883788) (lf 12617883788)) (node (lf 123159329702032) (lf 891794094777729044) (lf 123159329702032) (lf 123159329702032)) (node (lf 3408159) (lf 120960372670546) (lf 3408159) (lf 3408159))) (node (node (lf 114908697059469) (lf 963856087936237596) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418983) (lf 1004406080392364044) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 11408850980) (lf 53332555816989) (lf 53332555816989)) (lf 3359063)) (node (node (lf 12550627475) (lf 9150539916047970631720) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1826932) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129722712141) (lf 936839989743452198) (lf 62129722712141) (lf 62129722712141)) (lf 6346382602065745772560)) (node (node (lf 794657) (lf 954865381221548084) (lf 794657) (lf 794657)) (node (lf 51132458688581) (lf 111059801817096) (lf 51132458688581) (lf 51132458688581)) (node (lf 140754468946108) (lf 945857084602859576) (lf 140754468946108) (lf 140754468946108)) (lf 927820695592353808))) (node (node (node (lf 2885804043) (lf 136347495825432) (lf 2885804043) (lf 2885804043)) (node (lf 7583637521) (lf 1135020364117164108) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045651) (lf 97866467393556) (lf 64327672045651) (lf 64327672045651)) (lf 3309867)) (node (node (lf 10403094675) (lf 9298167905236374257692) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 778276) (lf 3825639465) (lf 3825639465)) (node (lf 105181121531399715726983244) (lf 12348489764) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3490145)) (node (node (lf 86322065875085) (lf 94563100688428) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 81372987424776) (lf 46734412161093) (lf 46734412161093)) (node (lf 7718199347) (lf 6936804531906789441586) (lf 7718199347) (lf 7718199347)) (lf 9297915697060171284496)) (node (node (lf 10846928731713944436742) (lf 136347495530548) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 100344237589254090412032012) (lf 909804095509135372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2105567) (lf 936852083834486844) (lf 2105567) (lf 2105567)) (lf 774711497837576216))))))
set_option maxRecDepth 524288 in
private def p26521 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cd613480c9018201b232fc65f03653cce01383888dc71c0437146918e4a1a42798c23306711c762c483890d721c72797c0f71e313cb6322871c84cf182c13381c89e5701341d34f298192031400a438986ee0e22793c5210c3e14d276fc50d0a8132fe21c8ede925724ac2438483194524ae65f848f1c491bd637a880505ea24aa37ac3090de93c960e8834702a205da713c4871c4d3c8e0e9870302ee196e357865a8a73148429c4f218df61c8e39287229ccb0c2c18682f71005310e1f083fb188538ce6658e33090a399278fc5fb0c02177278cc377004e046477d8388926b24d478c4f1d82b202940ce4f1b821a11d249ac30905ea24d278cc84905e6204278bc10308ed3c56008806c9e270a5c00a823902c60cfa52cc04104190cee119833a851307bc14448f391e60d1c52c4f11820611d2420c5bf06791bd617988408c731bd431c4f0f8b7e0cfa786c15b03453c2e048823a9e13144422f4f078c1a160c2e84f0583c202ac078438586ee0e1261fcc3f1e0a30c41f08c509e0b30fc78283df18653c161f28c3f988230fc1fb8c2a9e07035c06c8b669e033a0c78082f5061a2762780ce83107a0bdc4174eff952e2a8c26e8a9a87cf0f9c1f18e308d731bd435c46458dea191277ec30f0b113bee35d86478d42191a77cc11702ed3bde06080f09deb184c1ba45e5815602942f2804500293bce1bb83ed070d3bc636c86669ddf079405c4eed8b5616b430546858e561a12669c21b042e334a775c10d08f13ba631786b29dcf00741c34ee5808e032c1d34c459c3e0fec6224ee381120f42770c52d1d2600540ab81c89dbf111421687ca9dbb1be4329c7330ca502e606080f2816b02d400580b8987702241e94c2d9876388c6168e14987730ec1f183e1189130ee72383fb18752f765e78be707c22f7276dc153097130b61f483e11859105e29780cb082d3b6604483d49daf142c1b385e29dab3b5471183f918913b561fb83fd18593b466ae83fb1811311e6238e5907f63882077c0c101dd3b1e35586ff8e021bfa75ac02f1d2e00526f0c5bb02aa0c8a6e7c5290a1e15020d3c10d052506960d281b5034d3596155848f01ee046a1ccc54d00760e62386c2130d8b362433dc0590c6f19a4317c72d0c6d08c667f8dbd03d200a4118862d1da207da316c6c519fd18ae15d825103ed18a60178120846319bc31786b90c5208c46d746298cde18bc35c866d0c5a1c6c335862b0e1a36f41bb8cff005237946f185cd04a218a41c5856b1d6a15646e746299bca36f46f18cff07c219ec1fb8dcf1bc23ad41ea8d65097615e46ee42319b7a378c1188c1b1d8e0f841fb83ed1b9e37846eb819b0cf636f46f18231183618a45dd802b1da703940584ec79b7a378c1188c1b06ee33fc0148de51d5e0e2c647847b005e065476381268c5336f41bb8cff0052379431483ad076237246eb840d07a53b466de8de30462306c67f8de5057e0aec1548c8f1b5e3614080802f032a0482767cebb0cd53b3636f873d0c913ad624784890906323c6f08ddd02063ad2314c3890912120c31483d49d6b11ec2418eb487730ee41d14ecb810208ba764c1e90042094c0fb4ec786ee3abc1c58c8f0906040c6ee4ec58ab609142b44ec3815e05fc0c481c89d8300fc01e80091d723afe19681c89d7b1ad475dc71f0e193ae60c780e3015d359615d85cd0b151b161258de28cf70f841fd8dcf0112306a314cde109763772118ccff04a600846f281e906ee0fec3628eb91d5607dc6c28c8f0576040414a8daf063a0ca46b2807b0ab608c433d86290d621c2c1c585870ad51b161fd83770cce19bc314862f0d8a1ae41c58eaf08f612242418c8f1bc237740818477096212ec6e7807d0ab20f2a75cc1ef19fe379412982a903ed3ade2ce813b05c93ad66ee84bb08ed3ace362872b0d613ac6007800b00dd07ce01181ed048607ca757c027091e0e2a756c48701f2046a755c2bf03ed3aa62ce813b0955190e38786429d4f04bc2c981470b4e1c9e32787010e4d3a960dc81b704de181c1734ea3825a165416885a70d1a1cf439041298b7a1342091c129001a048a03ac087015d01ce03a800900e5151629485449d43088c74fc2d91d3b01241064e9b9d2e048274cc09107a53a5e07f80fd0391105e2b884169ce714bc2b8841a8bcb05fc0c480a5039203f473945e38bc617e42f24e73816200540bf81891ce519e629784168c6718cc33c46bf8dea1afa74ac72b0d891af631486bc8d931c5436446d98e5619ea363c62d0db119fe363867e8ceb1cb433a46c78c5e1b1a339c72b0ce519f638f867c9d2704d409c80149d2304dc09980149d1f01341064e8d8d2e1cf43974e8b82020a4a744c06100ce0052743c5fd1d0b08d41364e8386060bb418088489d0334dc1278c029cff39fc6e983fb1b6d39fe1f483e31b8139f61fd8de89b1307a40f94299853239f473f8d0f0536364214ccd8905620a641568cf29cff0a7c15a8ce49cfb39f46c4cd89054a0aec6714d899a0a0a846c44e7d99ea35fc1548db49ceb39d45328e791cf7298422287ba9cf310fc2148a7a9ceb39d454d87d50882298a73ace751cef29bc21d87c49ceb10cc21b841f0fb9299621a843908462992739c049039139c62ff85f902ce1342737c02f024d312e6258c4d07f2399a625c3fb07ee312a736c1df06e9) (q (ReplayFast.packedGroup 6 0xcfc1038fbf82be3e1a7dec0c11446288430d80eb1f1e01ac7368455068e15c47bf89e49f77029c7704fb984563e6e0a88f9a9f6f055c0ac80149ccb1eb426b84db1cc93e6e1a78f9a9f6b04b40a34fb382ae04740d04f398a723ce40a44fb1825a0b427d0c15b1f413ebe11989e49ccb39940d14fad840a09aa7d5c2331efa06fc7874fa982a20d1c0bc4fa78df61b0c1d94fa589ea18441ca4fa3846617e42fe833f037e3df27d0c2331efa3e7e301833e9f3b05447cdc5b906493de60d3833c9eb3077c30f85389d47174c50ec71b0d491eb64ff8ea31ef2078c2948a231eb20d0c7cd87ad0c3a09dc4c3836706c202ac0608a2713ca03ac2b085b9107a3e3c02881d71dea1a9c352864d0e36174c26b84e5143a05740e4819f0256043c0a04f9b8502288a7ccc0bb035e3d727bcca231d4628847c58f9906ce3de27ccca271442288c4ff84f105021eb40ef861b1eb20d0c1ca82770e06261c3568f8f1de93e5e29c8f39028d3e562a08f9382a2135c2818179143a194437384b89d47288c7518f7984ee261a7bac23b04d13d3633886ba9e87140c2a044b98b760f0c25c4ea386863dec45f8f4d14423de431181e51eb23a8c2a184d71dde3e3c0288f4310793a8e7bd8f4d14423de431181e51d463dd27c7c0c11f1d3dd67a68a211ef6114450489ff117e3de431181e506c6279441e8f750a813e3e1758f011f1e081403382289f230dd477381469f1f0bac780820504d209bc11a86071f1b3a441734f7582a214342818a13143a044c1e185bb1e4a3dd425c4f4d94463d347c5c43913fd3d367bd8a231ef20d8c4f288bf1e9a18740a881d11eb20d0c1ca86f70e061a5c3568e6d01820bac780820504d209bc1158607063e0a141714f7b9ef6288a7bccf7906e13e262e084d49ef33de45114f878152028c00a4f79917e289c7bc8a2113fe13d430881d31eb20d0c21c8561072a1be4381871b0d5a174c2dc89e51dea0a043d68233018209a47c2c2051e013e0e01780b09f0302fc0794f7994463de42fe837106da3dec7bfc0c11efb08cc1364f7994460dc47bc8f3d1ef53de651388bf06da3de47bdc2810f593de64ff85291eb20d0c0f2845308a228247bb8a1d02ce1704060823304da072413483410c0e012410281a7020a0e8c253813c9eef158430784fd02a616dc1e185d31ec212e27bac6e70ca11ce62e9865b8cb61ce27b9c41d087a108c21a87ad141227bc03581e51ee3030c0794f6f82aa16ec1924f6d82aa12e27b5c0c11e093ae675c83949ed3078c2a24f6782ba134a7b2c56f08113d8e2db84b89ec31a8439b4f5f822605da7aec325045609b27adc1d307293d66511827d12513d5e3558f558dfe14e27a9c0c104d93d462888ede9e9f3b1c1ca4ed58c3e3b527a6c4f313fd3d2e0bc8edd07293d262de84d29e8f189c3584f4583ca15027a1c1cd0a1a140c5098a1d0226054c0a481771e83194c3254f3f88a63cf60f285449dcf193c3554edf83c6150276dc38f07653b561848e6c9d9715c41364ec384fa288a363c6c70d6d3b062db84b69d73174c755c71b0df13a8e26b85409ccb057450e4d65807a00fc0e44c47801e01b249ac5b70d5d1d0e27a85348e830314134473f8d3e1c0a39ec10d05291cee38d85d68e67025407745e5805e1792398c02f1d851cb60078ec08e1b006c386472b85fa3a8a392ced5188d1c7e2948ede87cf0fa41f347159cca24d2380c3771dcd1bb62ae8eca8d5f148c76d4537804a3aaa233c02b1d710f260138d64845b07b4116422f83da08ba1cac5210a6d08060f58200840707ac10141ff83d607fa145c37b079107d60f481f483e307a40f841f783d207da0f7c1ef05150e1e1bb838687070ddc1c1438b86ee0e2a1bec37d08cd0de61bc8394872f0de41cb446586fa119225ac523096912e629184b88813149c20446618d5e1982356c6af0d591a7e357869e8d2b1abc34a41b38e0206ca32cc7010cb11b2e38086ca8da31c0436846a18e021bb2320c7010c81193e380864e800f1a8400346718d4219c231fc6a10c7d1c4e38a87128dbb1c9436e468b8e4a1a2a370c7250dc11b0e39286c28e371ccc39846e98e661ba236dc7330db51a6639986988d131ccc34447058e7a1c12318c73d0c611b9e39e86e68dbf1cf436f46cd8e7a1b3234bc73d0d2d1a3639e868c8e1f1c3c38d46f38e1e1bca378c71f0de11b5638f86d48d071c7c341463b8e3e18ea369c72d0da51a0639686808ccb1cac33246278e56189a36bc72b0dad17de3a185f68e131cfc2fb47078e8217da382c73b0bed152e383854a8ccb1c142a546638e12152a0d9c6630365198633281b28cbb19840d946318cba06ca003c631000d189e31380068c5707a431544b78a4612da24ec5250939127e292849e880f149c20344058a4e1012205c527081539e621a8e78878f0dec1e343cb86f60f2a1e2c37b078914d629085348a6714842994f2783be3c9a094c52b02513abe1bb8eae9b9f078c6e743b980860ee21ccc3790731106e297841a899b14ac26644198a5e1062257c52d095d12b629684ac895714b42554e87818a3a1a253c52d094d12a629684a88a8314a42a044d58a561352268c52b09a1133e29584ce89a714ac269453f8a5214fa29ec5290a79150e29485429d5314b47544f3b82863ce637d864d8e4a193279bc103024d) (ReplayFast.packedGroup 6 0xca41b45081805240bc1c5507f85d20c52796cf2d0b152a2e296852b15161374549507d8a5a14ac07a80f908f22b8283dc52d0a56040c2394add95c23bac56e507980860e8283bc5c102ce0cfa2b4c5590ad115f62be85b903dd41d602683a4807700ec1014b8784a614da5bbcb7705520aac5b94b7796ee0afc5c3463d8c8618f2839c5bd099901e603c81b280fb01f41f4809aa0e3057426a506980fa1564834506f85a60832836c451074541ae33a8d88a0d30fa4145506785a60a4a257c59d095d419620683a3001e0f4a0fbc02903ed418e010801b16d508de11b816306714186017812720bf004c05b46758cea19a282ec4bb1e2d416e1a7858aa0b318641ba90579332168a82ac013016515ae1f085590ad52666356872880730d6c4cc400783d601fc01c8006a0a7003c059503f805640fa75ec00d002602c22b4c38b1d7a15a2828c1f90451413e1298d889d9f3b3c2b4504d83ea3d341c3504b803a0e247748058a06b1c9c0a1491ba06a246a797c48f1e5d412600480110249411e7ca81f4a08b066c12c504380f6026a820c55d05153d567aa8692a07f01bc81ec00f01613bf62068e988e3312ec76c468780860e921e5c0810aba0f2a322c2f513290be62bd80f705f20a2434386850c8a1c6417dcefd02310be617c82fb02323cb42c449e7868e279a81dc197024540e600981248c7718ec33548b5916a0d24460503782060492336c1f70b121c3c336503585e60bd4400503386aa3bd2382c5b90e0940c634686a2a05f3d346c4502d8b2a0a1c17882cca05716e42e94c8b9916376c15f8cfc9d0b00547948e84a05302640e781788c6f17f42a2421d87f6328a02dc01b043a0ad402d863703e9409e0b385c109a1409631085aea04718942d750218a1e053e3128ede812f025c0a78178a03f16e4191501d86c63c3a80dc59702620b4280cc4f502f1405e097859309393436686821b179140567fa80b68e73220c39c884e9e8305441a78f408e730d3c39c4f419e823e72809c1070029404674984ac9d6b021c75a500f810e02da806c2fd025a1654168500b849e092c5fc4fe9983e092468149c982a20d3c2dc8fe8915722ac4e484df116522ae26e84f511553a0674090098496092462650078b7215bc38244af827612ba802c5b71d7139362c985a29c3330fc1f38e1907f63932083c10b020e0722801ce4b189a0f8c71648fb89e213cc26d88faa00311a424b4c4b989638aa7ffc3bd0aad23d627884f309d623d27fec12d025e28ca7cbc1d91f2d3fee004800f016d3fde0eb8ff69ff3078c287853e9fef0d54309830106e93fd60ad81c89fe7056c19f4fb580a63ed27f8c571019610627e1c1311f853fbe0c58e969fdb3f3c14c4feb8d321a927f4c697064921060ad884089c7054c2718ef89e833d040bc4fc582b63f12511c0c9041609ba32ec5f9144518c601580ae81a311a425540cf82a2073c0688173019e034c32e864d0281034632a86510c9a18c406881409f9315c47e44fe780a6051a7f2c111039a05da7f1c5b70ba53f86300859d1e2213427efc02d00dd3f7609982e09fb709a411c8e909fb335940374fd7851a3ca27eac157023a067a7e9c2871bc13f4614383228bef04c42fb4fcf82020a3a34ac13b095917de2928597050e0b3c34a85f69d73184475c4fcd9e5209ba7e5c56d1f313f26065826e9f87165c1674faf882e3c2c4944f8f802204827c5c16103913dee2fd85fd1d953de608b817c9ee7196c0bc4f418cb21a7239cc1510b721ce40bc4ef7805e02ba76ec1f9045609aa738c20504d609a43038e709d9708141378e7183860b9a511c1671ef239c2510c4691d5127fe119892981963b2a3d6ca230f5a09f44948edd14423dcc4ff4edd9f161eb2755c02d1aca00526f6ce051932123c6f64a279aca01b2509ceab0a6927be0df80f293b3073408981491e8205d241ec65302f11eb67bd87ad13b202ac41e49d993b21eb47bd81e11ded261e0ae8505034522fe08081248f5b1eb441ec98704ee288a3d6ca231ef627fc51388bf13b209f449487ad1442079431185431dde14340358a13024627bc41e837f0226327a3d6cf7b04fa24a430e87ad13fe22fc0e884f3072a3b747e147ad9ef622fc0e889d913fe288c30e8ef703ca288427983950f5a3e3c1a38faf04ad3f1e0f286230a89289e45f8a2706b6289c4ff8a2313b21eb42b08dfe9f1f074438186ad06ea09f47c789289f8319643554f959e9a0e227c9c6031ef93b0e36f86f70a712826105828d002927664ec8a231ef61eb476182771252261c7c988bf03a228227c9c0c103ca14a405580eb04ae08d47a8ce8902ae3a5c0ce4a099ef6288c0608277130e2764761892913fe114450487ad1ea23f0404a88bf144609dc4c3861d03ca0d1c7c98fc7144e188c7ca4fc7868e16e427e85d30cb63f0a7c9ca230f5a15845138f930bc53ef638985769ea309dc4c387ad04bd39963118f5093cb055c0ac8e8893b3288c7bd8a210c3627fc0ef827d04ee24a44c380c113ca22fc0f080ab01d639947c7805100d60e5441e84550df615c4326814704de04b410289d893cb288c13b898704fa24a451081df13fe186c7bd87ad09e60e5437c87030ca61ab47e18f8f1f7a39b40da834706b627945138fc584663c3a7e1c0c10f5a02547d48fc193ca3dfc119860304d2))) (q (q (ReplayFast.packedGroup 6 0x4ac09d88230b261b0268fcb911a2e0eb468f4edb934e0bdc102898a99f315cc67b855304522e2467c81f9230216548ba85a699f32e2411489a7075a15c410383a319f11b061c78edb093e1b7c3605031861a269a806d00d20620dd28c0c571040a081c1d1898b22ff0eb467c517d85ea08144ca517b85ee205a48bc91722f30c34118517384fa242c8b98906a2ef114c777401980322e328bac7210e521a3435682d103560dd2046c32d011a3dd28b9c38f121d45c686189d0a2df45b44e551538c0617f48a9516d83ae3d5a8b5c27d0ffd45a613e8902a2cf0c1c8ac51658332048a8b1c08704d145860dc818f00ea09a28afc11122bb3cec29c515b871e127a8acc2810e95455e13e8900a2ab051c095812d05ce264a8a9c5850b0626fc89f89d0a2a3077c7ab514fa26a420a8a6c98522970c1c4145149861e20a28a3c7ad061a20528a2c6d90dd9450e30481951d3545061408780a0ff070c0754f2781823ef407990c5065206dc83f4ec79e4e3b1c7364f578c3e3d5c736513f8a1a177248bc27d122d44f62b8845aa20f0a043ca50a98c0617f41028263220e17740cd80af06d2004c04290a8a20f098c30186090bfa181c1b5837102b6063c8838266a27731240698be6a27306540908013015d420e7de80c101d60c540db81e121060ba289ac6091f7a03048628087016e063c7fa910d9d220c52883d10d0681336e0cd80b48f2f0a043cb4cd1820e11e204ecd37013a44d41268cf504ee33442a8912699a309341208cdb04c6334410a9106a26b34dc2fe809d0c0634242ef913506e633dc2b889b707f60f845fc8c3b19f544de10282e6a26b17341b98d04914f0454453512b87f644a287bc0c101d5027e1408786813b180c2fe85df1a12093404e89d10b9a34e204ec6030bfa177c68490f7049a34e42e682810f2e0304113809f013a03aa694c5950b4d027e12682810f2e027c88189b71a2e0f846934d199a5234641f28d129a530f841fb8d28813f0304079809d83c222cc1a989888007027c001809ca1ef093487b824d225644c280ac00900964052774c01d1dd144ce1dd9100a26309f448c512f885e26ea896c3bd00e544ae2b091288ed70a0413e876aa25309f44844ee980b23ba43804fbd818209a237ecfbd0df9449e8938303060221fa893c7ad224b0c3441d51238b062a82890c975223f0c34407511d86aa274288dc27712e944663d683011055241648c83491209309661283e118452ffe06081e101e52fee5ff8d1307d22fea5ffc3fb07c22ffa88bc3e31851445604380b2a227065c8305111836a06fc075510f9c6a393c1f18c529fe7180c3048ff3010e02dc059826502b6039c19e8ff505aa443608282929fe70cfc7f98163016d441e30185fd0bbe441a885c02b0165442613889b2a20f2454882c9510aca25da881c40f1875440602183a2a1ff1a140f750f7a1ee27421dcc413077143f60f080eaa1f703dc85e50f992320d6c44250f786aa261287ac9d10692265a879c2d320de0a5e00882968b13121c2c442f9856e0be279cc1d91e7115a61f08568a00b1374802501983a640627dac1d51f69413e010904e970f07a45c34fa186c23e8225cc155097143c630b872a841304dc10450638052418a7e2c3631f89261e0f189869f4b074c7d250ef8c461c7a376c1ed0dd914de0f485369cdb187c73650ed80520e1a875c1b5037e03c2874c55b045d439e25d83d48e5b021c12a803d00821cb47ba46958b3a1a5286ec50921b943962ca82cea1c70d84870c23320ed437e043808304d9437623490db82ba134286cc1e30a7d435e86b83b1075e384286bcbd907562f4286ac6070a5a04e425690d3808e0722868d0d1088210fc21987d4a1a343443f284350fa5434622184371535082610482e69b3702f42178406995b078405f81c898fb31f415382bf1b3d31f665e82a918f931e663c82a9054e32b263ccc79057e366a867c52f01860722866c1d70285432e0e881db03ae1d1a6fbc1df03ae21f26f7cdef07ee0f846fb4def9bde0f946f450c9868a0d1c45d4e5b8122142c1ea4cb9997234bc15f8e5aa18f023c26183d4a12f00a484b50c5810e08ea861c5fd0c0617727c5c52b1f153d760a581bf1eb943060e981769f5307447d450bf87b6100c53e50bd8af60a22761c61703b23b0c80b50bb9dc62d0285cc195010e095477b50b788aa2d2285ac5290a5e116a859c2332039255e211895688af14a42978456a163065477b4ed38056021c76950af92de109c4ac50ad832e145231ac2030ce618d2823c029208d42ae296852f20f142a61498340a14f0c04852c1431dcf3b9c1ba50a38b0a2af2850c01302411c3601a870c8cfb18240e3826c8abb0404090454b83da15742a5867d0dd9416e1a5905a8a2f05ac2e28516a0f7124c83d509f84922c0284ec52d0a5e2c2c7958b369f3b00b41108f2d808201c2383c10105291bae295852f1dc51a7e39187068b1315e47968eac8afb2a7c28988e2800f15ec323837705560f2407b858b0b1207340a9857d03de0a2427484b7069e04b437586ef0d221a7c330900d000e3e7284dcf3b0a6942664fd88b909be27e284bc38b212b3d340fb5093863a0db2848c52b0a5e02441eb508f8a5214ac846c5c50a31422e210842d10c9422642d843910d9421e194836aa10b14b42958eeaa107) (ReplayFast.packedGroup 6 0x1dae3b582bf054e35f48958da68ed7333463882a9218a0ca464046bf8ed615d45e98d530d7e384a4cfc48f212d1dae7078d4f179e1afe01b854d04050c66600876b122a09ec3c942419e563b9413440f587460324134409d86323a041208ccf0d7e0c6404e802b133e039406e80e30aa2089407a8715811a1c54780499f813a333c1208553015d1cb60af8e888e2b348c738424186323a0466786bf063202740158c0101ca037407180f504823ef40468cd7218a3f5c038854f0e290906020827700e240142a7899e81eb00ac3048d0319fa341467b824107da336486280870e5a0c7419480151d6a338c07a8c590af63abc15590ff0d61447e30c8ce8a2370c344ba4ccf8d7e0c6466791ad04513f6602685710745333e35f8319013a0d0c6008fd9075245dc2a7899f199e107413b900504e234ea667c99f1802033466782772009333e6818cf7171233f412083ed19b2098c66782171dd144161808926a15f2564857896ea00b09c488f4fd98d7e45fa7c8c80f05ea24ca4cfc27122351afe18c8e8106321afc1138c01013a26844cf4d239fae43124cfc227133d33a60eb8f9098bf348c62f82ab19d13d5e13b91a08167022405940af9d6200ac0578eb10c1200ac2338fd89a43346c60283e31a5534464078977220a25bc4b581d92009300613b919a933f0304071802b1e5a3482127cd31049e300235fc09d0632458435f8553133e3d5c04e831922c2267c35f85510aa60bac20e83430bfa09dc538861922a229bc0f2854121ee298c0cd8d370aca236453981d12146140c1ba8a6914da34444f6499f8d7e088c2a8899ea3672e4469683b11a2d45261d18009229146c65398a6f11b213d476346bf93420d0c17586bf1eae46a613b91b09eaf347c8c4832d01ce3a0235fceef0ae2030407981cb0d7e46a47ab51b184e2251a7abd0d51ead46be0b383409a77180c2fe896f12a239b430f81df0d561bfc1ca84d709e217744bb4d199a3234ac68d83df1a7542be21089509eaf42bc7ab51a99dde46a413890afa15e251a8b0c319013a09dc13a91af0aa6088c8b087c4a27f15c489f832ca35f0c6413a82770ef646b486ad0d5172145862b88d1f07460cb400491611d0146b61318cdf9a6e090466f4ee9806a3ba28d5c0b322c703148b14b9596ee2e528d4c26319b9403630c81d720191f7e3ef87e508421f5266ecd31048233728d3c2750fbe107c3ea51a586ea468e4cc85a6a27f0e8c0049160a147180c2fe913e9fb7160c851408d837e02341344fd79fae070c7ed4fd78c12181c0e48fd705d1468613a87c4a33f27b450f883b2322281a8cec57108b946660ec8595025a185c8cc4f579eae25ba8cdc27504e21dea8ccc5390df618d632686910e4618d233bc5710c120e9c772800f0ced18d687281430556168a02cc63500b145562b88454865b15c4196514f88a23bba8a4c455016e03ba48bc0c10ae2078422a80f28ae7079422a4319813a15cc18c9149122e01441a186070aa2273c11288290c32075c18683750d4e19348aa5149922a33e44e791490461245e48b82290aa2154c4e789a5229a2e2467b914f0762462467e4917922a0d0c13d8793018233e44e791490aae245c4144cf98bfa181c2d7431999f2089c18c51978c1a160c2d1431999f215cc18c809ca32b1a5418b50c78016003c0384319922a0144175834304f61e4c86389cf0aae18641dd88290632075c75391938d2a270a863c57113760bac2a789a51a6e431c4e5918f83be463a863c0c10ae218242fe81e50a8a150407289b317f63a6486382691d4207228c8c1d7231f109c7ab518d86520ba28c5c6172303076429c5171889e03ca67cc2eb0ae602741a18cf9130a15444e788290c32180c2fe81d706ea1a9c35587230dfe16a48a985831396274429a916f89ae17728a3c205062933e62b9809d122a09ec3c985710636153c4d28d1f231a0e8c1058e8e922f18640eb83750d561bfc48b841d08a645ba48bceef01e6272c0f08535115e135c27a91708ae702742b98cf90c0e245c2a8822519fe451c8c28e7105ce0b8c1948133052933e604e8573068646042a882291f0a33e28c2c30305da265267cc55119f2340a8c0c573122f45fc2a78916a2ff17f430385af0aad453e67b917f1711245e48b916aa2732404180916aa2570ca486246bf8d7e34da86ac21719a902be0c180aea09743bc0914ebf805e44e235fc5751a5919de0258f751d7e09a2196c3a3073e003c06490d51eea0cb413443998cee1afc1cc4d2180e2335e304800f1aca46147de45738ae62ff62a989a18a9e0c6a2b9c09d23022ff411385510446335c2b9897d0446154411386070ae2420c89a80090746347a4cfc6071e4e03ba4bec2eb0686180c2fe860712fa15c484191351e4e029c1b888a108aa17740e885030a1a0dd44d0899f1a231aac32c84e299af088c2a88227041e03343038d1b172634fc66b80351a220eb41d88d211a62104c1d18009229d34464be89a70b0a412a5fed1810ae2462c69b8575220234b4072918f22e62ff48958d10a31f1a54189518ba30634dc2ba8d2d2316347c8c6cfbd018215c430383a3001e012c7ba832905d20c4a8c5d1831a3e46262099187809a0e8a8c2c32d1ee9460e13e8906a3031dac2a98d370aea15c422c8d2ca2eb0a043c246c180a20bdc40f881705ce)) (q (ReplayFast.packedGroup 6 0x362433386d90ce608b42a3820092170da41b5819b21851cc62b887130c0617f42ef87970b060d5470047298c2a0bac2b887130c0618240e581b5036e06e413490c5010e1cc448583b50e524562485c6030bfa181c17491410652177c3cb8583197a0ae470047298b2a04b42d387210e521a3435682cf050a0dd41a1833c8e27110c21487888d5f357c15d82bf1a8e3afc63746a9875a371a1dccd6d1ae60eb45d143b585021e0a02cc0591d02016418c809d076a24544d982190422086c2b880c113760ee4357882908a6272c20e86a9115e07841de90f68d53187c0ef84f30d511abe07881cb03c2079441488af139613cc30f84210d530e5438186ad1daa0d0c1ad86fd13a10ee64dd89a50ae62e744e581e501e20ee4414463b83a20d6c77a43b983ae0ee44d985fd0a82135c31d850f0a02143445789c713a20f0c1ad85b70d5e3bd231dc9b3137e0dfc7088d51071e464c52c43b584fa0ed22b9c0eb0ae603ba1dad13906320164487891301820794078845321ee45ac8c18051225215c4485856d0d5218ec0eb84230c3a0ed2354c1d72306014489485711216108c30e856d12220d0c1dac37519d21a9c35586a903621b0c3688713076a10241f08576922315c448591290c0617f44c383cf12220f0c72585612262144628885e0921f44e4894916b0ae2242c211861d0182181c5bb90f701e201441dc8f97025604bc256890e96ef077c2b8890b084618740f0888509e60e5438186ad16ed1abe35786e98dd21a925cec9bb134a20a4213861f23223ce415c8984970b041c23b463b8c7622125bbc88503be186c5bb863b06e92dde1809156923340bc876463b86a6455a0abc02102ae410a001c0210006055e31d8d8880b3055c138831900b207940ab809d047e092c1238e0316ee12d407284531232251a5bbc27702ad24660a4832d120b2fa433bce2d075a38fa133cd5304ce2e7202cc15704e2016231bcba504c62e7202cc09d02ae016413b8571048e02544ac896f112e077c30f895109e610841ca8d3b0df2194c0bd82b3124d099e1d68d568293098c8c48ba51ade0eb46ba40598632055c0608571013a08fc12582470c0618240f080a1014e052461d8059199e19dc0c1819b0392134c74e827704ce08641088d4284cf25644a8896f0842344202cc0a703c2030406686030c1235a413190c51a923fd40ad8211067a04147898033009600fc6f98917179215341d4801b00b106ae088814083532ddc5c282a71761055e04e81a90436086418c85fd04ce06ac0f286370ae226cc61d815703ca17f44828919132f03942a24919976e0f845da49059bb203945df4677818218240f080a1014e060c1b281c90292348a133c09d0352086c1088319035618dc2b889bb04ce333c4578371136630ec4c286770a0614344e389bf22260f0c08b8cb518da2df41548a5905a631ea33bc31903ca195e2fe854084cf180c2fe85df063218dc0d480c10356079404e821104320254301860913a2099c45781d106b63bd435386ab0d22196488484fd1f5205e44cb81ad02960cf40e4828505aa0b2c4c942678c6e27440d4857113760c6406081ab03ca027410d82110c12028405391091876195c2878505030a26fc4e381c904ce0f0c7498d5b1a8a270c23885cd08c6398a32bc0a703ca17f42a180e50cae3fcc87a46579a1a2f0c1f28bc68c6f09f40d444b583ca18da0d5c09d035208640d5827d1396077c30f857113761bf41a183750d561bfc66b84b4835702740d4821104320c6413e89cb0ae226ec30f81df13a206ac457835b09ea0dd435586ff096b0e5421089b2835715c44dd80c10c3e077c4e8860903c2028405381492212264c21084f1072a1bec38186910d5a406c73689c321ea3a4c7fa41a9812a0c6404e89150ae2242c0d481ab225230ec2118e65110a074466b86fd0686455c86185030a1a3364488890d20c2194432b81530786045c37386c907fe32d424184b483570c6404e891518e206a40f28571121603043018609123206ac44290f90cee0dbc8948c3b0ac23ddc488816709aa134c0e481070a02243423a8139027645ac106916902263ef417a8eb5192119de48a91290ac2380a0d5c91903ca17f42b8890b0182182405080a7029244a48b48561084606ac4828183033607242a18e9d1d26114c8b5867722e60bd46e549058182029c050814922d236cc1769156835707940608373120a37647fa84531d260e7c8b98dca835315c4485861d012a244c0ef81a91c26221466b81ab0df21c0c32986ad0dfa0d0c0bd8e6d0566455a709c0c10c12078405080a702921bf40c183650392348e74e8f748dfb180c2fe85de8353244c48c8571121610b40ef861d0ada44a42b084f10dfa0e520bdc17b035205f266bc6030bfa45ba638c2eb122a025418c861d0ae2242c6388cd70686333c1b8888503a20dd435586ff0cb206ac4898cd9a186428c66c4cd798e2245430e82eb012a0c6404e86030bfa333c44281d106a60dd435586a50cb21c6c8948cd70bbe44c266cc4d71ef2243266bc56109fa175c15f817c999f03040f080a1014e05241894c71a2ae24520d5c42d072a3e9426b90c31231055e20e8544829318247488ff503923dd40ab820b002905160a481ab0289303e0d6817698030aa4607499f857e267a133c6030c1217f43038e9f04cd) (ReplayFast.packedGroup 6 0x3047de8607218a15ac0738631027604dc1d286768c63182430382e90b8f0cc40e4456b9e4e37fa2afc277002d015e2288f3c802f01642a98059002e089c02b454d83ae04441a98ee70289015e02b855f0a9a273a2afc55100b1153602b917910510ee608481c880af005c02c822700ad0ece39d86a4850710a421f89b883e3186c21f8f9680af01642a8805683d30c0417a897a80af02bc02c8017041e02741128057103640c42b88fbd220226740f485c70aea108c1008dc083d303944cd8e9903d1015e02c801700ae08c20f4ce7f183e304c1f08c1680af015c21481e9061a15c44de41e98ae2207a02bd119044a181c18685710d81005e02c855100ae005c4d2809d139e07a44e583b3136507a600b89cf03d202bc0668059041e027414186810cd207c46c4915300522f521d9c2eb0866077c8a886170a721bec39182eb0b520aec4c241e9802e02bc0668059041e027400d8d890cd61a0c1414057802e02bc0668059041e02741148551139e081414189930d020bdc3348d89003600a45da401780ae07a420e80af0ae2030400b857280af02bc0668059041e0274114855103f2015c76d89a70c3a15c4102898b07662ed45df820107f60f845b38c3b176d0ece00d8d890cde18e4395805e82930ecc5f083e316dd015e02b80af21ee06e42b8857280af07a404e8059045246242a880af019a083c8818263040a015c0a48bb5179a2e848c286ed1de207c20a4c26300523624333866f0cd61b6435c8ebb077205243768be087732f7c1f0856b0dda1c4c4da4057841e006c6c486670cde19ac36c86390d723aec1dc855f006e015c2a68db70dda358a2afce0d0dda35aa1dcc20f075a19dc1dc86ed21d23714002854d00ad0ee66b88d7707c215ac35789b487670f845ef41e9815e016404e80ef1dde07a42af82290aa20ee41d945779c760eb470f43b9845207a40668571040e0ee41d18be30aee156c3184577841e006c6c486670cde1b6431c822f000a015c2a686a91b711536186917c8767083c76d8dd91b7208042b883e1187637320f4c1e9085210fc2b889b883d3268c21685711339005e2bb809d00b202bc2af910301ce037c111820f03d218242b88fbd22c6431433a869f0b420ecc5cb8bcd17aa2f2c1bd85590076153433986330cc6199c2bd8d891756005c1948ff2876700a46c486670ce60eca35fc3e107151a7e02c8223015e3ef486291630ae2440c07380df0aa2083c04e860900363624333866f0cd619cc35c8ebb0b421a7c35f803b1aa11afe6a5803503fe0b1c18a469f875a1a7c1f08e388d3f0eb44da838b1c8238e42c0856a8ceb088c7de90c50456458c2b8855f01ce037c10786090cea18dc5e980291b12199c339803b0b422f6a33acfbd218a458c2b880e701be182433b85a1a02a0e8a2bbc059044615444d38615015e033404e86030bfa15dc4cd8561135225f42ef457797d21c346b0455f8446083c2af8eef0ae2458c48b91490aee2f5c5e78b99005241ac01d45778036362433386730d7e0eb471d455f9dde0bac30185fd1346245c450881b22da0d0c1ad85df1351080e0a387270b4500860148021186502be02c85530ae202bc7408202880b30e415a83b5807619d40fa420388b2080a116c13b05cd080e04e8059015e080c2a889cf0f2626944dd842b041e08b41138225220210141da904f0cce19cc8a685a0876b083c61b8c19181200ec8a583b4880b39746ec8d5d1c7a0ad401d83b58cea07c2116c09d00b202bc1018793045a26921d9cb9b00762f621c9c43f0f21080e8048202872300a40fa42038aa615c434f8405041e45d41da91010766089c2a88225220e080c82786670ce60e442af8459013e3b446a743918ae20ed422c809f07f6383a101c571076a45d434f857707260e4436182030ce6199c0f88d8922ce00a460946c388b230222bbc571076a116461b43b3880a15c41da917500a2083c2b682270aa2089488386150aee1c4436183b30e5219cc33381f11b12459c0108c1e8e5315c41da91750d3e157c22c8d5c8e2f0044037455f87260e4410144059d02154c2b8820f22ea0ed48318d890cce1b642028459013e157c6168e9907a601dc062822f077209a2389cba70d5e2e82202c551220e18542b883b522ea1a7c2b685770e2e1b4422c8c4917ce44ec711878707c60eb420246af8b020e2a34fc2810f11151e1d88d6e877315c4131820707460ee21dac713133a10c43c2420180522462057c0590aa6027402c82010d5e1a7c123824b0a8e15c43048221015e0ed473a469f847e092c123857108b215c47ab91a70d3d1abe13b8200815f088430480af076a46746ff469f97ce37fc6bc8263227e18c671183ad1c7908061008059044e151a2e3cdb90b4200a483545a19a82371c01dc54d0075151e01586030c0e02bc0378eb1002200f410382090c623dd40ad829306790ed6015806f1d6200f401f86311eea078c7fa420184021e4c4d2857108b208b62b889bb105210ac0298be2840315c422c91750ae21c4c02c8201045215441029107076a16548a09185191608b401790a88403016404e8223040108b630a86030bfa15b42ef87970b0638045a58e5d0b42171c34f4201a2ea154488387290ae21c4c1078609062a0b1c8a086af0e623afc89f808d18fa0b540e482650772242c18e8fd7002e)))) (q (q (ReplayFast.packedGroup 6 0xf8c653446d88da1352633cc67055633c2640c2a91901358e30c91a488db134c236851c8d8b00dc00d86c48b470c1c2d148f989e6136c47c4d619c5e0aa46c94577a1ae15dc5f14d5f827e32da6adc1e1015603aa65dcf4508a902fe0db907e809f02fc09b804e995f36d464282ab1afd327e6578cbb07c2327a468c34506a60d544684c61836e31823fbc1d703a2077c3fb4b9d825e2e726abc6190c3a29c26a5c35318f605f67e0817c9a9313f42748a949a8f07441a98c7b1f8205ca467c353068a233a466c8cd117a0d1c4f148cd86a60d144664d4581861152042c08501060722023c0470745350e1438fc29a8313cc4a54d3b8fee045c41c49ef836a27ba694d01708c2409a691c103024134460f2871e98bf06dc62f4c71861a31c2686c30d18dd337e746902a8d8313bc3604cdd818601ac8b8465b8b6e13a40a9865a99b313c426e89f8999f13cc7a54ba5825e164c1838ba48b4f164c09790350b4d32d603584548e2316043884c7d8226248a60bd00b1fd12f6e17e8c168c6b04b42ca8634979713bc5e543af8c222f6a02dc66b0cc60ebc02d4c7b83a20d4c1ba453983ba10bc29c4b9b84362e6a3b5c4ed0ed531e608887ac986f075c30c903309ee0d5461b86a50bde1c6c7834bc982220d4c5e44c718b26075c30c835b23463bd25e4c1cd17920dd2637c11303ae0d6c27d8ef517931a9c355864d0cb22f2232dc1770cb63c1a388c12d0b2a1c42636c4f113652f5e308811117ad31860e180f298bf070c0784c3989e626ca61bc30d1fee160c82b4c1783b21b0c7908c1698370d4c3c04c178c2e34a2607c123191d168e30685a2981706f409445a383a6168a604c15106963be25f3c12319312f6e0ec811509da426a5ecc461202d2f5e27a8bca8b470d7c2d14bcf8e7a3aa25e5c1cd0a6a1bec37c864d0ca62f2660781428b4713d42c185a30a6902be0ea80ae97871a9c34582c2977f37e488b8df0976f0c045ce47278e4e43325d8c45300d63bba5d3cde31b7a0fec60d4b9d83ae2e725d2c1150b0a1c425d1c12d03b20bbc8af4ba1840a0c441164b9d82220d4c8524b998956129c09c83a28c8b0c343224b95840a3a9217bc2f71a512dde015807096df460c4d24b67857a34e25a5c3130b5d284e1558cec937b1b0c37d8723133926a68a286b0934f0ef44d384968d3f1a7c40a8821022e1fb24d3c1a70cc516a662e8c6107c2319a10eccc7043a2fd22d2c5a90bd216924cec5930b4d265e1c78e10847f08fc66e498b869216e42c085d084cf077c1a982668b471bec37c87230e36168c4c0c5ef1e0d25f618087ac92330ff4617449f895a127c2534917954a16145004915822a223a11fc24b047d1e263c48cde92230f0c6fa490f8b0e1eb211fcd79047e34c2485c5b90641229e509902a87331c8c38d8398903f0c348b643998b060e6236dc4f706fe04542c386db0285206e34882ce8f1308fc1258d7a8ed70d54763473b8c223e5a398c60d1fee0d542c183b28e530c3418188148dbb268c4ce84211335124635386dd09211b6e24886db0c951c56180835122d91c4e30f81d709e23d3c7fb417b822605ea057c053015d1c4681a85a28d87185c29c46c19e7614ca24ec13b05d104c6098849c8d5f458c7ba46a98d5e1aa445e46af8222044c50846a9822a23c234fc69f114e227234fc11102262602341c45b0cd51a0679183948ceb111433a467789ae05ea33ac42d0f1119ae63e8d3318c60aac675466383522e521ccc5cf0bde168a01dc399007518e613888288c6f09c44c24633836a13422d0c2750ead157e0968ce8815f04bc0578ecd028d151e27a835b1d8d1336286849a893f04d423b40af825e02ba202c12d21c90ed626984cd02c211d2133c4f304cd0cb630f82679e9e39b2057c38f0b26127a04ec61b0a71016e63c8c5e80b3140c26940219eaa406a00bc05b015e0164035809d002e092411f824b048e089c13b802080b701642a9809d00b2005c125823f080a016c1248247015e181c2a385510c72099c13b8a7113da0cb489a802f0ed50cb630185fd1c16177c2c18a7284cf016404e80af002e10142a38fbd049608fc02d82eb018215c4123820f0c12458c862855f0c66039c2d0832d076a099a319ceef10da463c43d45a1979237c41d685a11be5151e125823f0446016e2b8822903f2081c1318d7d0c6e0e8c6b3854700b600dc6ba440580b2154c202456b80520e2a202c0af080a157c04e8017047e092c1238059044e03042b8857304463ef42a880c105d615ac073863314e2075c30c83750d4e1c8c3318d29145d198e86286030c1218c416a89ed037a04dc19e8eb50ed518ce2b580e7083a088c7de90c5010e15440608571041e18242d08267062a18c416a8633026e3ad40d4456b8446154417586030bfa181c77789170ad646c479385de8ad7181c793856b17920ec46f844058abe027400b8249047e092c12380af00b200862b886632202083c1128405004207942fe8996880b15c43319101041e089433580219816307c6298021080919ae33182251f7a15440338061018215c4301860901c6458c8628eb51d12057c0e48105067a1c543b5919e8cc708a42a88263040a359c2a38a2f05ee29c22a3cba50a8e35bc6bc83ad231235d21dac76b005e450a133c2670cee2f4c5ed8029076918e68418c288c67) (q (ReplayFast.packedGroup 6 0x149c29283c70066010c20a83830d621adc35e8e950dae1bcc1bc83c508ca09e45988b2f1672111c0f944ff89263c5a20ac07707da120c20a86b11d2a07cc1e284fe882b0fb48768afe878f10540f9802d078d13fe23d848916aa2d3482e8b3e888f124c82e43c780da154c03741f380ee0fb4293852103e62bb475786b30da615d422342798a46148427f41f380ee0fb42ba857e80ef105458180290946119c84190ed0afe1ac435d8e950ce21af45a8862b00ee2bd413c853680ef149c291802d0206005403b83c7168602240488ae7162207cc107806c8c57149c292803300860de459d446787d6119a251c48309451056066862b0912120c20a83ed21062bfa20ac0cd0a4e148420a846720ae0e1a233c3ef07b2119a315c0cd079a0fbc1f583ed07b2105423384a387121b1c232446796c22b9c5a1871916a1119629185250af2119220ac02916050f36293852108921b541c143b181c6433a0c6c0890029031e59583a90a3e0ec41d590a516b22b4459a8aff2266010c01485cb169a128c1e6838b1d5e11ec2448af11e2e2d540168103097e005406381c9031a3cda1e6c4a30086148c28f85210d621aec74a8671078a18ac59f8b27082a119c578802d0206005404783cd03922a540f2806e88cf147c5c3853715c608f4015808908ce404a2e5c5230a4a120c2bc90a9071513fe2e584fea1531b1c23250a587da2d6284dc083011219e21e2c5270a4615641e250838a4e148487690578daa11222bfc5270a42415a144c57f051141fe30d8394865b077c196506b8b36182a2c6c58d0c0e0b440fc826ea0ab02441ea4c77801a415262ecc5d057e0aa463b4ce7865e08ea62ecc5d0556339a830c0c90419243e2c0890ea0bf095405a4a87951227d42c18a86a0af43b422386d58daa1ad2826c11d023e3ca2590cb210391410e22f8faea083143429e4fe783aa3f9a81ec93704fa293a81ac6210bb90e6e226839b1fe1128e251804b0749017e2cc84ac80bb0bb42fb400180be000402e50318602153280ac625089a14f26bcce2f1af22faa805d07504de15c41cf50098c4a1502802c0151e520104137477d8efa0a044ba4ff3a28226123c5c78b1fd30a0413a89be9eaf3d5c3c2828113493f5e3f38275139d1e2e3f082770f15386635386a30d221a5c70c82ce9f53144c2f145458c4a15127bcca1105021e8a7b0c1af08113cfe2478c92985b065c7b040598b7a01625d0c59b1741101617e84049857189479f422d8b3a08b2420c3651081104e20983a287bb30b41ee83ed07ea0f6c6154c8d991a0c2c7bc4f9787b636da7cac1e50a853de6184886680e3003400880709eeb12fc0b44e1b84e22522620c9ab136210b44d943dd98820f741f78e1a988330cc1ec8c409cf3251c4a284391281377e7ba8e791bbe109c53e4f759cf2377c54d4f19886a25ba6efce790866107c55648eb837a1342378c6f10d69132604784c902d1234e47588d292af00a48264949a15e252421c895691ab0c2c43e48d391aa236421188d2925b201c17a892c9b8704b4360c1d302261b024a4c94f085a25226ddc055028d0c9e1938a62810302048204a75950a2a0c2168a74992707dc0148f94991b201c1868952990f321c649848319192f8607c84851e312f765ee83d907da2f82692cd3107c23492243c487091e12146ef44879b86121c6dd4f2784263c9a7b0c02f09263cda7afc00d20bd3d562bc858a9e9f24f41a38896928725044a38423128529965328a609e9722541a3893a9e7710a44a44f398842299a793c03503e919ee632813f19fd07d600d867b03e93c8e73584831cc11c76013848f0e3931260128b7a849f093c1258c490492093a475c8eb086a10a446d48eb91ca107c4754f2189be2a02789c64522f620aa660c10708e529be3038b99073d29965328a6e994b33042418ca49df3054c26f90c0864f10b452f42438d2e0c9a0abc24302ad3bc611a80a304b5043608684969dcf08cc0ad8361067d39fe2728e7e9dcb08cc1b182589db716dc0a984e9096d35be301815f1ade0d02768c1d703a21fea65ac0c11ed632d46ad473f9f4a1cfc7cd446d82c211b21d9c355076631ea610cbc101a63082766c40f079d3afe8728e19835a0c8a667c5070bb930fe142831e83bb077466743e7987e38641f383fd07f2386a74fc5051dbd39fe309834909723d8481549998b0626647fb4ccf8132333a1d9c4fd076526664cc85a49c9b26648cb4c199832034c5dc4e438e7a12ba720c053028938ee27d8f5e8e8718343a14e3988c23aa2709c5612055337e66f8f9a9c2314147b34dab9b5236cc1f08daa8cb70d7c32d4d4b8222352a0bec1cd02220d7c27e817d1fed383e2128aac9c1b160c30681db060640cc4cc8e4c930326048cb4e0b83363b7a6f9c2b919791b0e0ee86c2937b35bc00a42678c3e099a30bc6171379372e75e86289b8f0e6c34a4dc5821a11da6cfc5030bb9362e6c5830106061d626c5c7ad061a1d326bec02b00dd1da63b4835506b61d823b4c76906a61eba6bdc1b50a8535e61d68e409aef07441a98d629aeb387c72a83e11c8535ce08184949abf2f8c6af8dd69ae3002481e48a789ea229a6b7c609020a0ee2396c1630e5935b60f280c308a203c26b5c61d06e935a630c83749acf367c1508d3299e3341c6c582a91c010b2e09682ca89ab) (ReplayFast.packedGroup 6 0x39860cb90d89c871e4c89789ca9a27344c68d83d91a55344e1f683db1a25384e7e483d29bef09f413d87d49b9b0f846e64d4b8c4a3da2423c84705ea352a3abc27b0ead1d263a48281101d375e2358d97826a233a6c8c36d04bd35ee0148d7a9aff287c21d87aa9af740bc1c44d6d83ca03c26a5c2ed1075335e13d89268fcf1df413e827b0fcd32567eb8277220d321e3f0827b12b9320e7e48e9898eb16642ce8316988b180c135484793ae0c044234c33998e123c7354c0987de008c1c34b858b3e0c6a5b2c51d0a322d8e25d849696c311b428c4b399bae0fb46f14aeda1be02da4dec25f010e0962139c95721da09cc84a4987818209ba467c5990955027621f8fa7013922d63128056893b167424e487f95da3caa43cc1c901d201ca260c4c107a921de20691868823415449483d08117022c20883d090df0834022826c90b30fec6c9484f881a0e8a424c2a905760afc63a47fb8ff60a9c15c8d908ff7326c1508c828eb30814137473982a20d3c0bc472f9c863ada38fc27d05021dfa288c8d11169049e0b58126864321fc619887f0a220304137832104fa09dc408882b040a3dfc424884f04be1eb418a8f01052202ac4678565850e35fa190c511018209bc190887f04fa20441028849068609b4115861d04ee20ac7bf8367109e1eb478087fb050e31ec0a88feb063d0c8639787390ff60784060871f10fa219c190841d086603cc7b58859105601ac13888108643219c441871f10fa2d8c4378df70c220e543ac832d0dee1be42b286970e3620ac28880c104da08ac7bf884f0b720c842e8829f0f5921be2888359069220ac7bf884e8eb31c7c43e8df711060304288826f04da0cb475c85b9109e08cc41582711f0a204239cc87f11060d6c38f887d09ea1444060826d0456184413b882b1efe321c427857519bd1c7e38f872f8eb20a0443f471f8a52220c28880c103ca09b4115887f0e5e09f413b881110563dfc11a8867109e0d2438f80ab1ea2356a397c8830c260d0c28880c104da08ac13781e504fa09dc408882b040e08147bf823504aa2124433884f1ada43dc2dc886f00ce15bc38f8ee10f5a017443b471f91061fec59c8f9b1d1a2b1a288c87f1866144439788830e3e0d9c00b471f802e21e476887fb16ca21f4397888310ce1eb40f285110bfa0d8c42787390e3e21d243cced10ff6194432986970d4a2e1239cc4f918111cbe43f872f04fa2042397c7390ff63b44397473990fe2d9443e857110de005c43385610c0617f4773884f1d3e3112397c87f0ae221bc00b88670ac21714060861d0a220d0c30184fd1eee21e4397809504aa30ec39c82690832059c1a08205034d1cbe288834310fe15c44378b6510fa005c4338f7710f20794060860321ee018403381610e5e213c11983411de226f2397c16b0b8a424c288c87f0ae221bc30e85111106005c4c387fb1da20d6c5b0886709fa3ddc43c90e1109e1ce481580950e5e1a5c7dc825696c321fc2888b611105261e2b8886f10fe2d9443e85111106005c3018ee7109e2d8443382810eb202ac4c38c459cfe21e2288cb6510fa180c2fe851116ca21f42b8886f0ff6335c281850d10f20f3c4338875078631143d68123022e325266bc6030bfa1782622c3530f592d962988b651889321e11582330e7e213a628c22b0641311600b887f0ae221f462287fb050209f43ac8cb5102131162b8886f10fe10b430d81d3072a1bdc38186970d5a2e12619c2810eb12e1600b887f0c0e1eb413e83531ad63a0c40882eb040a39c4171822b04660a144278b7182a20c7a5b2c87d19ae220c5b1c4f110cd2d862b0886696a3126c8738496968704ec2ce8eb705d22cee102831a9673220c27e87fa966307840d0486b966221ec431842310d52cc68459088965f06f419e4b278bde0c8a0eec43b03b92b1e3078e12869b0d345634a8781962e12243c487190d245e543890f122d0fce1f9897d10cd0fce181830d10690a261f983f1186503ee07d8288959f0fb45674b1198ba365c1538ca8960731141fa83ed185d2bd6184887e95db3aa47474ae786060d542c182c2877304cc1dc8ad78b360b92393c619025e1c9c4ce4ad59d9e413a567c72507de0fac6284acd998e38b42428e608c7b237454484f51505046631e8118959710e44dc43998c260c0c77a86a707321a92564c80f112e04444934ac785e20a1c2ca85b9158e1c848cb4ac78d1a1a5c75f48418196461a380c84102b63c340d0802f117d129e2cc84a68de7078405581a28dab2d945b882a916c514f631185030a7905860b28160831b00ac0c646c79ee61742315c1e50a7d172e2e88a1d1ad115fe0888a0e8a6f0c046a545218ef210f44b7416182c20052233c00b21411196751837488933f041ba44478c46410220cc1671f11105631185031af60162061c0c308310f3604783d4878f030c78241f38c4a14f2063c6230a7901de28290d880672cac5ae80c700660f1c35886bb03e63a54338807715ae2b2c1f683c50052172c5668acf09761c6427f8ac7170e2b2203bc6b30da6149c290801d094601dc1f680d908910f1e1e3801d0e02128c7798466878f2b5c56580291de507ce35b86f303e62b5c56a83ed091209e20f9c1f3070712245aa41f383e60fb406c83cc83e7007425180779606119c06c908280672d74063807707da))) (q (q (ReplayFast.packedGroup 6 0x27ec842833d149a13845408a9e89c30d14294852b152a05542dd852d151a182428f8863025e075c7fb86ab0d4606cc34b8f98867b0d7430281c1067a0d8c1b0906889bf03cc3e841c5838e07140dd81c116410d7626f810f1f2a14a42958a811dfe13844db861f20ae28647ca8a8b025e14bc1ae8a7f085a1c521aec1d906ba429a270c52904ee26c226ccf950a5214ac26c8a95153e13845414a8189ae18142ff85dc89b32a0427684d915312a0654484dd150126be0978fc089bf3e5426b81bb038226bc0cf84df114609dc47244df89ae07040dd89af033e14ac7ca908309be2bcc82e8f20a1072bcc26b81c1037626bc0cf8f950a52238c790811110c541a67ca85290a562d3c54f8a9509d2238a5a7cb5b11d2137447049af95e63e545a789aea0af21a426e886096b7137c27a8a9894333e54294852b143228025a7d08516b62c0482b8b1b054e2c024d7c9af0a5614bc85d49af969e3e5429584b3152e09dc4d7505d8222218282bc24b12fd3c867ca85290a5642624dbc9af09ba26da46ec8dd09de3c8246ec8e109b223727cad0571f2a2d0282bc3df1659414e00490529f2b14ac2978ee316b60ff45724a878a5e2a1a2e8c58709f617424ccc307133132062818f9498cf319c15f8c80988f002c623504f8056289a1d9c3030b0615841d94fe38c2613f404c8536890b13c4196437d81f212141be4cd99fc604d42544a1999b227ec2728a1898e70afc63950418b3216ba817c12f214d38260a98e089d8313a47604739839e13f439c404b8096434a7adc61b1eb540ae7db819e99cb343c1558ce4a02710e41334c0b88d203442838c0a9d83054c76086e98dd218ea806c417230d3f8e34a82929a4f15a46934fab8b7a177a7b0c4e50ade3d827a3c60f0ac23f8a726c5010a8206dc0684df7860639348194a1d85fe099a2eac35b0c7628742ea46df8d4e1a8c34886970dbd190e131825b002d0bee15b870f0c860bea6a6c57b1bed333e1f483fb1a9918461bb8c0900463d1a0e9c1d30c2124d6272893498870d8c7d542a386860a8a567c41d159d2e7630a899c968f16f466748a78c322e7231ac0291b11148e0438c42806700cc5a340078a46001a1d9c6130765184630888a685e30bc431a4a659bbe29925cec30d173938ee0e68e3a8a6f075c29b4d77860635da61bc307186d2f261808bc897af0d7c5eb498b8c26262a801c30d223d1d0e0e687429fd70bd480642f78c320bda120c92904813db6183919887d70fac6f84e0989d23f926c7c5b909ca0f0c7b64b279c12342c1548d8e8dbf2c9c16745d783ca43ba2eac5d70bce1752205c38f0d9a1b7c20585f522b53f5e08981151171320e6418fbc9c3b15c41e94a59844a296217cc02705f102260cb80891f05283e50784450f451e1e22284390f0d381e1aa88e89bef0aa43364def8d22350a679cc87050209f43ba47579bee33ca3a4c7490ead310e12a8ce68263165c09842e78b360b9a29ac6110a6930d68878c431c3a0fa461a44639bde37e46f883df1c0d04c623181309f8307648ae430f83c202ac87b4305860a0c3c3d6475981821d627dcc22b050a242a7b0c6d10d42108c1e18f611ec53e9e186863a9037206c34d4f89892e146a77cc6591df13e161ad8fe51f823fda49ac3c312693dde2cd85ae9ebb07440a981769e5716dc30985d09e1b166c8114ee18382182a10ac219042a3352746c59b05c52ce61d5840318123acc83442b985760ae466444cb967236f2263c4cb098d30f68018c3d1c2e0fa46174e738a3210641b64d859b0a0aa46f24c3d87c230f272fcd091c8b086c5e24c3d87f630f25cdd0d504222e6a5efcbd117be0f845f44d218c0217e42d7492b925638bc66484851cc5212630085de8ff721243fd4ba9854e2ea25fdc3e11c891ce604c873893cf08cc12b49079cbe38ac2418e6891a3032c7394879857633b2343cf2b129d18e67478fc88c6f0d242dc8f5c8a9b2fec69044cb86b61442263c51111a2279a1eac4fb11c5093e6ed8d33055a380204ec3bb2156010c2ab91331e1a1a1c7e480cb0ae2296409d90c7013a3df45bb807104be0a541728eed0956093c43c8679098e0f52127c4cb02d20d9c2e1409d877601cc1dd85570d0e44cc7e48a591e1a032c4948571218e08ec09d90ab00860e3445a8b77049e027413e838d0776155c34391331f92296478680cb125215c4863823b008642ac45a8b770276093c04e81e10c72153474689ca8a9b014431b830504e2187c2a688ae813b07840288907013a203c493896f112e187c818424fa19e0b7419b8eed05c9027602881cb01d2093c04e8912849f3a3421f824e99e73b844a84907a352241a151c2a305761fea151c2a318d20a9462b42a385460af46794f739f920e8a7b4c2331b213d46309903099bf0d3c66f4f2b911a151c4aa4f179c3e395c2478cb68d03074c26f868091db136c27984eb11d93ae627a81d31d713c362cc86868a8b07942a24f058e3e25da3b9c43d08461dca770c2810ee13b4618c8ecf802e261a66bcecf19ad1d2613e874899af335c3d54c7f999231941548c7e9d9f09f4140876c9d7f0ad41568e048fd309ec3f445c786da095a16ec2dd0b8d1fe635487f9022e20ea3abc757101d3abe13e892281e33edc0f081c901e202847484ea38b364092746c27104ee25ba73fc41710fd) (ReplayFast.packedGroup 6 0x143054081800a072203dc1d1068e11247924079800a334203ac00502fe3a6a02ec00500960e8a011c8fb169d001e072912c800b2c0429780d5000a001c8998b2d01da0fbc01181c500ba2bbc1d583870d7619c412481f680bb2cb4076800707de071402e9097213e001a02ecb2d01da001c1f78023038a084c1c386bb0ce23b2402e8b5720f63c8c5964007800e2b9423d800500ba2d5c294852b215a2bca003c00701da2cb406a852f226601d41d58b3680eb14bc06a913300ba2d5c580807920f62cb4014802b038a182482383890d621a1403a8b3304222c1c0208a59058e03ec03d8b1480eb1bac03a8b4080f704042b5407581da2cb41ec8b0100520e2420186b30da60714649823d00f218240e3826d01aa01745ab8197005603b459681c500ea0334139844a80f30014579400795b62ba4596802900ba2d5c0028ad920f62b8407681c50a5214ac1f6838b212e1adc128870f15be066450c8aea800b2d7c0768b2d00f200141f683d90722001c29c4079965a084c013848f07121adc38786bb0c8e06ea002c00509be001e5968213004e123c1c486b70e1e1aec32386b10d0a07d406a8051038a14a4296852b0af6201407b82f9079207bc38e858b20b6073430680071d4e074c55f4005965a084c013848f07121ac474a852f01aa44cc296852b00f201ec00281ed0ab6026c04086eb15b90206076841d0a5a14ac29c808106ba100c302409b965a084c013848f07121adc38786b10d0a07d41bb81c50af6201407b90bd0e3a162c332860d03fa1caa002c079165a084c013848f07121adc38786bb0c8e1ac434281c500ba00142bd880501ee0f240f7858b039a3d02002c07b165a084c013848f07121adc38786b11d2a1af429780d5226603b40e2809b212214e42ac811b0b16152459b8403051600141cb411b80f601e45968213091e071402e8b570b9a29fc19e816b033641f408d407b965a084c013848f07121adc38786bb0c8e1ac436b81f501aa01440e280f90af23ab47aa8be105f60df438e81cd0b923a9a03ccb2d0426009c24783890d7619c45c3807b048a01e40f585c902de05b20f5cb2d0426009c24783890d6e1c3c0e284dd0b1505b629780d5226603b45968af7212214e459c8afa80f307ac5968213004e123c1c486b70e1e1aec32386b10d0a07d407681c50a3e15ec40280f7217a0f2416481ef0b1607340fd816d1f36184403c869c82df2cb41098027091e0e2435d86470d621b5c35b81f501aa01440e280f90af23ab45f0837d0e3a0bec0b78ea6848b01ec5968213004e123c1c486b70e1e1aec32386b10d0a14bc06a913301da07140dd8b3716720e1452c82c721f614e4848809b8e2a2c3a03dcb2d0426009c24783890d6a3aec35d863f03ea01ec762824504fe026a1c8cb2d01da0fbc1f686eb15d10e165849091160907d60fa8b0084272cb407680d50a5a14bc10941f581da2cb406a852d0a5e07d4109c3a9075641e459b41f5838a2cb41c8866f0d72009c0768ef31812255c57483d90dd62d12076c0d501da0ef45a441bb965a123c013810f038a01745ab85290a5611847568f55092e145a076c5290a5e42da06ac0ed03762cb45a4867d15a62c040e283bf071a42741098f2712ae035454a8ae4837742d4066867d15a62c040e28f27213a00dc0dd40ed8cfa2b4c58081c5070a2cdc01b80ed08ae03340ddc21b03e903b6294852f169239d45a4867d070a2cdc0e381bb01da2cb454a852b0a5e3b8c2598a5e952b14ac29783d921751a060a9868094ff2c948428b12943342347aa467d87520e1433e8b368e2b4214586433d80ba423c5ab41c594322c6c54a8af3020229fc02e8b5703322a645698b01038a459453c862908f62cb438a89b7166e2c2c33e821306792a6653f8a1900ba2d5c54a8b1b15e604040cc85fe952b2d7c15f8b009517094c1fd8200867b0cf46bd4a7f96be29fc5944a81808226da53fc2bb160126de111906e838b26dc0e24a7980123e3a50ccb0105522d7a3a7c2ed0e9d26de5af82b5160120161558f2e8e2b14b429783a68de70bfc18088048cfb2b4c1d68b2c8c0b3bac59945ff805a04822b5d0df00290e16296852f073d046e013811b1df60e1226ec5790af6137457e45398a5a14ac58b8eeb1679137e296852b163a3bac5a944dda10a2be226cc3911e9a15aa259c40316810d7658b8b1908062c5219ed09f15c907060eb902e80bb181402e85ff09ae178402e833d06ba3e5426b81bb038214ac2978b4f1516286437981a1021e415c0ec812f0966050c32686a70df63fdc7ac8a7f085e1f6202ec33d06ba3e540e381bb0a5614bc1a189b706ce2a2c0ef861f00ba29e426c83750d561bfc82b812f19d2454429c8051083a137a26cc35d136e0d9c259ca190a563e5419e830120ad01761ae89b706ce3e5429585291dfe0d744db836106ce3e5419e84dd14a616ec2978a7f0c3e286454584d909ae15bc02e8a3d0c12071c0dd81c104da288c12a819f1faa047c742433d8cfa26dc2948f9513f61c545268345067a14ac54a84d70376070429781a3164a3b8c259467d936e14a47ca8715149a27ec1ae867d0a520d9c54f83450a562a540aa85bb04560c9434b88630d463fda4dbc4d70c0a17fc2ee9068896712cc591471586ba18140e08ee70466407483444e183ae218a19ec5291f2a)) (q (ReplayFast.packedGroup 6 0x73432d4b0d82a23f92585c2bb054a33ba492c92506020bfc406492590720c244924b01861220ca46ace9105c91ace46a8b008c4f189c3588388890312043598e2896132ee410d8cfc8d0f32343434b0784b60ca412f4b059d32096a4afc95f061a202246ac30911a92c064b8830d10192bf667e8d7b1b71247e379891e95f7147428c84bf092d0e461c891512006218a2e5c60d0b952be61b1873d092d2bde181830110e9219e14381510dbd0eae1d5886695e72ae447f84f711dd2bbe67a821b17652bae1f08dd095d336cc6d683ed1b511cee39d8d5c8d731ae44aa48ed91da20224f0c2f31085251618482f31089222e0af873e84cf247c44582671289232e46590c906a62782465d0c911952ae627c84fd15712b960e8846495bf0d242324a83953e238c6378a8288cb184c23245158bc63eac28a48f59d2612aa342ce330d0a389c0fe45318a6223d456f4ae1820e11da56fc63d09da13bc47447298e52446256ed0510e5525f6186897c95b703a40708080931301044f78244913b22744c4439986aa0e62047c08f07a12b6605080a700292b4e10d8acd97ba2f420ddc37103760daa565cbbb043633fa55fc35b22a100e61a38038913b0d6c44e4a9d905a0d6c3f648b386aa0d4c4594a999bfe309c1fd8dea94ff0fb41fa8c2291830d441ac88c089b7136c2798892879b028405383cc926313c453f43cd9d220054040810905d105860b083cc925f203417a893091db0bd449748dd91da2372275ca99111a13ac4474a9989de35024b4c96909ce225253fc4fd1129283e17f830b0f5923ee09790028ff3035408384968e77353c1f08d588b9b0f4c1ee4529984a0fa473e4517893a461c34a451190020c0c408444986ae14421d5c86910960d34421439190ce2a7439d8aa484ef038c53f42478a2e0e4415a8cbc827f070c750826e816f08f409f80b7063104fe2a88e81047a091c05b801721be42c41d58449027e088c1378fc904d606e40e180c9048e148c05b823d04ee1fe41db85291d3231dc05a8cdb1c223b7c2fd84ad016e08f42e68d188ff302dc123823d19b614fa13bc0b7047a0e8c47d8f56827f02dc09f82768c5b1fe450f43ab8aa602dc31682231f92117473a83aa88930894224462d9d0208f400b80b70c5a112411444a18942026a05bce81047a091c50780b70636005c7a9852301ed2a5604086059d220c4a138c0631f0102de0608a0f047a091c54a80c1141e08f405b80e71ff61e240b7860504620e5c13840b7847a02dc015900f047f005c7a940b7941e3bbc05b89291c3608fa05bc23d141e021c05b802f048e08f411d832906fa09c254ac1e10142060c0538387048a14e253fc0dd01aa3a22513c6251e8928660818628942708947674a0f8aa208f400b89870c5b08141118f010c59092e1ef8e4a827f012c125813e920b098c11448fb9a3e092c482480599f2261a3fdc0a11f751fe643d811111f91e6674980808ecf17048d7465b8222196a3aac6a90ff221ca3a3c73f010a05a2308c5d90c211cfe07380df01011c7676187a88a5f003c2974715900e223408889208e1f341467182ab18b11bae6e7845a8daf3f2422d45a19a06168464846d38c420722225cf5f0c5109c6138844a8d8f098417446b9911a1cfc49b46b785b6026a35ac1a719b11ace24581fc8d0b07f42478e328a5f0024297437d98fe0df45098d388cfb1d3417a87988cf7123c627466f8fae1d4c7f587b28ccb0454323c587199118fe08384748c23176c04d44d589aa32ca305cbf117ee0f845f94609891e12347154449889209aa2f2ccbf0bc91816663824b18c9179621d87de8b9b092c24d878b08e62b322e4c6250a8516861538d868b1730cc716457b9076285c7618a1e896707140c58181096515e6065845a8ab315645e2413f97d204fc6f1456b9d320f72294c2750a51159674c8c3c84ef09dc2d0413f827e331a2acc13f1931152631085de8a7308347db8e91010114be008900488af089422b452d837e06e40d0424d832206140404247848e0934684452b92561e2a294c2770fa9147e5078a108a2f0e4463144df9252116a26ecb3b0629091e12582471c0512ce09e808088af01045bb444b84ee249a08cc1191c011126015911488270adc687424d849a34da201c10100290f260a985b70d8d0ee61dc83c90e9a045c3a343c9822604543b043b98eaa1e8c0888766875739541258d2c872f0acc15b8d3887230acc15b8d32870f005c1374105820a02021c2c5991731046615f8c9680fb0afc702401f803e046403e437d98fe0d7615f833d854e368a17dc2f5061a28ea0e3c1c71ff50be621f8f5885bb0c4473841bb83c206ea164c7fb19ca316a145c2ef0ac909fe08a83010c3e0d4c5e541638472058c7cf826c84e70ca439e42518c463d0a124c4a1097a12fc04d80050825091602480450101084e2118aca83fb07f41098cc309123282109c47d08fe32a20fecca5199506ae0e88301035507ee15f8f3e83ef038c06e80750101012e33d8b90800b001402541f5800a289a0f7c005209d07b600282dc81e3001407841eb800a0ee20e9c0051981021600280848393001483541c7800a32b20e2c0051fdd06ee0028ff482df001475a4107800a041a0b6c0051d55046e0028d6481f700142f240f7800a3bb2076c0051d3503560028e968137) (ReplayFast.packedGroup 6 0x3922496c00f00223dd4002491f801e05a4122482f857636b2401c30110050a6e14d82b51b450bce17f830905e620ba476ce8f1d3a017a402c21917211bd611880b70de91f6e75f8d09056234e2392ccff1b5e0aec6f24701820a0a5237acb5b05fe2cf2342c43d08721ea2305c8ef068e2952265c34506aa294a1f7c3ef1be112fe1ad8ae4891b0aec6f941198232341a213c73d01e10fd65418862876b13dc4c542898e4a2b3c1444317887a383a144c2891c620fd461842c9884610f43ed42a39ac2345a10ace35055236520fbcc53180230120fac423154d07be21c8423140906f678d80e88323045c08a87f2813b027445c835b1401061632681aa821b0d2452b40f185460b2204ec3531c0d01c60de87008083064c0c38080800f02740208b77007e01cc01581f7000d01b62198f1880c710cc50f40439396109c4dd400780c60274020807301ca1514020807300c602745bb8043007e017c071811b01ca00ac796807100da001c1738231125a0434078821506fe3e44497843f1c3d043624d84bf092d01b6031809d00822ddc01f807301ca00ac796800705ce251437a84ca800f018c00385ad008201cc04e8b77008600fc02f80ab01c6046c0158f2d218e2cec7de83171906180c12a8b0f0bbe2bec24d83b480c7155c020c09d00560104071806d091a0274015804101c601b459283bb03de06dc02f81910c150106003809d0082043403180d5020a041c3fc8684821b0274015806d021a0eec0f7809d005601b401f805f03ea2c940c28d7102ba2f720c2c09d0056061218bc09d005608cc79a41ef813a00ac18b80e300da07bc246c1891ae107be04e831701c62c940f7848d0c1711d4305448d813a00ac0718007091a0eec59b9010862f0274003848d0056010418b80d500c6043400a431783de02740208007062e018c08281070d0b24ac1be891e862f02740f7804107760c5c31f860b925633ca18bc695062e182a246c0a3188d07be04e802b03de038c036810d013a00ac071806d0323126c0c88d7083df0274003802b00821fe4031806d03ea07bc0bf8d7083df0274015800700821fe4031818580da126c0c28d7080c7018c7c340f185d60b9c4764007800e3b42020c1bf01ba07ba003c09d000e00ac0208a5900da0304078801715d912060c78183010107f60828fdc83db10844dd410d9ae200ac0bf818903e9027604e802d021a0ef47968fff00e217fc092902114f503a634281fd091a1202070c27d1051027604e8c23100a302204ecc231696043460480e901c2027434a83bd00e211d44958a8119f2261c136891f06fa07b414a4a81813a1a5423a892b123e0df454082d5184a0a543188fbc984b0b4c4c34b4b984e30240868c2508a601c46118625164616645a54c2798120434612845300e2027434a8b2290070bb44014c25984a431c04e810d1812038422a857108aa2d4420d4c25877a0432611cfff02193026896810c8c171d2466b851119e6045464744d58c1613541f483fb1939301e7b4825a96af0bfc5ab4bf781aa04925adc815061224025abc30910692d4e0a98f848213375c4fb41058212041225fc4bf08f12c16282814e821b02740868b5316b5043604e810d1fe22c125a9cb5716a52fce41b83091245214e42989e90222235a5b1cb63093529862178a6097e339e44a8843f129d2c16582867e828b04440a24be99e762542217ccbf0faa10bc53e4bcb979610f421187a097971eac2128a068a43148421d84390ef50c9e6ef8326968327cc4fe842d13f52cf618087fe96030a9415d8cea941f287c2108a06923f3abc50846f3923e1bcc5804511941e25f42884b398da60c4a1eec1c9041905b6119836c821b0f745e58c5f17d20274875867f167a3dac12d825f04660db4086812316823f5c6558bf51962331c65b8b3919450436778825f021a20142cd8ea305d205b42a785d91f3a126a402ca59062620120b6c59b0da6190c174410d821a2be4016816d0ab92fa618d83dd17c30fcc118410d820204325eeccf308e624aa5e5c3dd0ead2f165838294977709cc24b4bb993fa1e7c22289fa970f354c6678c0696bf10d420f89588a3b1474800851896a7005c5a98f5296b70c645abc25b16a73fc42b54b378c0e2cda5a7c62508b518e631c8ff08a37146c77584969693020413082e695eb44841858af4968b3a647a94b41929609f45424b3d90ca09f44034b3ba18e01c48024a7b9f921152530c7d314f610c454d49e193661e1c4d84327864e298223ec47d1cc525164a0827d14c523b64a288ec82db07840b6492d93c224b259bcc47164a4012599c27d15352cb64a88771088a253a594c8e51536151c5514b25801a3c52591c49b092e140423c4b218c0e0ba233fc0b7225226ca1e5c6ed0cfe0f2a380c1b7033917461af85d08c1b183438048b386a222ca58ec4f316b52b562728f468e4f0c343934163818a058a388c62319010196034806500291c0617e87108a970d943804305860a446a129c25315a90dee1bd854a9637201c1808920830b06440c281ee95732ae427b88fe963314c455c88ee92bf283c4af4b03960638b462683ef1ca92c5e58b83ed1b992c5e6e983d91bb12c567158e2f091a328a284c4970936142423c4247848e322a589c4d91c3d1ae635c894e961f2ddc03881690235278618489e08cb7))))) (q (q (q (ReplayFast.packedGroup 6 0x23164a0835311892e1e5c3854d0e1a05225f8cd251a290fa630c89750c3625c20a4c14907d101b60368bf08a9316fc2a44bed9dc20cdc8624bd398ce369c69f82a71999136626c8d0687e3013400a43eb87e20faa5dfc3310e0122ce1d088d086af22cc1ab4b6f874a15da44ec0b716dd092e1fb824a86af0d5c44e44c3920209f44c2408f8986023a5d7c4c70a512e4e2948c3505761532294c529177d2d065e980ee941f2ebc5c982a917d907be5a081ef141d24ee03d893a981b393c69582a91b39300e6d08e69055234d2036c06d1cf12f4e6a280ea938b3e1c05f421384aa02fa0f6cc41042607b44e548ab915627125e6c4e715812e5e7c380ea971b1dc43bd85610efd2dae0ca8dca94ff17bc2e543ef94fe0fba47accd3171a08445cb43ef87de30a21f4cbd3179a0fa45b5446b802611ac47a46b58d2a1ad25f5c387062923061028fc886af0d5c46048ff98ee23fa267c3d3099d2c260c08120957345444c14a4b94c20c043a9498b93160db2502cc4f181a0aa46014973940a2c22498ce65024523fe01781248eef1ddc140896a8ea72194140875281b7075406d48f7877a08a239ac5b90b6e292a0acc93112e6226a011c1590046238c47f84e511ed1b2661d8bea87eb18f42988ab907e9100620085d30d921cd24b9c4f312e52c7648b8db495d723e447e4299855a1c1c14c41c7838e414a572cfed05590c9e6ef8326831b35c40c64159963a05624e6ce9915d51d1e74c8ae4879b07841e643c981ce1d1a0dac4e9079101d60da8074938b27344e284e911591e5e3cb89d093730ab474582988ceb390c33a8791086226e2619cfb70345047608f811d002930c61a983511159027e04f89b2985f22bc140875e93c3005c13547878f0e278260fc7910502272a59bc07d15f91e1e59b878708761e4a59bc791087a272a57ec0b71fe520be102822c870f08141c34413840a09a2158cafd166e376a157ca0106922772156c2bd055a0abc2098c5a855f0ac41578c68849f20bc12782b1056a341a20dc3b7083520be127882f19f92d9e22d8317048d0ab615982ad056a326a250c49309412a7e60f87d6857b37946d782bd191d0416082828e80fb01f415c8b6718c905666a48a9e81270564049407d993201f46844c278fb20a045514c258ec213cc3d44b2788c23b02164c2c909911fa68688b268e3f1c7c3f489769847081c7424c1f85022a8207dc11d01f511fe7298e5708fe394260ec227000d0cae195836c82373f7c0c5818102351c5e00687168e8308d474442039f921d02034c595025a080a032c06900ca300611a8c008e831d0470e4b13962634b25a5cb4b1a59136626c8dea983308847e4418d9d7a0632035c06b000d304e1108006975b2eb46c983ad1b3130463118f4498131c1c24e4479892a301423c40f5925203d21d0d00b0192032c1d040f5a30e03d25d5cbd505522eaa164c2c90fc210945544acf83721502561c189159d2a7e54f84e7158530166b9849a8e3b1e9438e874c98033ca41344bf583f243c2593cb271cee10f421c87c297d73a6412b447188e224aa284c7f90a112f768658d6897b7079487b4bb99f92261c22c47419d321d023b7c76f04f609f43e248d1925241544684b8f8f760a045314b7f8c3a2f225bbc281143d29960788cd69007047c4014a6193fa0a043cf432794ca0c9c21c8f3893e30a0451749eb815a00524edc62901fb372c07e80ff0e7d25064ed8347116d22264948fbd08b5099e73c8267128117961a288888a8f27c44f58547116d0c5e53085e5062d08de11b8b0a833b06e40ce4b5b9e5209b23efc4bd024a3a4408082e88fbb1e7414089ec8847418c6a64317862e1f7421187de969735ec70f48c5868a2312593d0d11cf6298a58cc439119925a626d896890f332ec22c477590f233c227fc7750502257225ec00b2071128627f84bd09423c42086c10d15790cd604083350e012c2e74882e8960316f42384907802241ba3e6c7cd09f613e44aa47cd913613dc4464685920e11f623e84890d0911f623e8e2e82bb0574267463d963218f2264ca8505021f32150c2a1164d042e08584c890f32c046b342a1961634f41508da4854b2d2c5ad82a510f12d6e6d182a11a712d2e7028d8d0552342259ec10505251a1623f8e24891b1a145dc4119891a0462342c6851afd12362468d33057a318a59dc7ad130625ec5ed8814923b24741a3888687b70fb41ed8de8966f36e42418dd487ab14c41ea8a9e965b2ecc0698c108ffb0d5c3fe487590ea0c0c41b474f8e9e19f2592c7ed05ea227a3fec3590ff92c5e6f58df507c237fa587cb7f091e2faa33dc67b17e92a9e5e880d3185d1e560cb8f828e971d2c3ca879117b61e0a43ecaa7060221f252cca59161e0fe41fd8de6961f307c1fb8c1c95db16fc1b44aeba0ee0f3a572cf0f20ee023a553c7ad061a20e243ec30310f92a065538a8107ee2baa567c11d02fe001400a4aa79b82379c1ef8dd2950702b40528f8c950336fc1f28db694b337046df83fd1825295674682f285cf0b9c1794a058432087c5c7498b8ece1462401c11d1d090bce1798802923f2c5c6e08f971b7108066de820119fd246e008891e9007200c48d476f8ede0a044a347dba30e262a392c7db0e4914862908b2c900b2b2c402821f159526ee7818c18931708b41cf492f87c2) (q (ReplayFast.packedGroup 6 0x462a1fec15100f60ff46a34ac381fa39ba225c3ed089511ae006846a89db188c57d442189da108254ec02f15851fee0f087fa8ffb1ff454e42af89960aba212c43d084a299a128c1e504a12c4e0f28b098a02402257dc5bd1b3d14d626b832c8843076429a435784be0d5a0fac421087207d2254c04f06250a0e2d780dd009d027e05b809e80870a0c02143a3874612a257bc46708052ae630e8613154500fe07b86f4807b35f481f803d007e0932022cd71008a01241264a99837e06e40cf4a7b9e262ae252fc1c305ca418252ac60321b60f5a509c1970bc5269658582e9015202fa4d1c31119ad255e35a8f1a81e70304079492f89ae3cac4b5491982b63a2c19c491587423fc2483c0ff161122c603588af809e0c6a456cb19114122a64548915110d22a60888c7c87df0fbc54c48a588d2140481347e584fa1f9219dcf930675228e3108514914322844638345117122861a3835313b9227e00b8fcc9117123c7994885844a001a257c73d095e0a4243ac24504190d3e2dc834f1d71213e4978e668e3b21d457b830d0f590f1e20e8327078e1fa22c4c1e101562d02153cc891b060a9c67d457b8af60d9c2f18589032e02ac7d48e6500fa123478b8f788af7213c1b385e30b12065c05280ad015615444248fa9083a3c241db901100fa39943d68f79125611842bd82810e3919e606e8d5a8837106c33c485581ba0c3a424c5fb1091213e427836704b1213e2c483670bc6065c76b8fa90156399482a884f0aae2154435c45b076e234242accf3082e0c5c78b484f8a9e117c3f48f1719e516261b3825e893f37946de8ddd0b12323a238c49f08e11bc667d83e11a050e2e378838a8fdb11ec23a86848f77241c8334589804e16223afc1a7204e0a42371cbcf09391ade35583748a7f116429f46af828e1fb2327c3110c67166c76546318e061ab47fb4147828e221413e88ae828f18c42a888b1028e22b47ac86fb0e4618cc17b889e8c67005c3ac8c2e8c63051c3184615825e3f9a0a3cc2f115e051c13e88848b2f04bc6dd414783ae1854454812f002e2ec44c38205114207e444f8b250b2e406c34986e30c9e456c0a388a500a2453a30ac6af0c2a22c4319875f116a0ea42cc8ecf230e017c75090228d5f2284457828104fa1d7c5d888848c2b22bc30a8017050209f43af8885130e07e4102872b113d18ce14088ae8c6322b44518439115d18ae00380ee81e7001c07945df832e276a03ac0df00ea1cfa2e9ce65209515f61db83a28927124c81b454d861221aa2a3cb571635138652a851081bb001c2a880dc83bf077c270444580d60c9a113c007044a3f22071cdbd210233fa06ec007044a11140358a7b01ba001c113823081bb001c1128fc90a8e001c1128227000e01842be825b01ba038c2a6825a8afb15f42b583f28afb001c03080dd01c615367c381fd1e01151e5098006888b001c11284451d9d0fe61fc8c4a888b151c2228007044e0394228825b1d3230f45f045478aa2001a26cc2f50602274a25ac6130ba50f967118e1507ca3882225c3f717f511160038225096a261a218c3ed07c238da1fcc3f9123238b21fcc3f907ee31321fac3b7109d0e962d68556873f14042348e4d0a82180431942d781360b5c148433194c61eec2188a5e85ab26943c28445134508de8a889ca838f3f242b886b68233281460183f90545013e2a8804e817306544ed404f817231041118ecf009e048c23380b904460bac08c825f0686096c11e847b01de107410780cd130e3f2470982330bfa180c22a836d0bba0ea42e28957038e15346bd8b86838f135c8a888550af904665ed80b98232013c0e38553009e02ac017855d044629e4091823d02323184107831508f60ba424e85fb0c0e3cf405c41c797fe112a08cc04f005e037c07389db00ea0204050910c81872e445df899a81730e945b780c3064e2d2a027c551009e2dfc111825f1d9d013e2a98223041e013c05c811913de31840e38fc9064e0e8c05b857718b104660278c5e8173088c7e482d5009e08dc5bf820f064e30ec08c80b8846f028c5bf80a9062a3a4412c822301be039c57d873f16420cdc19885df0bf608da05ccf171aea2c4a027c2231d9e07945bf822304b20c5405c80a301523a448a781e501be013a16acb7f073e178c111820f05aa27bc598862b06ae37b47e483271876046423184d885ab039c06f839f16fe088c18a83f51f7a0b544c38603165e18c21fac0df0d5d0e7e5bf85e301560bac1cf8eef093601f41fa854700c6394a1cfc22314f6039c06f8b7f04b202a40518223229e0c54748804f8e7e2c8444583311f0e12741cf804e96431c04590898696ff154c5bf4957819a255a5bfcb7f01de088c5ed8a7a98bf088c53d4b7f96fe316e1118ece96ff088c12a8fbc92af30f44ab486387ca385a42aca9b16fe218a21fc85708722152031c43f086a018a21fc9fb087e27f262ccf1716952efe4d2843913452e4662c8bbe92af2e444ab8d511e4e2f425c8cd1719aa3ba45c84c59886610d44e54bbf936210fc4d942d585aa2efc0404c5388a641b25e6c6030a463d4a575c8b308a923e657588f91799142624d824d1d26142257dc0a301560c547488afb0e7d311e5b190549883078487b4c35a1c2131a614c329020910865548421156d25062df86230bbd05262a6821b0291) (ReplayFast.packedGroup 6 0x310c45042579932372c12f40fb813e095c1d582130c0e03ec34d802d055903ee525875300e20f1c0888257013e0a041a98a39096a2c7c0968dcb019e279c5274071813e095c1d58753042619dc14080fb0c0e180c7738a4f00e228e4148828a80e3081489b8a830d3600b403840fb8ea60c0404f857b184e095c0ea90330d4e1934140867715720eac02882130a5e03ec64c811509921a042af8a3911823dec18b86eb1b5903ee297857b00a2043c0168803028222fc07d812b025a2c6a34dc2051ce208d47c64677813e19be2bd8355184d095e04f825706aa0d4c3ec857b0ec9095e3a9864704ae014418087d50c3a33a2323c213025a04bc3d9882f0f9d095e3a983010faa187404f8093078e0d4c63d84b50d46372c34b8257042608ac11987b702a20c7c14387b30837081411443ab81260f1c3a9830106a60eac25a8dcb16590eae04983c706a61d4c18082810222432c10983ab0466293c1148151040a28e40968287019e1b7c2f683748757024c1e383530ea60c0414081112196084c4948e7114fa28e429380bd025a033c527836315720eac63d8dcb02461aac4dd81b308b6054c54b87670a021d7a1d5c75301260f1c08883aa878f239414087648757292c6474093861e15ec613809314c20eac1e3864709910f1e1878753022a13241d5c30f01261a6c1d5845b08be44f449480cb188e106a1d5c69b0af60f1c1878a61042612cc102867706c20eac0fc83430cde292c04981e30aa62e3c22c80531252032c5bc8c2917522e2234dc2130966081418783c703f219dc1a1866f1496298404989bb04aa091c4948ff9062d19de1e3830f042612cc1028a4b14c2081c0fc80930af6309c340867706aa2ecc6d680d90cdd1a060f1850f1e3a3ecc4f581a48cef292c530845b125208cc1578291195d0f1e810830f042629840498555078e117c12344b38452084a049c213012608a207dc3f31639024e109830f012603ec10281f90af6298433b8343032a19fc1f984b30cdd19fe2a882128cef19dc13082588cef3df457244b3922e308207dc263061e190c5b582588127084c1028207209a200c08e80fb1f422984301857104c6024c1e790dd09662b922d8c3ab1069165e0098c008a9b448c4fe453586a60d144728fc5149d10a622184290f950e566118fcc84270e5437a85b1083a084c2cf8c8d0a9a14d42cb91508b63165c00383950426167c64685b11b5a36cc577857512a116c63ab862b000e03046ad82130b3e32342a685350b2e09547a98ec709ae430c33b45978cfe0d0c003825904661d5c0608d5b114115363ab81e501e6114c109859f0aad148e05b8acb04010e565c282138eae0374060821316422ae433f8d5b0b62148c1ca80950152028c2a684d70d02079461589450b2e201c29b89208b2f07441ad80c104fa2194184863b0d4e1aac32686590b2e05e4547814b0f311a062a684d70cfe0e5404a82130a4603740608d5b0b622ae459081df0a6a1a044468f531efa08ac7a0903c8a9b19fc109852301ba03046ad85b115721a6c29a86810d7215c44a4854d04fa2ca235cc21301ba030433f8d5b0d3619dc2d8852306b60e547a986b904aa342c10d8bc6911b15c438ac54f064d1a060e886811f491a6e5138b20872b084c29180dd018219fc6ad85b1157212dc5ed841d03be14d433b83950d031c0c356835b0a8e0dd233bc5350b6213d429145b19212223229acb33129d148e551827d12a9084e33f857b0426254430e8535188624dc29184d7111a151c38a807a8a471d5c33f857b0a6a310c4508f531642084c4a8861d111a03742f190350a4616f438a84b717b6253420e8681129d14d63ab821312a2187433f857b111a030459085710a8e248438a8c7b06a61aac32c85b11856253c4a48535218516c606e85732186025433b42138eae19fc2bd80dd01822c84484827d10ca0c24109857114fa27f41a985b114c615cc77290c300aa464404a8a4f09ae2ccc0a885d713b22a122d8c27d10ca27f4088830918562ccc37e90c30c3e0d8c26b807b149d084e3ab827d10ca0c2433f857b01ba2c8405b8f53130e310c450854f14c601542d88bc1176a2bbc5c4899f04262de453c870715ae08322d8c27d0eae2c844c3867f1ea6153c531857b1212310c5278151114208ac432830903a203dc87985b1064a1a6c34b864d0d46165c76a8a8f166622d428b88ec921309f447246b992aa001c06080b71212356c446894f09ea25443078f531efa08ac49b86b90aea337a590caa104fa254a58dcad714712bee0b581230322245c664419182d62bec42e819110692bee088811313e91cce0888353176e40c48a881ad00a210743998d46941304bc30f8bb68f271884141c59905050a36006828d11a9112e81a85bd08f10f7e2258e4707be3962362d0751bae0fc2244c4891991158e1d686c4896f0374077439385aa0e4c3c944b582222bea209c0c1046609a450482050152001c888433f818208cc20940f9846609b413482070c06279c7df833e803f13a42db815303a21aac35286590d421c6c7ae81791ec612dc25a8f0701f2158c00f433b86c6250219cc233067206fc19d4b198466096257dc301190929d6011809d1bf9250e57d894283eb07d453a4627915a232a1bbc377006e0eb43134609962a18242458e6895f72d7c5f4442d885a))) (q (q (ReplayFast.packedGroup 6 0x3fac80d87ad0f2627da03dc2c7106a13640e889fd0c3a0dd435186970d4e1c8c10981fd13ba3ef44c3822b0bfa180c7b789f900f60bdc3d6407ba06a2d1c26b819100f5080616388a10fe6239446388b903ae13640968d6b050e1a9c35186910d2e0b2c16781f90bde31447de41b18426016c0fe88a10362230410281df1f7a0fcc11582010fe6239447388c711b6075c6b586ab0d461bfc34b842d1ede238c27688e08403016c10981b1040a3ef411581df07e623040fe88a10b8a01644fe87ad106a27cc4ee81d11ad61aac35186ff0d2e10b47b789fb04a227e20d8c21300b607f451488c3108606c44e9405b878e016c2e2805914c1016e03882130446080c530805b1b220db475e9163051e3e0c078405b878e016c1004203878e01c410983110ea6298404e81110402080a123c05911d1016e02c835f0b8a1d4c088805b04070db412b405b83be084c119892904b635c475e8dcb0aaa2e3c22c80f51afa0a4c02d420180b208cc1018269018a08047c1825a8407084c8a380708403080466481110ea508062c1854d05021f5a02cc2011dca080c02c8185830a1eda101c2010cfe0fcc02c821303fa2284528884b03a235a43538723040629340f290ef148e16142d242038c321cca100c059042602745298233184e3ef410082051479080611982ed03a23dfc7de8aa3157221a430181f91ad6044409686a70c9a1a440d582cb00a20a141a0814b222202546a341fd86c603e20c2c281149d05ce1b185488127024c3d94059830a01640b981df108606c60b981df0426024c3d98a390c3a044426c807b09ae304451b8a090f2628ca0b9c15107e605cc08881b114760c5430c8d47012a01c430c90310e6601445ed8a3683630fcc18e8213118208143718111069606c45508a910c3a07020d8c111039a0d2c30c88a71ad201ec5478a770d56135c14086ff0f9e10b46088a8c82e707441f9834b02a2084c4218321040a35a435186970ea63ef44c3822b046a181c18f8285134a019c58540598cfe0744176815703e20a1c1a58151016e05cc02c87d70b2a43946b4902d1c3206c435586a303f217c42dd86d10d2e3f243e8831f0f9608ac1e5840904d6107418b8203082901660a8834b02e60a1c05b80cd03fa1aac35186df0da21a5c0d8831f1fa60c8c11583cb0bde17c449482cd03f209ac1348203037e0a0454b8a7d00b20c5c20441fd8696055c6b4832082e70a1c347868d0d321a8c19185e706e9055e143834b02a2084c10781cd022204b417a86df02e61a3c0ab8699019e17cc1914173859e17a463d4157850e0d2c0a886930d1e1964344869902e60b040ab831e83e30a1c1a5815110ca07441768d6b0d4e1a8c3488697063e0c8c11585ef1f7a07e41664185869605440c28aa503be28f4176828710d204b436f8ab918f5077e1098311040a3a9406b8070830b074418e836d0696084c30c830306ea1a9c3488185147a08144348111114e32646048a92830b167c18e82c7050e10142d840fb81f6027e1098c5b013d03ee1a18213016e01c401088a101f21abc1a9897e81f3030407c40d7818239c410281fd046a261c7448904819320d41768842804301c406080c901ae03ec33c81df03c2030410980b7136620744d88ecf131a186c0fc820705ea06144cd806b19ba43dc0f687fb004226b20c2c12d05ea078406080b703e20be402886fb21ee1a443fd901b135903ee03880c901ae084c06080b7176203ec40e8ecf131a081c17a818503d70374777418583c2114462989ab133618948108e9f1b922b841c78385135903ee42a807081af084c0f080c11ce208140f58ecf0e8212ca064c0710182084c0648e651572035c6ad8f6b1f42014403389e515b604ac07d8e71046a3a4207dce65055e0fcc67485b081af084c05b881d136a3b3c0fc82050e562632064c0710426035c00b87590191035e06082130af6356c7b58fa100a2279456d841d02560fcc1578390819302dc00b881d131a26c44da8bf5130d01c60388a6081270a0451c4071819201c404f809306c6309c1b090cb04ca292c1a18213050235ac3d986a70e4615443eb8595232d0326038809f01260d8c55c8361078e099452587530faa28e41d58c7b025a01440c286a68127084c04982250191024e132809f01260eac25a40c981ae292c04f8269019203ec6be825a81f7084c10780b70401035e07d8203149615c4038809f0426083c05b8255045244cc06b82018752080206bc265149603ec2b88071171e1c5c22c828f01ae046e08d85fe81af091c2d082a7085242fc3ea80d71829099607d8607013e084c1028e711d4a0b8c11982650e0103ee04f821301f60814738826f0466070c114855305c21c5c14a40fb80e20d0c3a9809f149603ec2f6857b184e19dc3ea87b30f6e075c3238d6a8cef027c2f6857b184e03ec525807106861d4c0ea82811472293c8198647850e1a9c35186910d2e0b2c76e890a8bdb03ec525807106861d4c1e38111096a0a0451c8a4f025a054414380cf0dbe17b463d44b5878e432c525807106861d4c3ea86470f661edc4338d6a81f7292c03883430ea6027c11983611efa24a413590cb078e02ec0fc80fb07561f5432387b30f9635ac29386a70d5606cc348815305961f44145c2850ecd03ee112821280e31d4c04f8071078e044407d8257013a) (ReplayFast.packedGroup 6 0x356c447821312b62f6c4a580950406258427e85371245080e0038eef0182356c5ed8ac3012a080c447895d0c3a2024454892319320c046a3836302a224e2109c94b0182001c6ad8203111e20240eb895d0c3a10e4279907f0e061ab41ba83011245080e44783531245080604a862a83fb06ac05b89bf04fa24320f7c1ef108a0bb441b41f181ba2ffa0f7c30105ea27520d5c5510355077e1f3801e835706ac102831503b31c7411841ab81fe0504035804e83230fec00f41859f0e3a245ed40ff8182261c07f826882bf2fdc016802f01d5055e5088fdb1575050606e804f0aad04261a58b0c81f7461c07a89871ee608cc4968a6e81a3076430b409f8bc62bb42ee40718e1e01c419e8cc880e30aa4639406f8a5e01ba033c0d108d223aa02dc48b0911016615a8cc88073112401c86ae804309dc003401f803e027c00f801704262f8431980b7003e20744c6812d17c2084c0108071136603ec35780c1039a0bd46b586a70d561a4437f858d204626c417c85551335007e02c8213003e008402d8a9f0ea6075c1758a6100ce06c435387230b4a26642c28c270992024e1b38fa880f7002c2cb40678426007c02c802100b619ba030c3611631016e0608d5b1ed6019c4f2831515b63bc47484059803e084c0ef805b05d6016403d80c103c2356c7b580ab01263e84030806713ca08847329021055e2fdc8158adb130e3bc455c85051d2615b41ba81d7108620d4434884b10be1cd42fb407b80b60bac02c801f0ea629840eb8ff7184e39947e2807b068a14d414087b680f735ac7368a9a80b7008400f40598d461a5c02c805b003e084c0108753018202ac04988351f42096c73284cb109608ac43482871215016e02c86a70d16007c02d807b10aa13245308355022a161c08482c280f7007c81082130042024c03d8a9b05021f4a03dc6a70d220164109801f204200840498a6102120b2c0fc805b0c261aac37f807a8213007c1428287030a0d8419c407b8426007c010902101263f24217918080b7016402d81d70d4e193400f821300f6008461380938182356c60c8cb480f704b400f90211512007c61380c11ab6280402881150281016e2bd801e80b3077c00f884300b215ec51e40598c2617140ef80930d461a5c35586ff003e084c0608d5b1ed602ac0108fa1083a08841578a292302096c4c38c83146e08ac3018e111ede28d200fc059003e04240ef88c3147a01ec31d86a30d2e016a03dc10903be136403d405b803e04240ef805b0426055c5148f7f0bfa0a0c00f810903be274c461807b00b22ae47fe8bb682af016400f810903be28f402d88c300f62ae41098f9b04563d4c2fe82831ffa2edc4e9410980f6007c0ab8059157204240af81ab039a05440c88a3d14763ff451985b91f4e14942c986ab0d4606cc38286971f95064603d805b00b2055c00f810902be06ac0e68ab9042608140c886970d460dd41758ea501ad06c61868d688323016c10982051f7a08ac0af805902ae007c03d810903563e6c0c841ab9572084c47288e91186239c46f81d711820c346b485250b26236c80386a282bf007c02d821302be231c19f88c282bf042403d805b0426057c1028fbd0466294452488a713b9057e084807b003e28ec51988a713a5042603d801f00b2016c10981ab02be04241198fbd040a230c51d89d315f6168c32d8a37114a28d2084c1090426231c5288a290c76081424e86a7050a1a2c4ee811115cd057e0d5807b0212007c0ab805b00b22ae4109815f03ae0dd446186a3040a127434b8fb91f79057e0d5807b0212007c0ab815f00b506ae02c8191848e28020afc151042618ec35586a30dfe196434b8e3b1f3608ac4948f531f7a181c2fe8205147628c43a18a371762393451a8b271731042610982eb105e0bea03dc01f00b6016455c82130fe621944218869118208140ef885b1f7a0c84293856f045608cc42585b91f361a5c34c86a30e1218ec2c982eb105e217a00fc15700b6016455c80cd042601ec3f9886510d2074441a82ed18f607c435386ab10961a2c348865904663dfc7de86070bfa07e480d885f021211ec14183210b2a007c168886102560342084c835032221742c384e305860a2c430407b825a0b1c0ab805b00b22ae410981d705ea0dd435386a30c9a1a4434b815f00f608ac100836d021206ac02884a915c904264ee8f9b140103fe06e890480f7084c02d82f500b22ae40eb815706ea1a9c348815f0b8e0bd402d80591572075c0ab83750d4e1a447de8213040e057c05480a31f0e01ec4948f531876025417a8ab903ae0dd435386911f7a07e480d8603018208041b680ff03ca039c2368b6114ea008c29b81ee81ff03b40408c991d2604444fb407b85ea016c02c8ab903ae055c1ba86a70d223ef40fc901b0426057c03d80ff06da32641008111021206420afc2331efe3ef430181f9040e0b2c14283410e5a057c7c3911082af016c109834301f2228203dc2f503ae016c02c8ab906ea1a9c35187230d2e01ec7de822b04660bdc4738aa51f36294203dc2f500b6030409680591572075c1ba86a70d221634326821303f2081c7f582cb2036239c1428a910f5a2bec0ab81ab14a2014423582331efe3e1c3019111068101660d882c70426016c0fe88a10b8a080402c89fd106a074430e84d906ea1a9c348807b03f2)) (q (ReplayFast.packedGroup 6 0x45c3f842df8ad6007a021c0430db90b5e185830d102506960f08fb315b2069408f8c3283a720f40e942d5a00620ea08bc113022e20ca0bec113022a22da0a0d15501f7005c0f284510bfa080c055814101f615020a0c0170406028c05480df03ca181c06e814119f2155c8088229040e0b5406a817c8283005c10180df0156079406e814102720b5406a862885ab079416a80550ff22c8a16ac47b0c7e24aa101c1e5040505f67c390f68273017c05f813902f90b3e2078454859b118c00f42cb98ca123c69c42c18de233da15ec3f707da34ba159ce9904b202ca157c01b189102b6056803080b30acc02c429787be0f92047c08f003d0a4e2bb8b4a81c7296460b80e2842f086c10b8c5485070d0c127825784ae092a127cb19063109361198afc849724741a985e4846f0b7c14b820c806700cc38240cf8066033a0e9c0330cbd06ce01981b2832300cc33040a7816e307a050c3f9003d023620188d4808301042bd801680830284020808d014e3c7c76540a18af60284732819106860d9412581d31e02410c73a80b70e960a0411b424b814e15540c8808d00823c04126819504950936780819106ca0a44046857b014201c457e424b94b2007a0c8c5e30083064412584170af6010404680a11cca0c5c1278afc8497142c72d819f92520f3a0c8c50b014239944358f088083023405380a11cca0d9c1b28199033606440cf913d008218420cfc41d11ee15541028f010522305c0388b3a808317642ed850b1cca11544948fc911a222cc252804083230d941b38faf014239940cc8367011a2d9c57e408d814239940c8824b06ce0d940cf8faf011a176c2ec831715fa005c16b866a811b092c1b3824d03a6064404680a6833f092c1b3824d03a606440538283011b430c04681b9228e09ba046c19f228e0232141c24b06ce06440508e650a16144c0c9845b150e14aa13cc39305aa110422189ca849b0644050824b06ce0d940cd824d0e7a1264074878a849b093412583670322028473280b715fa032c33a8682849b092c1b381d317d6029a125c191014215ec59b41f19f5a0c520e9c551014d06460c8836702ee097a0c8c177014e028473281910dfa088c00f826b1f92116c2b54191814e088c0cc90c306ca05dc125826a82bf4094288410584c214e2020c26100821772053c57b063202860c880a1014e07c406f81e102ee14240f881910142029c06f81d30bc6120405581e102be3a442a58105083a39941be80b70bc60d0c53d8bcd2069074e0f8819101be028405380e503c205ac0cd81970a16144c1268e931d22074c2e284a91092409478082bd093d094661e801e84973c2c0ef4191832201ac620419183c2399406e8b4082ef0654509405b962a182402d8cc481c30bac05b8191039a044c07087910d8213bc29981ad0df2194c60d817681c3038400b875901c203f40c8827f016e0a0c48940fd802e1d6412840e185d602dc12580fd04f202dc0704279816e0bac12580fd04f20a0e13e89ca84f302dc360812d04fa264a125c2eb016e064412586c1025a09fc4bd424b816e1e4405b811308f605ac00b8123130630c44c38c9918262dfa0c8c0b7104e13bc17580b71052186c7ad87030d5a31ec40a40fd8ffe244c6e18902811f092c1414067820600bc8248014806f0e7c2fd85f900cd00ce595803316ba0e0c01b803316a900de57f8b5d00522d641fb838b04f100ce595819100662d7407e8ad1003a023c57882af0526128c4458b4d0d6212ec35e8ee3006e103459a429387520eb40028b34811f2b4400e8b5900662d7416083a9075a2cd46168b4d09060a4c59f8089081a039c04742c196ba128c6168b4c811f023c02e4005881a0fd404784550a76001207ec1910066039407e83a900790abe5ae8b5915e22cfc013848f052503f60c88b5d01fa120c2478b4d185a2bc207ecb59006606445ae80fd15e2009c2518293169a1c6459f40fd8056065c07e812085270a4c75986be83232b8c5ac819116550a9e3129040806f149c2928037075a0de2149c3e107890a3e05b821b1b110a2e300833505c9092e12588631c590a0e4278e2a84ef0bcc56b851084cb0ef422f4251816e130a123c3a9174e148a110ccf707f6340a101c0dd21ed073e822825a836b073c0da41fd80aa33ca0fac4611db506ae1b185bf0cba17820bec1351f0d01560be81fd0356001c10180550ae2453c0fa82470182001c6ad822106120944118425784fa2332128c31b0626188436985150b7a0d0c46e832c83eb03042b88f7d1252001c8a78d5b083a18ac20b863904aa41542de86d312be0c6c57788ad0c1501560be81ab03fa001c101805522ee07d40fe81ab000e080c0be805522ee03046ad824704a223c45088a1d1509094613e8202848f09f455b405580aa1074777832680ab03046ad805508aa27bc8598221061209f455b88cd22a1088643888370fea287442e4055818215cc777827d00a9080626b8c1080ab03046ad8123047a21cc53488f114221aa4542805506a62dec64c838104aa2e0c136856922062df20bec1fd018206ac0038d5b040608045ed809504fa21cc4788abd142205f4542420183fa03040d580071ab6080c31e827d0401084e438857f11dd080643988f1157a2adc5088309157e184c29b841d0401080e0fe81ab12ba2024060861d000e) (ReplayFast.packedGroup 6 0x5a608f802f04bd04f608f802f04be002c017819903be384c017811f04b6062c0c082610102088c0068009027a06cc78082a708bd038e0208123008200b4114820f023e00bc006800b08f6154478081b31dca097c12d826103f22d1c0b4808103ce143407141f988f6083c2ed80e282df116416f411f80621544018816f023e00b4017800b03f208141c382290372029c87782d1003e384c1b8852883f300c40a38c950c3207a4016831515ba03120b7c2f7028e1e2c0fc8c9515fa00bc1b381e90b0a00c410780eb02dd07e60fc81230082051c017800b014e2bf41b3814f003e4594282841106aa14a20fcc031028e1544018802d0452081406281f9192a186439581e885a30d0c1ab42898dfa3dfa13cc289003d03f6198842914fa10ac3ea40eb933203f42e280eb192903f613c80fd05a2135c0a742d1803e0b4407e827920421e2c2c3811506fe12447fb42798b8a0b8c1d480eb016e0c041aa827922a10b8e2e28031016e0c047fb86a70c9a03ac3c886151f6a27045d0899081fb02dc35780fd00a63d4207ec2d101fa02dc357879106022f5a168c5c501d503f605b86af02220d7c2e2862506e23264233812301fa0b4479e8b131e8a015c2ef83d105c50b46088835f060218ec30986ab0cb238243c7839f03821e3207ec46714f217141b880b70d5e0ea406680531dee3f7c01f8b68814f051c05b8787028e2bf405b80a706a60d54357804106cd029e0a380a705d64542062c0b706f21e0a04dc031002e0c541c3820516861674062826b01fa026a0f4c0b722b220a20ddc147014d05be69c8e6b189e2a2c71741478062005c4c382230062154401880170eb202dc789823081d705bc01880170eb20c5400b80310eb205bc05b80eb0c8a08c2075c0dd02de02dc41680eb012a051c41585951052005c7a9822b0062261c10381f901821d6478981bb0ff6208c80d868d0e422e720ddc82d0d5e1ff40e8863b0d4e1aac35186910cb21a5c80d82d11f36208c0d6881902f2406427d84e9104e2084452882481d7030400b80310eb202dc07590fd01de3c4c0f286af083a2afc413416f8aa200c206ac0d502de3a240754147802e00c43ac80b7028e07a440b4147816e005c018875913260e044ca861d102e261c1c181bb0082051c310897b067a044463d83530bae2d1c35589911df2263a0ddc01700621d6405b897b002e00c43ac898701820e0c0d981bb13710e0e11180308703037400b80310eb202dc40b830d009e08c21bcc28113250dbe780823086cf02dc3cb436582a23f42021c41d1ee2010a1a0c7ad107623ec50b4117822e214a19fc7c7050229c219ec69f181d0c1e1838230866b1ca41184333945628bc21c8a2c865f10fc428432389aa007a190c8af04610c7666b8885172d08fe02a8f7883673a8411841ab87720a043aa410d8302062c0404027956e10ec542402590e600941868309157615544ae4025889a2aa422987e1017a0f0420e83a903b6009c0d58ab3004a1a9c35586910da221cc20484070bea0e3413d869500763ec451f40278686009c4788e65139a04320d5c44d1552114c3f080bd1d320f0420e81ab0d4e1aac34886d1081215b4679826b03f2081480d8a3e8357114c3f081db089a2aa405e8e990782107477a8d6906ea2af4679878b157617ac1e782dd0812140c0d58a11147e1b3c6f78a56804f0d0c1ad8347157a1d1c52b40259ad2153c55d4019804e009400c4155899a399453c90ef036e111c286839b1e3e15f425640378a0200da032c82f142e081441d81d7025e019445e831d0f5602dc4c28fc902aa39c4503822b046602f44f188cd02a208fc0d985e70d6d0c7e3548be6863b1d6406b801680cb081403280c10eb2181c89b8209079a037405f406595fa0554032431980822892032c83b03ae20bc50b82050af6035c7388a250f5608ac11989e306923bd435386a30c9a1a5c30a890b13da0a147ee8065045105563d588c1140e02f40ed8e710466278c4178a170456081403d831d008228941a4912506321eb40aa859b1d1a286c765873d0c06384c838431d8f56230450380bd03b639c411989e3105e285c1158205117a23340a883199076449409787ad03663a3434e8c3e81af2e5406b430b857e2e7a17dc621168d0be64698435083e2aac557886d18e22ac20c8c9f5140628543d18a0d13be282c41b8d8f03aa055409781910ddd0bde020812285c32ce418d413382662712150c29504ed09264958054847f05440d9869d064908ee48d820c847320ec2b0883e82931a5475482491b8a2a1c28b40fd866608ea070c07b1c2502461a98c84807f026400f40398ac2007a018c319000e1bd411f8ecf002e02dc09f82e10b5a00fc2d58031218a2fb45e685bf0b82153c199873f113a2ffc777857711560e848068e8f1d521c6415080fc80630c6400386f505c216ac00b803f0b5a167c767823f04c2033405b84b721ee43f420e81e50d5e038402a8091029200e42a783330472227417b83a11d1e21dc3628ea903be128401842f7975a347c2118d7880730c64767823f04c2001c87e80391e160b8e294801e82930c6411f8007002e00fc2d58ecf04c243f404880b70b7e3c2c00f8b9302922402048c01719ce0cbc048836f0c22077a170c319000e22bc37a42178b9a007a0bec21716e608445ba411782fa)))) (q (q (q (ReplayFast.packedGroup 6 0x5940b8812913860564311809a82b326140ac817f05b21abc09489c3105205944e789d106e2196c18f8a21138d05fe09489c302b220a44c28165139e01044e88ff706aa160c352871b136630dc4df8a21138e05de2728f2a825320a40eb898502ca273c2c988a71bee04a20b8c98502ca273c181823082cb00c40ac882906222614180823082b300c42a88315132620a417a8230823b20a44c28301023a056461c86ae82b3010463689d0825304a4357411d930a3b1c08e911c825301044e8411d9d8e010416c407180e209e415a829c820b14c4579818081a32c5c1ed8df907b237c2042c0850082032e06580d109ee1c7a068c1fd019603442788129010a0296082902101490416810851081a33c14065c08505a200c2042c08702b20344065808509ca13f444988970fd62c4c2b081d701220e644434085810e056406880cb113625dc40984e70c3a07344b68085162602442c982d71ac605c42d340d1810e1f3444784fd12c1032e065808709fa3c12043c4d7010e034427c810512d2256c08e81298ef20a044b7411d806220340e682fb01221acc2ab811d02ca04a47a481771d321b9480e86ad1e9606c20b2c96f0c3a20340b381651e960dd435386e102ee0f4c839411d889e04720bbc46108d2405c4b1411d925218ac12a85e2820b080406884f909fe03442738777020a00dc40582fb0122164c6bb8800820b0344273877705f6024418680a481cb0394229871081cb16f427f82af0a220292068c087112a188c26b8f450197225c140875c814b0c6c118408789ae13cc26d84eb0b7a1fac81a8091112e10e418680910fd603444488c0b18ea08c2042c96d006e259a02ec00d10e900be1738510804301740528205032e00840a78314804302940c4817f048a0214010802f010e04742bc8bf6810f0214010808709bd029605280850dae0082059c355063902967e48197031215042fc8085032a00bc1598e11032e06242a085fb029e02cc052802f062a1f7c5858a9d0d6a3bac24a40b3805e02140598197011d021602e802101ca013a02ec02102fe00bc082805d0c0a1cfa02ec31b004206240bf8197029e116c082802f01962a52021cc9311e900860108e61032a065c0c48c1d00ba02140558042810b307402e80211cc2021454e8ff1062d021605280870f121e1a021c1a5016e09c4021405d832a017418d8313006202ac04289a2820b0294018405d804204140bb8a9d00ba029400b4177816e083c010847b0525041601083a9016e083c23d8b4a80bb05fc0c48a9d21360172042ce571a5a0aec6fd4021831200bc0bb833d0b5600bc0c48021010a412418987df020a0cc4018417783862fda010c4bd004200bc0ca88bf1cc205dc0c882a50a3d06460179037032e1a120bbc189005e2fdc0658195067a00bc45f8775005e12f40c49037024a365c0ca8bf7017622fc0cb817f11fe133c79881770d0a064219ec02f206e00bc45f8e61032a065c18d833d054a3de4246847e867b12f4010c021009d0cc612c819504b50c761a489e285c700541038fcc85b30d4c1a886ae855f143481a429b853636120f4c14703d10a3e1a5836484cb0374132428d886e109207dc45301f5006e00d828e805300a4157401380260a320d8c1d703610ade23d847085430ea45b74075805e01d214ec29f056e315a13cccc91b460a74038409185c625c44ba861d00621f9c16c81e511320a8400390f7012a02441b1893f0f5a144413c81511a8d02463f382e312e20794018800721ee03cc16c88990f5a144418d827913b6024217bc44d1ff10b8e288897505c622643d6901312a50b8e01882d98fce0b46003830e854325e444c861305421df4408800717b6007c04a84fd0a6e1eb2150c975113225e44b8881106b61a1c21c897d090909e64088c791131091e53c800b15ed07e6407877b00a6251a0efc14108b1071e10c8b8a83030f5431e416f86d601041b4413f92fa220c181883e81931364064413d84e6125208fc27907ea077a006c2d904c20202005c00d0a9e002a006c00b0aa60032071c1c30d8d00b613782d90101003618d813e801704fc08f802d005e096c09e8fc90016013c0b7400b827a3f24017811f04b6038c016800d0016155c2cd8bc5134a05ba09ec02f023e04f409f8c0704be0604071800d05b60814321861103be21dc2ab86950fda112c0fe4181805e04fc071811f04be09e40cc825b04be08cc13c836d05be17642ed81c6827f060409f813d01c6047c0178ea3180d04fe09f81858a2208c20c0c009005e00b408f813f001a060412d8261030a06dc05f81b3063a0c043a44185823e00bc12d8233027e003415082308303047c017825b046604fc01682470e0e138209fc2f701c7047c016802f001a002c00481f9030204fc1688f01030a091c071813d180d0b4609f83148303060418a818105a207e4017800b044615547e4845d042d0b460fc802d009d06061b7813f8aa207e209ec11f005a04fc187813c827f0b8c168800b0012047408f802f001a0bdc12f916506c206040c581df04f2081446083d708ba3f8414a82e90cae04fa17bc02d08350b8e08f802d061d0b4608f802d061e002c004811d03fa010408f802f0ede1c7c66b858704be096c8b281df04f23bf40168d78827b04f40fcc31302d30bcc118413d805e04f40b4819904f1) (ReplayFast.packedGroup 6 0x36402f80271f062992013c6fd115e0b842a785bd118a009c00f40e1944612a402240d981a2212403b801f01b218e436482f3123d036617281b30de6153c28840d18bc63b9487982590e7a1c1c00f80d10a22247c24390550a0e07f2068c849204901de03b8223040a15441b7407780be0ea42ab86210af615dc83a8e8f108201347ec900d0b3204ec1ee85bf00ee18440f980d10276155c0f380810216233a068cbcd01dd01de2ab85e3119e1c6412f403f909a0d1c3fa402787de3b64068402580aa321c0ac80fd004e00fc2e2802502ae048c3aa8cc8807f009c55d861910e601543f0802511e22af4508875506a60c7c1b18a5702a200fa013c025004e2af40728873004a23c41888a1102461d5451f8353017632641b18a56804f21cc01288f100aa1f845088fe3003d00964398a1100aa038402b802514d21f840298041157a184c0ed83551fee0c0435386a30c9a1a5c30a8ab30aa22aec1789003147e3fa40d68b43050a018480f8a56804b21cc0138ab71cca03640ab8abd14223fdc352871b06aa007c0bb8ab50a0a3a7c03b85f9004a3d9a06cc0bd004e2adc7328abd14223fdc35586a10c4a352c74f844d003e2ad45548d8f00c2295a05ec0550f15009e00f8a1101b201543f0802700822af402a87e1083a02f46a58abb025e2acc7068a10817b015405e87e0825f0e6c16440d98e260362095cbd921b503f64398301142103960918755191d038613d87e081b3010455e40bd94d210dc00f403f807e351a05dc151060207441a9812d050e1b7c1ba85e70bd2206c14740a5851a03f2037c1230772323a02fc03d0aa6001a01ec0a5007a115c015806e807b029402f80dd0bfa00f476f903e814b029406e88851f9211640cb801e814b0374758910b044e116410b405f814a00ac02f801f04ca037400382250aa646ac05e80bb031a35d205ecfc9032102ee0e780e102e1029600f8265160501ce12d89e080bf099406e83170fd20eec7f8405780be249c1aa805f101e01cc4ae80bd126604b449382ef075e25bc02b877b03aa04543068091014a0c4c44b8c8f029e135c0cc80ba817b017c039895d124e161c407811500ae1dec0ea80d90c263fdc18086a70d160b0c14280bd01220c6c5d28eb712c902f602b877b00e62574407805f124e036405280bd112d02961808587022a3fdc353868b058a1a9438d86ab0cb2184c27d85d502f617447f180a4817b02f4312880f00be249c7fb86a50e360364039895d0b0e053c74f892e81b3017c1aa8926817b017c039895d124e203c4b78631084102ee02f880f00e6257402b877b03aa3bd435586ff084225bc35386e11b6214144b582a70262259202fc03112ee02ec1b181a512ee010444b893d02a201cc091880f12ba044c4938301191e0c6c05d834300ae1dec7f28655019e1934095812f028a25940fc80d900be0edc65b40bb92ee010444b880f00e6249c1a9831e814b16d4129407380ae0294290896f00e625dc4a88143101d01ce4a88085014a015c29080bd0176153c03981f908be2f9205ec0bb014a25bc2898507112e25ac0a9889712a2015c3bd861f03ba0d0c2a48f4e8177203c04880a512de015c3bd89510a42021436186fb0c9a0c1405d894700e607e422f8e4117ca144c56440bb814a015c290809112de249c7b689330ef61b0c37b86cd12a202ec4b28a210d2a371c4b5838d12b20f0c6cd40bb860a015c052896f0a420fa44d78041159102960d280bb014a225a05dc1cd00ae05d40fc877b101e07544a8847b0176026422380e502aa11344b5896512b2054c09780bd0292074a0e6c50f0a1a07320bac00702e9073605d889682eb05d444b902115ea0c6c5de417580ae25443bd816b01322db46e58ac9170105261a98926817725dc4a8892700ae1dec7f1880e80af05d44ae80570bae080444b880f12de187c0a440578402225c40789770c26015c4b784f50175015e0038201112e05d44ae880f00ae453c048895112b23e9c63886ab12ca1a8401b81cc8403080402b809084030804407830d124e0d547fb86a70d4a1c8c38d8951010a26020bac80f048a25bc02b809102ea39944bb8927186e25420bac80f00ae024430c88970293254404280bb9792249a02bc1491856189405d805702ea1bd20a4c96f029209c4105895c84e300c42a7817480af257402b896f048b0524105c80f124e09fc3b58897040301044bb4149a20a203a02bc95d185602ec2a281e51e8a015c4a3895112b20dfc1188f9102921f6c4cb896482eb249c100862502e90806493880f12de187c18080070e66162444b4175901e40842eb8b131e8a225c4bb896b09ae2d4a0a1c713124d02ee00382eb101e075c615914f041625444ac8965017608044ae40bb928e203c0978951010a25644a18245112e044c0a186490c96102c32980bb035e05d404a8572848b203c02089770db6249a105c007229e25644a8862503ca0bac2a288790402052418942018c4a40846888201112e1ba44bb42018c4a40846888b13112e25dc0e6c93512d506960428950801f0024007820b1f19065e2b5825a832300f474c81708313002c45f4181a24e10e443e417f887a362a0b8c297003d059623d8f370d09046e38b811a82b302dc04d406f930e01ba094c5591b5d04762fe85f905c218840c2406985fa01a204dc11d1396)) (q (ReplayFast.packedGroup 6 0x52000c06b000200560098be28003004c00f8001002a021c03583a9019a08f41df802f17e239fc386873a805f000400a8087047a00bc03583a900260c6c2888973056100be000801300d60efc00a8081010e023c05184c11c3a318405483a9047a03dc4b982b1012621fc0174093802601ac6308e1d01ee0e742018276811f020405580a902ca12540fe4087810202ac50c40158102004c00f8e1f003a028c1d480151e2e0e2435d8671003634c45f890e705790056000892b00290006000820f0102004c70f80ab075208f40438d7b08f6048a000c06b009e083c0098e1f0752033411e8d5f000218bc33486351a59021e0098d2c810301ac02ac01301dd0116040810d06560ba2009c013008a16ac1188013008a166c049404581ba22bc0688230804703744578184802b125c0fe4013828e037418780450026005402a8b65004501fe1b684c71931008e011825080ab01140118013028e0054123805500fe113c74c898b04b901fe005824708ce29e401180dd017e01fc04382eb0aa209da043c2310016119c53c804500fe015400a82cf098203da02ac0450016124c00a80230026015203fc0dd115e08c40468f0080ab1464739801f08322eba022c0a10047051c0118255002602ac1b680df01ce005406e80450a32262c0b3873f010e2cf2022c1470046095400980ab06da01140a380dd02ce1d9c39f80870ebd011676c808e8047051c06f80ab01ce03f40518013002a107401180551932007c03f804516a236aa03fc0dd013a04a403f409d843e071a03fc2ad028e02ac0098015083a200441c883f02621fbc1a780f91061015601181470156004c00a8055028e02ac0098c3480ab027428c8ed906e62a02011c1470156028c054801301ba12a4748873f0046131c20983388047051c05480a301ba12a4748873f05d6037c05580e701fa004c00a841d1932011402a84d7004612640b3810b059901560a380a9014603742548e910e7e052c02782eb028e037c05580e701fa326400a87f7012a1074196862d1ad61aac32c817904fa2252022c105065a044a009c14700aa011428882eb01ae004a022c05505d63a8c009c05505e60bac0098f010c4241042aa82fb002a2baa009c055008a01fc0208015114601fc42480550082048c175814701ba144438e808705ca24ac009873c80ff015403f80d1828e3c0417580d70a2101fe02a82eb0c423ddc03f80550aaa0bca03fc07f0bb201540a086d301271544179407f8c42015417580d080ab107402a807f0686454203fc04100fe005406e85150c420c8203fc147012601fc084823080270824009817e8213051c06e804f115e05cc12b407f80aa107419684d709363014005812080ab007c020805500fe08c40a380dd115e05cc17d84a9187a051c06e80df01ce1fe41e48087826e04ca03fc07f021e01545b1807f021e01540a380dd20aa3b34118804f05c2126c2ec825880ff08c402a80dd115e0bec0278041028e01fc1b1828880ff0054465808711fa296c47c8ac11e4a194434b86e71ede12e41158929155901560208147002a037409381230226013c45786210a2a0d8c02a858b00fe021c50f407f8082005408980dd024e013c45786210a2a0d0c0a3836300aa00542e28147047a1074043887b11fa296c27c83fd021205442f385eb0ca21a5c36683250456156c4948567155a1c2c36c822f0dda01fc20440878c3a09f444a8087127504d62b88758824f048c64781138226084a07dc301202503962b88f7e8173164c82c4079802204d41d140158406005401880ab01ca037c0f2845308a2037407d83a50aae150407b85ab024e04e40c8873f098a01e40c68259017218447c44191802a039401880a3015218120c6c3370b86009c4c34127a30e2ee2072c127002a037c2298031003e02ac07d818d1efa2ee47a9825501ca131c6d5418d802a03ec01880a90146063431280df03ca0644748828b0391064600a82f2831b00540c2412788a2440c5a24015828e049c07d80df03ca063412c80a901460e5410387f90029063612a8f52824f03ec4c341038206049a0bfcf8704bd05d6603837082e3002c201415f828e2bf206ac17f224d005602a801501aa041c49541579f9215920a4c8d905021d8a0a2c2330ecd050e5f982ff0602202209dc0210c5104c611c801e825f33b414f8d38823b08845fc41139a76044c08a88ba81fb002c07640e1862e30ec14b407580ea088c4d0802781ca01d411182eb004e15ec494825b08ae155c070845500ee03f407b8c3b111a099c00f8ad317e1038603a8223004e038407285570c4224a416d811d00ee077c1368611159d0476276807501c2088c01380e504b6155c07a82db01fa03dc81a90a322ca0adc0fe40fd979a1dba072c07501c20b6c01382630c2201d4111857b0aae0394091800b0242375c22540e58446016e02d849b03f9038603a8223062501d603a823081b3072443740d19e3e16ba03ac045040a1444751804585e615447804027804e15441028f01004e088c1184027804e0964772825f04c226f4424857b00ea011407380a90e02235411d811d1f5501162f18849008a3af4106829505ca057c0d9407584be178c12c857b1da6098437e8ea10f76038403a80f119ae097c0738f87020e1fe4124407580ea372a013cee504be26f406880770af6) (ReplayFast.packedGroup 6 0x19b415f8ca68087007c0a0805103fa027410d80430d2a146c33180f880870ea410689a70085020600380ff013a045c0729195010103fe08b816b02f20edc1d480b501ee24a412080ff06c603e40bd817f83fa24ac39e837c82f7111c57c81110cd503fe00f8007016a08f40a0851d00a207f428083cf159a03fc10d8d1317e103fe02b80ff0ac2387c64f8bf103f63972028c58b00a2158402b417981ee03d20b9c0f71252008a0b5c11700b50356494804c8003000406a416780021d3a070c00101c101be000806e8237000408d40c5800203120b2c001169d0586000836682bb00040d5415b800242e20a8c00105050526000824e828f000412641458002432a0a0c0010e3d04e6000853e826f00043f2413580022e32099c001184904c60008b6682530004246412780021e5208bc0011b95044e00087688223000418b410b80022f2a084c0010cf9041e00083b881130004044410580023e0a07fc0010ee503f6000874881f3000466b40f78002417a079c001192903be0008d8a81cf00046b840e580023af2058c001016102d600080b481bf00040f340dd80021e8a06bc0010f35034600087ae819f00043d240cd80021ea2060c0010e9902fe0008770817700043b640b980021d72055c0010f0102a600087b8814b00043ad40a380021f8a050c0010f41024e00087aa80db00043bc406380021e7a02ac0010ec1013e000877e809b000422c40238002116a009c7a7000301340508c2b00260374077800103c202ac036400180c6037402780630636008c06e8b9b00c60c4c169803100aa008c049800101ba0ce43138e5e80ab00c402a8255012600044948714813b15dc1df803280db000406e80130139008e049800100da153c01140a19162018a04ecc6113de02dc86781ec80c7018c0198231013a151c2aa83f2813b024c04e80010aaa249421c805701ba201204ec1810001021e06e903e810311d40098b2308b501e62c080b880ef048c08b8c9880d713ec0bd40018002051a031c3a90099015606e8054809b051c0008013009a03bc0608d6d088a18ac09a80e51ed600cc00f84350866290443d88fd14b602ec031404d828e000406080131ed600cc04a80a30152007c21a843300d63f242b88929082e3fc448a80e5009a3a14115825508223a4c0b083b11f163bbc0e588fd14b60d1c0a883eb02f201dc32889c9158901ae0a3801f0146000406080131ed600cc19381e51dde03cc74481070a8a3f1c03c82f8806700cc009806b041e001c63080310c5602a405180011dde0c9c7e484171fe2245431c8ed907e2167423784aa80d700cc0a38001002601ac0408c131dde088c036408180263f240f5808080d700cc0a3800100d63f2407f894280d700cc0438147003e01ac00080131ed60274197806d01ae0ccc17a8ae900ea131a04ec0330127004c0f540878066004c0f58033028e004c040892904aa12da040c327000101ae00080c11efe03941198fbd064e004c0f28d6d1ade26247c3403d84660d840ad8fa11232067201dc233188a3b9a019c0330aa21dba019cf570ede00cc01d8205007a08cc049826904d60d0c0df8f9e807b1dbc01d820500660a043ee833f007a29cc035849d1c1a29aa035c7dd067e0c0c01981db050200f4539858301420d142dc85cb09ae35a435186971eae1dbc01d820500f62304142873d014a378448588d914da08ac0ae8a5504d500f6019876f0076081414087dd067e01040a4806b114e1b8c535403b80660a040ed87dd067e0c0c3b7820f145e00f40508345050e0d346b48a730d4e1a8c020809d0d221a5c0a4902d1a862dc405f803b045603d46c0403d80660a043ee833f0606024c040835514e500ce19f87dd1eae0c0c019803d01021f243e2806102920ecc00f4081813a08c201ec33f00661f7418180810082021a019c7dd0ede0814019803c817f1f741a9809305210296142834702a2407c34e86590e72007a049cf570ede0a040ed823301ea02fc0a4809305ba28bc0528a6d02ce051485987dd034e0a1453982ed0c260dd435386911f86129c53540a5817e05240a982811eae02941b187dd14e613a47c2806a814b12c41408f5713fe299c0b183d7014902fe1408f5713fe299c1b090e302c60f5c53680a5803e1164052891081270a044f68d57067e0c0c63d86a70d1605ac7ab82811dca29cc6038583012a06d45368145050a024c161403385d602dc3e287850ede0814188861d00660cfc03587b51dca01843e4876902922f742c180cd02222f0a019c7c505d602dc30e83450ede081446083110f7a0cfc035856f03621aac35186a50dfe1b4434b871b085a1f0c06680bf035e05443b180410f92160c2dc890b0066173c2c8858f0aea0dec7b240cd83ae0a1424e87bf0b2607041559058817f378480f87c109da1f2204ec0411eae3b941758087829201ac04e80a1010e04b44f840a18502291204ec7b101761ed2049c11100d5023e18a8230810f04441a580ce81031ec43e3879d0f6a0d343e4406b90ae0a043a8403d807a08a2028c05f002a086c5878bd0805f24ac23d895706f900561658d168003004c00a805101de004c69680150436005400980cd047a007c01782551c3e158c000801301ea24a471e8c3b086100be0098dfb005e0054028804f06e608c2017c259015608cc125401581ba))) (q (q (ReplayFast.packedGroup 6 0x4068809301de03e401d850f008a0c540158de6808b00542878205015100ee00a80c103ae1eb400080d101ba243c03080d70b720d242e5402b8ac2018a00ac047009200ec00a804500ba01540268abf01a200ac06b8347065a04cc031404d81f201441758f01040a013202ec0510f5a011c024803b002a0114060881f0686010412c80d104660172026c05f0451012601d80b7050202aa023c281007704a401d402b86c600aa01dc045012602dc04d827b00ae00fc01d9150807f0bac032884680770d0c023802b828e096200ac01500561eb420e803f01ba04a400081f31a96034426b8501028a044c0318013021615842db8465000e00ec2b8864e807f00fc0688001025100fe23d802b0f5a10740948d4b020e048c0318561198d00ae00a81290002034420e80630ac20004068859f018203bc01580551ff203744878e6a8057000406884fd1a1a399c25f80dd0b6e14040094015887a007a000c001002a14ec2e9803f0112005400085030a7600ac732892b15c211dc04580e5064500fe044801f009a00fc014821c807f0134044802b00a20c6c11183151cca250464c86e3007e23cc024872714150136044802b191e1c7478681ee802b005403a8070802b0054111804c80eb153c00a84dd009b014400a804d0aa60c6a026c0011f92013200ac081046200ac3118075054e154400a814280eb0204118802b0c4601d400a871c80eb08c403a822d1e0101d63118e6500ea027a044c02b1cca0572040c931005714343118e65013e01d47e4850d0c462d1c000804d02aa11e200ac5dd160203a2000c0511cca111c063801f1606048c00a802b03b23c5c0008230802b3994223853d003e2c0c07281230102162c4958f17002a371423983ed16220e6c08540818e3a154c76c831b123d00ee01d80c880f7047416083f70112340201dc847087a008a017c205016e088c017829104622c1c8c2402f844600ba004c04103c6020c01d807b0012023c81086252012028c74f819b003e027426a4009828205840f180810146143c6e786811f6617f400483948103058464c834500c2020203dc03b008202940cc807a814b053c047c13f011d01ee02081610a1e40ec12f403b8082020c0a08161040a01ec01d80810152143c00f8e13068a028c05281270332097a052cc9903361352051c0ad0502029408a80a2815b220408a80248107020c51240a980f63b7c2fd85fd144609ac13780e302e214b412a8a98813b41540cf408d82c60b8a03bc0770065021e58382d30521020e14080d0810302a41408a5c80ef05840f480eb02bd01c6003855680bb0d2406b405b8aaa001a028c551000d01261a28353119101165bb80cc800b0edc00240218042045a00ec01d06ed00be118829b025d00b61cb805918c9008e084830102cd003e4de8170801b00340038184801b0c6c003c031001e001c0178235008216ac011800b0042097c1898049120e062c748904d001a0112011c05b001e001c01780410282008c0168193030e0174007800700820504011802d0b56017c018802f046a02b4189804917762c2a017c0310662073c02d402386aa03e2003c031005e096c003805102da00c2003c00f0b560144003805b005e00c4308857104b600c407c836300b60b7c0bf850d00450146017825f006100be0a88007001e00a4016cded03fa125c07c8149084d001e0288031000e3f244948235020a01c2003c00f0b56001c005802d036e037c2558121024629e460283a7005d00b600785ab005901c603a8c06805b002c01883130aba03b4071802c80a3002c6914049862603f407c8041028200c40fe8665001606240108331024a038c0e2825e804f01dc02b400f801e33e4135826f037e06e40e18b4902d1003e018800f04b6009c005804900a20044040405180a208340b8808c809333e486f4027801e03e449480870261003e07c809d006208d4119826104aa153c0138c07009201c411b873d05221c040078193023e126439780828093002c086818b009214e204ec0f9012b052414c408d8b36297a043c6251a4233e406c826a810706f40fe408199f22d6a03bc28101710146134826d041a181c046404781660c644664043820204ea016c25b00520962015ce650a1a039405a8503067611dc14a8ed90052021c0728e6f1256007c01580f1106e03740298bde805701dc46b89e90696290a014c0190082066c010818f005200c412a892901f200b4021892902ca00aa021c141003e17240888cb909e2032c13d8136805b0c6c014c043003200a42fe85fb0306063c0238315005a08140b781c3231a2782023c25503e1010e2d6802880573b7c0114029803200a412a801f0336063c015854312520382015c223005209544448e0b003100a600c819b1dbe029a00cc0290056006407b80e70086154c01980d50541010e00c80f70446154418a892904d2154c0238694805300a4058402f8a760272014c083003203dc1118268803303fc0b58007022e006407c809d005e05cc28681fc803303dc4948141016a03fc00f816b000e045c11e80e70686025404e805101aa008c0fe83a9092e14041e78081005216a400c80430ac2015c69388f51a3a26dc62e80f8808734fc68d8ce11a5626a444540298b3e0ea404e841d003e050402884d70052010c02b8d7b0ac2183c2008e350b66) (ReplayFast.packedGroup 6 0x2e0018007023608a2003c007003a008c00440078006017c004800b0446001c1be8013178a00447b9400b80a200bc11440078066000e02f8bfd00b600240018007004208a2001cbfd0036002c0078003003d006e0048bfd00b6006c07e8229004208c2003c007061203f2010c511040a3a0a001c00300f5006e001804a8033000c8d940138006347a007c00319ed002e0018d02800b34fc001c003000e00dc00180070012007c007805f043600140108a0f0daa0fec5d54005801e017c10d81a88007000c004800f0535000e004800f054a00a405b8009041e003c02f800b03ee283c06980130ac6000c00f83e3181a2c0c0028e3e80070024005800f00be283c08c80028027003c10a400b8012003c00f800b07f62812005c00f0545000e009820f0012002c05b800f1ac22814601908101a611f423d81030005004e0148009001e0d745e98cc9055200ac5f7400f801e002400c801b004a009c0098030804f017c15c8e44804b001c00dc00f0032088c01681010026002c44f4013820204ec12f400f8012006404a80190012017c1148207040a004c5728101001e002c00b808c803300640128fcf034e006c0ca8199007a125434280bc804b017c013802505a62e6c0034025804e00641238019001622fc0cc813d0049009e00c805f003601040ca82050452005484380728037091c00cc01b0052006200ec01d0011006e00c8009003602dc01d8027041e00c410d8087006900ee00d8019075201c41078223016e01cc139892b02ae420201ac05f04220c2c0be4027804e35ea00dc019001200ec00d83a9006a00fc11187ba806b02dc02f8aa70e19006e00c80090076006c3338673043601c4111803f006a01c4111807306520a4416381fe807f355415f8c6a8077017c5bd82bf17a900de10c8230805b01f4004402b90b2007a013c67b1516162a003c0070056009c02780fd012202fc09a80850e620022015c28100ad009e07e80010012010400f80570c3a0214013853701f60264036402586621bd2011c02900f900760168230803308c402c8008802b1c1c0218b0680270ab4004c0130502008c00480190026076c00a80010e8a289445e835b00561a9c35586e10cb2190436886cb13fa026427e9029012e1ce403581af0296054c0a689e3004a286c2e08501006e13442698a1708c20f0480b87ad03e6405420e8a0701b6101c00e83fe805700540008a25001222f41ad86130046004c0ed81b106ea03e43d6802b108d008e011883a8013004c00482811075002601d8015003200242268d4b0f5a0bdc1cd801303b625f40af8281047e285c4ff80b300f100ee00a80010105002600a8009007e004c14089fd0076184c00981db002a01143d6912506ea1a9438d86ab0d421a9c3708275013601844f18d8f14360ed42828025002a20ec6e780370bf204ac50b40458032004c011827b0aaa015a01fc0130502281a01dc0150012057c1a4801300c20a044f140238502004a00cc0130502004c01980190f5a20ec029803b0046011c1a040239076004c0299125002a00045128023117a011c0d886a70d4a193438d8e41021e00fc2c080250a1e126a01fc0150002289400981db008a00fc0128037143605dc4fe4047802a00045128359016627fc04d404594fe416201fc0150002289427b89fc807700cc00c87ad1076004c0299125002a0004512861303b6281c0578159142e008c45e803b004a243c03489d71686018414284af13c602cc07a85b905aa06c411581ad04861a8a01dc1e30a1e04e2011c83b224a00540008a251a1a0d6c31d802505aa1aac01b812d0d42286c4eb8e391db5006600a8001144a184c00c80570066004c41d8053004622f41ad802b13ae211c2af402b86220192011c01900ae00fc41d80330026014c00c80570462056400a8001144a184c188806113ae02cc2af401984f6004e049801304fa02ea009c019002a00ac049800101a2018c2b0804700aa044c27e80450076004c5848501172a008c6f3404780c6005400080d10056408406e84f702be2c140098047008b0054049800101a2018c2b080c103ae16dc56a84650e6e008c7b088c1014100ee00a802b003200040ae812300de01fc011814705b9006617580150002034401d80550c761a9438d811302be024c03184fd15aa2b1c00980d721c200640ba403b802a00ac810806301ba0bac00a80c103ae024c00080d109ee15840af806101ae16e456f402b818200ac3d68093002a0004068860f01de00ec02a84fb1f4e13a406e86a700261c8c01b8044807700ec00a802b09ae00040688edf00920d641a480ab1f46035a024c0150056135c76f85fd0bf2078c01d80ef0f5a000406881b10d461a5c0af82591dce3a1c11580d71ede012431b8013019e13440d181a121ba019a01dc0150056135c01d8edf0bf21eb41a181b10d4e1c8c077800101a20124067804d0026437406e890f0b49013600a802b000203442728062809306c435387230126005400080d10c1e267201dc7ad002a00ac26b834303621a9c370800101a201541b684fb09d2037400980370075011e1a1834904b208cc06b403b9a52033a015c15f00561eb406080ef04620c5402a8015000203447d386ab0d421a9c3918d0d01ba024c307803b008b2674067403b802a000406880371d5207d4009402b802a)) (q (ReplayFast.packedGroup 2 0x1554079858300720012003c003016e001c0018159002e07a405b800900ee000402081bb01861abc30d8307174603cc32780c4800f155419a4003801a000c00380090e4a005415240038016001c00180330236004a005c00b0006001c0288009005e056c07a400b800e000c019800b02360064832802904a1) (ReplayFast.packedGroup 0 0x1a000c0048159000e029c000816100ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26521 : (runProg 6 (evenMask 217) (s26521,get4 s26521 0) p26521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h87 h88 h90 h96 h102 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s26521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4923 u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z939 u23 23),(R (R Z5558 u90 90) u102 102),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1950,(R Z6910 u82 82),Z1950,Z1950⟩,⟨(R u127 Z3253 127),(R Z7717 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z5055 u76 76) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5797 u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2143,(R Z7105 u118 118),Z2143,Z2143⟩,Z3546⟩,⟨⟨(R u65 Z440 65),(R Z5194 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1406 32),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2375,(R Z7234 u82 82),Z2375,Z2375⟩,Z3763⟩,⟨⟨Z703,(R Z5333 u90 90),Z703,Z703⟩,⟨Z1725,Z6744,Z1725,Z1725⟩,⟨Z2977,Z7569,Z2977,Z2977⟩,(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4945 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z5582 u90 90),Z1004,Z1004⟩,⟨Z2032,(R Z6981 u122 122),Z2032,Z2032⟩,⟨(R u127 Z3291 127),(R Z7750 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z275,Z5078,Z275,Z275⟩,⟨Z1293,(R (R Z5814 u102 102) u120 120),Z1293,Z1293⟩,⟨Z2229,(R Z7131 u98 98),Z2229,Z2229⟩,Z3613⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5226 u90 90) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1469 u31 31),(R (R Z6476 u44 44) u108 108),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7263 u82 82) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3858⟩,⟨⟨Z720,Z5377,Z720,Z720⟩,⟨(R Z1813 u97 97),(R Z6783 u98 98),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z3093 u52 52),(R (R Z7623 u44 44) u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4818 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4981 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1080 24),(R Z5647 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2048,(R Z7014 u118 118),Z2048,Z2048⟩,⟨Z3397,(R (R (R Z7790 u44 44) u108 108) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z5114 u90 90),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1309,(R Z5863 u120 120),Z1309,Z1309⟩,⟨Z2329,Z7159,Z2329,Z2329⟩,Z3652⟩,⟨⟨Z586,(R Z5268 u102 102),Z586,Z586⟩,⟨(R Z1499 u95 95),(R (R Z6612 u44 44) u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2503 u108 108),Z7336,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3883⟩,⟨⟨(R u79 Z750 79),Z5404,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z6828 u122 122),Z1871,Z1871⟩,⟨(R u127 Z3166 127),(R (R Z7650 u98 98) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4863⟩⟩,⟨⟨⟨Z173,(R (R Z5024 u76 76) u102 102),Z173,Z173⟩,⟨(R u87 Z1167 87),(R Z5757 u102 102),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2083,(R Z7045 u82 82),Z2083,Z2083⟩,⟨Z3463,(R (R (R Z7835 u44 44) u108 108) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z386,(R Z5160 u102 102),Z386,Z386⟩,⟨(R Z1388 u95 95),Z6080,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2354,(R (R Z7200 u82 82) u118 118),Z2354,Z2354⟩,Z3719⟩,⟨⟨(R u79 Z657 79),Z5297,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1534,(R Z6695 u118 118),Z1534,Z1534⟩,⟨Z2767,(R (R (R Z7390 u44 44) u108 108) u118 118),Z2767,Z2767⟩,(R Z4754 u90 90)⟩,⟨⟨(R u79 Z786 79),(R Z5528 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,(R Z6861 u118 118),Z1930,Z1930⟩,⟨(R Z3227 u118 118),(R (R Z7678 u44 44) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R Z4886 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4930 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z951,(R Z5564 u90 90),Z951,Z951⟩,⟨Z2001,Z6925,Z2001,Z2001⟩,⟨(R u127 Z3260 127),(R Z7729 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z227 65),Z5061,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R Z5801 u102 102),Z1259,Z1259⟩,⟨Z2153,Z7110,Z2153,Z2153⟩,Z3564⟩,⟨⟨(R u65 Z449 65),(R Z5199 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1411 32),Z6264,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2381,(R (R (R Z7243 u44 44) u82 82) u108 108),Z2381,Z2381⟩,Z3774⟩,⟨⟨Z708,(R Z5339 u90 90),Z708,Z708⟩,⟨(R Z1736 u50 50),(R Z6752 u82 82),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2989 u50 50),(R Z7577 u122 122),(R Z2989 u50 50),(R Z2989 u50 50)⟩,Z4791⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4949 u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5589 u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2036,(R Z6990 u118 118),Z2036,Z2036⟩,⟨Z3318,(R (R Z7758 u98 98) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z285,Z5082,Z285,Z285⟩,⟨Z1297,(R Z5820 u120 120),Z1297,Z1297⟩,⟨(R Z2237 u108 108),(R (R Z7136 u98 98) u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3617⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5233 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,(R (R Z6516 u44 44) u108 108),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7268 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3864⟩,⟨⟨(R u15 Z726 15),Z5381,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,Z6806,Z1818,Z1818⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7633 u98 98),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4989 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R Z5674 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2052,(R Z7020 u118 118),Z2052,Z2052⟩,⟨Z3432,(R (R Z7808 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z5131,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1355,Z5959,Z1355,Z1355⟩,⟨Z2339,(R (R (R Z7166 u44 44) u108 108) u122 122),Z2339,Z2339⟩,Z3675⟩,⟨⟨(R Z591 u44 44),(R Z5277 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1504 32),(R (R Z6636 u44 44) u108 108),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2515 49),(R Z7351 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5411,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1894,(R Z6837 u118 118),Z1894,Z1894⟩,⟨Z3188,(R (R Z7655 u44 44) u108 108),Z3188,Z3188⟩,Z4867⟩⟩,⟨⟨⟨Z183,(R (R Z5028 u76 76) u102 102),Z183,Z183⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5771 u120 120),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2110,(R (R Z7052 u82 82) u122 122),Z2110,Z2110⟩,⟨Z3489,(R (R (R Z7845 u44 44) u108 108) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z397,(R Z5164 u102 102),Z397,Z397⟩,⟨(R Z1393 u95 95),(R Z6096 u118 118),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,(R Z7218 u82 82),Z2358,Z2358⟩,Z3735⟩,⟨⟨Z669,Z5303,Z669,Z669⟩,⟨(R (R Z1547 u90 90) u96 96),Z6720,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2776 u50 50),(R Z7442 u118 118),(R Z2776 u50 50),(R Z2776 u50 50)⟩,Z4767⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5544 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,(R (R (R Z6876 u44 44) u108 108) u118 118),Z1934,Z1934⟩,⟨(R u63 Z3233 63),(R Z7689 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4902 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4935 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z971 24),(R (R Z5569 u90 90) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2007,Z6971,Z2007,Z2007⟩,⟨(R u63 Z3267 63),(R (R (R Z7736 u44 44) u98 98) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z239 65),Z5067,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z5805 u102 102),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨(R Z2162 u44 44),(R Z7116 u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3575⟩,⟨⟨Z471,Z5203,Z471,Z471⟩,⟨Z1429,(R Z6343 u118 118),Z1429,Z1429⟩,⟨Z2390,(R (R Z7248 u82 82) u98 98),Z2390,Z2390⟩,Z3828⟩,⟨⟨Z712,Z5348,Z712,Z712⟩,⟨Z1771,(R (R (R Z6759 u44 44) u82 82) u108 108),Z1771,Z1771⟩,⟨(R u63 Z3023 63),(R Z7587 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4795⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z4967 u76 76) u90 90),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1048,(R Z5618 u102 102),Z1048,Z1048⟩,⟨Z2040,(R Z6997 u98 98),Z2040,Z2040⟩,⟨Z3327,(R (R Z7764 u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z295 u102 102),Z5086,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1301,(R Z5836 u120 120),Z1301,Z1301⟩,⟨Z2295,(R (R Z7147 u44 44) u108 108),Z2295,Z2295⟩,Z3632⟩,⟨⟨(R u15 Z531 15),Z5243,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z6579,Z1490,Z1490⟩,⟨Z2454,(R (R Z7276 u82 82) u118 118),Z2454,Z2454⟩,Z3874⟩,⟨⟨(R u15 Z735 15),(R Z5386 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1831,(R Z6817 u122 122),Z1831,Z1831⟩,⟨Z3124,Z7639,Z3124,Z3124⟩,Z4828⟩⟩,⟨⟨⟨Z141,(R (R Z5012 u76 76) u102 102),Z141,Z141⟩,⟨Z1094,(R Z5678 u102 102),Z1094,Z1094⟩,⟨Z2065,(R Z7032 u118 118),Z2065,Z2065⟩,⟨Z3451,(R (R Z7818 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z359 24),Z5137,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1366 u31 31),(R (R Z6011 u44 44) u108 108),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2344,(R Z7177 u82 82),Z2344,Z2344⟩,Z3686⟩,⟨⟨(R u15 Z621 15),(R (R Z5282 u102 102) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1511 32),(R Z6667 u118 118),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u116 (R u114 Z2688 114) 116),(R (R (R Z7357 u44 44) u98 98) u108 108),(R u116 (R u114 Z2688 114) 116),(R u116 (R u114 Z2688 114) 116)⟩,(R Z4741 u76 76)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5416 u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R (R Z6843 u44 44) u98 98) u108 108),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z3200,Z7663,Z3200,Z3200⟩,(R Z4871 u102 102)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5038 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5786 u120 120),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7080 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3496⟩,⟨⟨(R Z403 u88 88),(R Z5175 u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1398,(R (R Z6151 u44 44) u108 108),Z1398,Z1398⟩,⟨Z2362,(R (R Z7225 u82 82) u118 118),Z2362,Z2362⟩,Z3745⟩,⟨⟨Z690,Z5308,Z690,Z690⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6730 u122 122),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7453,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,(R Z4775 u102 102)⟩,⟨⟨(R Z886 u50 50),(R Z5550 u90 90),(R Z886 u50 50),(R Z886 u50 50)⟩,⟨Z1938,(R Z6891 u98 98),Z1938,Z1938⟩,⟨(R u63 Z3238 63),(R (R Z7695 u98 98) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4911 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4940 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z981 24),(R Z5577 u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2028,Z6975,Z2028,Z2028⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7744 u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z262,Z5071,Z262,Z262⟩,⟨Z1289,(R Z5810 u102 102),Z1289,Z1289⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z7123 u44 44) u108 108),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3591⟩,⟨⟨Z483,Z5207,Z483,Z483⟩,⟨(R (R Z1445 u76 76) u96 96),Z6424,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2398 u102 102),(R (R Z7253 u82 82) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3842⟩,⟨⟨Z716,Z5362,Z716,Z716⟩,⟨Z1789,Z6772,Z1789,Z1789⟩,⟨(R u127 Z3050 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4975 u76 76) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1063 87),(R (R Z5622 u102 102) u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2044,(R Z7007 u118 118),Z2044,Z2044⟩,⟨Z3357,(R (R Z7771 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5106 u90 90) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1305,Z5849,Z1305,Z1305⟩,⟨Z2319,Z7154,Z2319,Z2319⟩,Z3639⟩,⟨⟨(R u79 Z556 79),Z5251,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u95 95),Z6587,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2479 u44 44),(R (R (R (R Z7286 u44 44) u82 82) u108 108) u122 122),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3879⟩,⟨⟨(R u79 Z744 79),Z5393,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1851,Z6822,Z1851,Z1851⟩,⟨(R u63 Z3128 63),(R Z7645 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4848⟩⟩,⟨⟨⟨Z164,(R Z5019 u76 76),Z164,Z164⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5691,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7041 u82 82),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3456,(R Z7828 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z372 24),(R Z5154 u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1375,Z6032,Z1375,Z1375⟩,⟨Z2349,(R Z7190 u82 82),Z2349,Z2349⟩,Z3703⟩,⟨⟨(R u79 Z646 79),(R Z5289 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1515 32),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2706 49),Z7370,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z5519 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1925,(R (R Z6851 u44 44) u108 108),Z1925,Z1925⟩,⟨Z3213,(R Z7671 u118 118),Z3213,Z3213⟩,(R Z4875 u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5049 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1198 24),(R Z5791 u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7098,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3506⟩,⟨⟨(R u1 Z415 1),(R Z5184 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R Z6184 u82 82),Z1402,Z1402⟩,⟨Z2366,(R Z7229 u82 82),Z2366,Z2366⟩,Z3759⟩,⟨⟨Z695,Z5312,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6736,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2920 49),(R Z7472 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4780⟩,⟨⟨Z917,(R (R Z5554 u90 90) u102 102),Z917,Z917⟩,⟨Z1942,(R Z6905 u82 82),Z1942,Z1942⟩,⟨(R u127 Z3248 127),(R Z7710 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4918 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4924 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u23 23),(R Z5559 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1978,(R (R (R Z6912 u44 44) u82 82) u108 108),Z1978,Z1978⟩,⟨(R u127 Z3254 127),(R (R (R Z7725 u44 44) u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z5056 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5798 u102 102),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2144,(R Z7106 u122 122),Z2144,Z2144⟩,Z3547⟩,⟨⟨(R u65 Z441 65),Z5195,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1407 32),(R (R Z6227 u82 82) u118 118),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2377,(R (R Z7236 u82 82) u118 118),Z2377,Z2377⟩,Z3764⟩,⟨⟨Z705,(R Z5336 u90 90),Z705,Z705⟩,⟨(R Z1733 u50 50),(R Z6746 u118 118),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2978,Z7570,Z2978,Z2978⟩,Z4786⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4946 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1005 116),(R (R Z5584 u90 90) u120 120),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2033,(R Z6982 u98 98),Z2033,Z2033⟩,⟨(R u127 Z3293 127),(R (R Z7752 u98 98) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z276,(R Z5079 u102 102),Z276,Z276⟩,⟨Z1294,(R (R Z5815 u102 102) u120 120),Z1294,Z1294⟩,⟨Z2230,(R (R (R Z7132 u44 44) u98 98) u108 108),Z2230,Z2230⟩,Z3614⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5228 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1470 u31 31),Z6504,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7264 u82 82) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3860⟩,⟨⟨Z721,Z5378,Z721,Z721⟩,⟨(R (R Z1814 u97 97) u115 115),Z6786,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R Z3094 u44 44),(R (R (R Z7626 u44 44) u108 108) u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4819 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4982 u76 76) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1082,Z5665,Z1082,Z1082⟩,⟨Z2049,(R Z7015 u122 122),Z2049,Z2049⟩,⟨Z3417,(R (R Z7798 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z335 79),(R Z5118 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1311,Z5865,Z1311,Z1311⟩,⟨Z2330,(R Z7162 u122 122),Z2330,Z2330⟩,Z3654⟩,⟨⟨(R Z588 u44 44),Z5269,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,(R Z6623 u118 118),Z1500,Z1500⟩,⟨Z2504,(R Z7341 u118 118),Z2504,Z2504⟩,Z3886⟩,⟨⟨(R u79 Z751 79),(R Z5405 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z6831,Z1873,Z1873⟩,⟨(R (R Z3175 u117 117) u121 121),(R (R Z7651 u98 98) u122 122),(R (R Z3175 u117 117) u121 121),(R (R Z3175 u117 117) u121 121)⟩,Z4864⟩⟩,⟨⟨⟨Z174,(R (R Z5025 u76 76) u102 102),Z174,Z174⟩,⟨(R u87 Z1168 87),(R (R Z5758 u102 102) u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2084,(R Z7046 u82 82),Z2084,Z2084⟩,⟨Z3465,(R (R (R Z7836 u44 44) u108 108) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z390,(R Z5161 u102 102),Z390,Z390⟩,⟨(R Z1389 u95 95),(R (R Z6083 u44 44) u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2355,(R Z7215 u82 82),Z2355,Z2355⟩,Z3722⟩,⟨⟨(R u79 Z658 79),Z5299,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1535,(R Z6714 u82 82),Z1535,Z1535⟩,⟨Z2768,(R Z7424 u98 98),Z2768,Z2768⟩,Z4758⟩,⟨⟨(R u79 Z788 79),(R (R Z5529 u90 90) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,(R (R Z6864 u44 44) u108 108),Z1931,Z1931⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R (R Z7680 u44 44) u108 108) u118 118),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4931 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z960 87),(R Z5566 u90 90),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2002,(R Z6930 u118 118),Z2002,Z2002⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7732 u118 118) u122 122),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z5063,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,(R Z5802 u102 102),Z1260,Z1260⟩,⟨Z2154,Z7111,Z2154,Z2154⟩,Z3566⟩,⟨⟨(R u65 Z450 65),Z5200,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1412 32),(R (R Z6276 u44 44) u108 108),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2384,(R Z7244 u82 82),Z2384,Z2384⟩,Z3810⟩,⟨⟨Z709,Z5342,Z709,Z709⟩,⟨(R Z1737 u50 50),(R Z6753 u82 82),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R Z2990 u50 50),Z7581,(R Z2990 u50 50),(R Z2990 u50 50)⟩,Z4792⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4950 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5608 u102 102),Z1023,Z1023⟩,⟨Z2037,(R Z6993 u98 98),Z2037,Z2037⟩,⟨Z3322,(R (R (R Z7759 u44 44) u98 98) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z287,Z5083,Z287,Z287⟩,⟨Z1298,(R Z5825 u120 120),Z1298,Z1298⟩,⟨(R Z2238 u108 108),(R (R Z7140 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3618⟩,⟨⟨Z512,Z5237,Z512,Z512⟩,⟨Z1479,(R (R (R Z6551 u44 44) u98 98) u108 108),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7270 u82 82) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3866⟩,⟨⟨(R u15 Z727 15),(R Z5382 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1819,(R Z6808 u98 98),Z1819,Z1819⟩,⟨(R u116 Z3106 116),Z7635,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4823 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4993 u76 76) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z5675 u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2053,(R (R Z7027 u44 44) u108 108),Z2053,Z2053⟩,⟨Z3433,(R (R (R Z7810 u44 44) u108 108) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z5134,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1362 u31 31),(R Z5963 u82 82),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2340,(R Z7169 u122 122),Z2340,Z2340⟩,Z3677⟩,⟨⟨Z618,(R Z5278 u102 102),Z618,Z618⟩,⟨Z1506,(R Z6651 u122 122),Z1506,Z1506⟩,⟨(R (R u49 Z2524 49) u50 50),(R Z7353 u98 98),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,(R Z4735 u76 76)⟩,⟨⟨Z758,(R Z5412 u120 120),Z758,Z758⟩,⟨Z1896,(R Z6839 u98 98),Z1896,Z1896⟩,⟨Z3194,(R Z7658 u118 118),Z3194,Z3194⟩,(R Z4868 u102 102)⟩⟩,⟨⟨⟨Z186,(R Z5032 u76 76),Z186,Z186⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5776 u120 120),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2113,(R Z7058 u98 98),Z2113,Z2113⟩,⟨Z3491,(R (R (R (R Z7848 u44 44) u108 108) u118 118) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R Z400 u88 88),(R Z5169 u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z6100 u122 122),Z1394,Z1394⟩,⟨Z2359,(R Z7220 u82 82),Z2359,Z2359⟩,Z3737⟩,⟨⟨Z671,(R Z5304 u120 120),Z671,Z671⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6721 u98 98),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2778 u50 50),(R Z7444 u98 98),(R Z2778 u50 50),(R Z2778 u50 50)⟩,Z4768⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5547 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1935,(R (R (R Z6877 u44 44) u108 108) u122 122),Z1935,Z1935⟩,⟨(R u63 Z3234 63),(R Z7690 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4904 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4936 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5570 u90 90),Z973,Z973⟩,⟨Z2009,(R Z6972 u98 98),Z2009,Z2009⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7739 u98 98) u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z244,Z5068,Z244,Z244⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z5806 u102 102),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2169,(R Z7117 u122 122),Z2169,Z2169⟩,Z3578⟩,⟨⟨Z472,Z5204,Z472,Z472⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6408,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2393,(R (R Z7249 u82 82) u98 98),Z2393,Z2393⟩,Z3829⟩,⟨⟨Z713,(R Z5349 u120 120),Z713,Z713⟩,⟨Z1772,(R (R Z6762 u82 82) u118 118),Z1772,Z1772⟩,⟨(R u63 Z3024 63),(R (R (R Z7592 u44 44) u98 98) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4796 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4969 u76 76) u90 90),Z88,Z88⟩,⟨(R u87 Z1051 87),(R Z5619 u102 102),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2041,(R (R Z6999 u98 98) u118 118),Z2041,Z2041⟩,⟨Z3328,(R (R Z7765 u98 98) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R Z296 u102 102),Z5087,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1302,(R Z5840 u120 120),Z1302,Z1302⟩,⟨Z2300,(R Z7150 u118 118),Z2300,Z2300⟩,Z3633⟩,⟨⟨(R u79 Z550 79),(R Z5244 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z6580,Z1491,Z1491⟩,⟨(R Z2476 u44 44),(R (R Z7277 u82 82) u122 122),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3875⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5387 u102 102) u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6818,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 Z3125 63),(R Z7641 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4829 u102 102)⟩⟩,⟨⟨⟨Z159,(R Z5014 u76 76),Z159,Z159⟩,⟨Z1095,(R Z5679 u102 102),Z1095,Z1095⟩,⟨Z2074,(R (R Z7036 u118 118) u122 122),Z2074,Z2074⟩,⟨Z3452,(R (R Z7823 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u24 Z365 24),(R Z5148 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1369,(R (R Z6012 u44 44) u108 108),Z1369,Z1369⟩,⟨Z2345,(R (R Z7178 u82 82) u98 98),Z2345,Z2345⟩,Z3690⟩,⟨⟨(R u15 Z622 15),(R Z5283 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1512 32),(R Z6668 u118 118),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u116 (R u114 Z2689 114) 116),(R (R Z7360 u98 98) u118 118),(R u116 (R u114 Z2689 114) 116),(R u116 (R u114 Z2689 114) 116)⟩,(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R u15 Z762 15),(R (R Z5512 u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R Z6846 u98 98) u118 118),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,⟨Z3201,(R Z7665 u118 118),Z3201,Z3201⟩,(R Z4872 u102 102)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5039 u76 76) u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1195 24),(R Z5787 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2131 u97 97),Z7095,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3498⟩,⟨⟨(R Z404 u88 88),Z5176,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u32 Z1399 32),(R (R Z6152 u44 44) u108 108),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2363,(R (R Z7226 u82 82) u122 122),Z2363,Z2363⟩,Z3746⟩,⟨⟨Z692,Z5309,Z692,Z692⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6731 u82 82),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u24 Z2874 24),Z7454,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z4776⟩,⟨⟨(R Z887 u50 50),(R (R Z5551 u90 90) u102 102),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1939,Z6893,Z1939,Z1939⟩,⟨(R u63 Z3239 63),(R Z7703 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4912 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4942 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z982 24),(R (R Z5578 u90 90) u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2029,(R (R Z6977 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u63 Z3272 63),(R (R Z7746 u98 98) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z270,Z5072,Z270,Z270⟩,⟨Z1290,(R (R Z5811 u102 102) u120 120),Z1290,Z1290⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R Z7127 u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,Z3593⟩,⟨⟨Z484,(R Z5222 u90 90),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6432 u44 44) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),(R (R (R Z7255 u82 82) u98 98) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3847⟩,⟨⟨Z717,(R Z5373 u102 102),Z717,Z717⟩,⟨Z1796,(R (R Z6774 u44 44) u108 108),Z1796,Z1796⟩,⟨(R u127 Z3051 127),(R Z7604 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4814 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z5623 u102 102),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z2045,Z7009,Z2045,Z2045⟩,⟨Z3375,(R (R Z7777 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z300,(R Z5111 u90 90),Z300,Z300⟩,⟨Z1306,(R Z5850 u120 120),Z1306,Z1306⟩,⟨Z2326,(R Z7156 u118 118),Z2326,Z2326⟩,Z3641⟩,⟨⟨(R u79 Z557 79),Z5254,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u95 95),(R Z6595 u118 118),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2495,(R (R Z7288 u82 82) u118 118),Z2495,Z2495⟩,Z3880⟩,⟨⟨(R u79 Z746 79),(R Z5394 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u116 Z1854 116),(R (R Z6824 u44 44) u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u63 Z3140 63),(R Z7646 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4859 u102 102)⟩⟩,⟨⟨⟨Z165,(R (R Z5021 u76 76) u102 102),Z165,Z165⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5702 u120 120),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7042 u82 82),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3458,(R Z7829 u122 122),Z3458,Z3458⟩⟩,⟨⟨Z375,(R Z5157 u102 102),Z375,Z375⟩,⟨Z1376,(R Z6036 u82 82),Z1376,Z1376⟩,⟨Z2350,(R Z7191 u82 82),Z2350,Z2350⟩,Z3708⟩,⟨⟨(R u79 Z647 79),Z5294,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1516 32),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2707 49),(R Z7375 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4750 u76 76)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5522 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1927,(R Z6854 u118 118),Z1927,Z1927⟩,⟨Z3219,(R Z7672 u122 122),Z3219,Z3219⟩,Z4876⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5051 u76 76) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5792 u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2136,Z7099,Z2136,Z2136⟩,Z3517⟩,⟨⟨(R u1 Z426 1),Z5186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R Z6200 u82 82),Z1403,Z1403⟩,⟨Z2367,(R Z7230 u82 82),Z2367,Z2367⟩,Z3760⟩,⟨⟨Z696,(R Z5327 u90 90),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6738 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2921 49),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4781 u120 120)⟩,⟨⟨Z925,(R (R Z5555 u90 90) u102 102),Z925,Z925⟩,⟨Z1943,(R (R Z6907 u82 82) u98 98),Z1943,Z1943⟩,⟨(R u127 Z3249 127),(R (R Z7713 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4919 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4927 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z948 87),(R Z5562 u90 90),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1998,(R (R Z6915 u82 82) u118 118),Z1998,Z1998⟩,⟨(R u127 Z3255 127),(R (R (R Z7726 u44 44) u108 108) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z225 65),Z5057,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5799 u102 102) u120 120),Z1235,Z1235⟩,⟨Z2145,Z7107,Z2145,Z2145⟩,Z3553⟩,⟨⟨(R u65 Z446 65),Z5196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z6236,Z1408,Z1408⟩,⟨Z2378,(R (R Z7237 u82 82) u122 122),Z2378,Z2378⟩,Z3765⟩,⟨⟨Z706,(R (R Z5337 u90 90) u120 120),Z706,Z706⟩,⟨Z1734,(R Z6747 u122 122),Z1734,Z1734⟩,⟨Z2981,(R (R Z7573 u44 44) u108 108),Z2981,Z2981⟩,Z4789⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4947 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1006 116),(R (R Z5585 u90 90) u120 120),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2034,Z6984,Z2034,Z2034⟩,⟨(R u127 Z3296 127),(R (R (R Z7754 u44 44) u98 98) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z281,Z5080,Z281,Z281⟩,⟨Z1295,(R Z5816 u102 102),Z1295,Z1295⟩,⟨Z2235,(R Z7133 u98 98),Z2235,Z2235⟩,Z3615⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5231 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1471 u31 31),Z6512,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7265 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3861⟩,⟨⟨Z722,(R Z5379 u120 120),Z722,Z722⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6791 u118 118),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7629 u122 122),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4984 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R Z5669 u120 120),Z1086,Z1086⟩,⟨Z2050,(R (R Z7017 u44 44) u108 108),Z2050,Z2050⟩,⟨Z3418,Z7799,Z3418,Z3418⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z5128,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1314,(R Z5870 u120 120),Z1314,Z1314⟩,⟨Z2331,(R (R Z7163 u44 44) u108 108),Z2331,Z2331⟩,Z3661⟩,⟨⟨(R Z589 u44 44),Z5273,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1501 32),(R Z6624 u118 118),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2505 u108 108),Z7345,(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R (R Z4409 u90 90) u120 120)⟩,⟨⟨(R u79 Z753 79),Z5408,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1892,(R (R Z6834 u44 44) u108 108),Z1892,Z1892⟩,⟨Z3177,Z7652,Z3177,Z3177⟩,(R Z4865 u120 120)⟩⟩,⟨⟨⟨Z177,(R (R (R Z5026 u76 76) u102 102) u120 120),Z177,Z177⟩,⟨(R u87 Z1171 87),Z5764,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2104,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2104,Z2104⟩,⟨Z3467,(R Z7839 u122 122),Z3467,Z3467⟩⟩,⟨⟨Z392,(R (R Z5162 u102 102) u120 120),Z392,Z392⟩,⟨(R Z1390 u95 95),(R (R Z6084 u44 44) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2356,(R Z7216 u82 82),Z2356,Z2356⟩,Z3724⟩,⟨⟨(R u79 Z659 79),(R Z5300 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z6718,Z1536,Z1536⟩,⟨Z2773,(R (R Z7429 u44 44) u108 108),Z2773,Z2773⟩,(R Z4759 u102 102)⟩,⟨⟨(R u79 Z793 79),(R Z5530 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,Z6865,Z1932,Z1932⟩,⟨(R (R Z3229 u118 118) u122 122),(R (R (R Z7681 u44 44) u108 108) u122 122),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩,(R Z4898 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4933 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z967 u81 81) u115 115),(R Z5567 u90 90),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2004,(R (R Z6966 u44 44) u108 108),Z2004,Z2004⟩,⟨(R u63 Z3265 63),(R Z7733 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5064 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R Z5803 u102 102),Z1273,Z1273⟩,⟨Z2155,Z7112,Z2155,Z2155⟩,Z3572⟩,⟨⟨(R u65 Z452 65),Z5201,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1413 32),Z6300,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2386,(R (R Z7246 u82 82) u118 118),Z2386,Z2386⟩,Z3813⟩,⟨⟨Z710,(R Z5343 u102 102),Z710,Z710⟩,⟨Z1765,(R (R Z6754 u82 82) u98 98),Z1765,Z1765⟩,⟨Z3018,(R (R Z7583 u44 44) u108 108),Z3018,Z3018⟩,Z4793⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4951 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1045 u23 23),Z5613,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2038,(R Z6994 u98 98),Z2038,Z2038⟩,⟨Z3324,(R (R (R (R Z7761 u44 44) u98 98) u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z290,Z5084,Z290,Z290⟩,⟨Z1299,(R Z5832 u120 120),Z1299,Z1299⟩,⟨(R Z2240 u108 108),(R Z7144 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3619⟩,⟨⟨(R u15 Z518 15),(R Z5238 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1481,(R (R (R Z6552 u44 44) u98 98) u108 108),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3868⟩,⟨⟨(R u15 Z731 15),(R Z5384 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R (R Z6813 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u116 Z3115 116),Z7636,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4995 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),(R Z5676 u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2061,(R (R (R Z7029 u44 44) u108 108) u118 118),Z2061,Z2061⟩,⟨Z3434,(R Z7813 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z353,(R Z5135 u120 120),Z353,Z353⟩,⟨(R Z1363 u31 31),Z5999,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2342,(R (R Z7172 u118 118) u122 122),Z2342,Z2342⟩,Z3680⟩,⟨⟨(R u15 Z619 15),(R Z5280 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1507,(R (R Z6655 u44 44) u108 108),Z1507,Z1507⟩,⟨(R u49 Z2610 49),(R Z7354 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u15 Z759 15),Z5414,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z6840 u98 98),Z1912,Z1912⟩,⟨Z3195,Z7660,Z3195,Z3195⟩,(R Z4869 u102 102)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5033 u76 76) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5780 u120 120),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2116,Z7060,Z2116,Z2116⟩,Z3493⟩,⟨⟨Z401,Z5173,Z401,Z401⟩,⟨(R u32 Z1395 32),(R Z6103 u82 82),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2360,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2360,Z2360⟩,Z3739⟩,⟨⟨Z676,Z5306,Z676,Z676⟩,⟨(R (R Z1549 u90 90) u96 96),Z6727,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2806,(R Z7446 u98 98),Z2806,Z2806⟩,(R Z4770 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5548 u90 90) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1936,(R (R Z6883 u118 118) u122 122),Z1936,Z1936⟩,⟨(R u63 Z3235 63),(R (R (R Z7692 u44 44) u98 98) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4905 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4938 u76 76) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z975 24),(R Z5571 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2016,Z6973,Z2016,Z2016⟩,⟨(R u63 Z3269 63),(R Z7741 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z247,Z5069,Z247,Z247⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z5807 u102 102),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z7120,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,Z3579⟩,⟨⟨Z475,(R Z5205 u120 120),Z475,Z475⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6416,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),(R (R Z7250 u82 82) u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3830⟩,⟨⟨Z714,Z5350,Z714,Z714⟩,⟨Z1787,(R (R Z6763 u82 82) u122 122),Z1787,Z1787⟩,⟨(R u63 Z3025 63),(R (R Z7595 u98 98) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4797⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1052 87),(R Z5620 u102 102),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2042,(R (R Z7000 u98 98) u122 122),Z2042,Z2042⟩,⟨Z3351,(R (R (R Z7768 u98 98) u118 118) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R Z297 u102 102),(R Z5103 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1303,(R Z5844 u120 120),Z1303,Z1303⟩,⟨Z2317,(R Z7151 u122 122),Z2317,Z2317⟩,Z3635⟩,⟨⟨(R u79 Z551 79),Z5245,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R (R Z6583 u44 44) u108 108),Z1492,Z1492⟩,⟨(R Z2477 u44 44),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3877⟩,⟨⟨(R u79 Z742 79),(R Z5388 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6819 u98 98),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u63 Z3126 63),(R Z7642 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4839⟩⟩,⟨⟨⟨Z161,(R Z5017 u76 76),Z161,Z161⟩,⟨Z1110,Z5689,Z1110,Z1110⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7037 u82 82),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3454,(R (R (R Z7825 u44 44) u108 108) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z366,Z5149,Z366,Z366⟩,⟨Z1370,Z6015,Z1370,Z1370⟩,⟨Z2347,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2347,Z2347⟩,Z3691⟩,⟨⟨(R u15 Z634 15),(R Z5284 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1513 32),(R (R Z6675 u44 44) u108 108),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u116 Z2693 116),(R (R Z7361 u98 98) u122 122),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4744 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z5514 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R Z6847 u98 98) u122 122),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,⟨Z3202,Z7667,Z3202,Z3202⟩,(R (R Z4873 u102 102) u120 120)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z5040 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5789 u102 102),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7096,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3500⟩,⟨⟨Z406,Z5177,Z406,Z406⟩,⟨(R u32 Z1400 32),(R Z6163 u118 118),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2364,(R Z7227 u82 82),Z2364,Z2364⟩,Z3756⟩,⟨⟨Z693,(R Z5310 u120 120),Z693,Z693⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6732,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u24 Z2875 24),(R Z7459 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z4777⟩,⟨⟨(R Z888 u50 50),(R (R Z5552 u90 90) u102 102),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1940,(R (R Z6896 u44 44) u108 108),Z1940,Z1940⟩,⟨(R u63 Z3241 63),Z7705,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4914 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4943 u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R Z5579 u90 90),Z984,Z984⟩,⟨Z2030,Z6978,Z2030,Z2030⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7747 u98 98) u122 122),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z271,(R Z5074 u90 90),Z271,Z271⟩,⟨Z1291,(R Z5812 u102 102),Z1291,Z1291⟩,⟨(R Z2212 u44 44),(R Z7129 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3595⟩,⟨⟨Z492,(R Z5223 u90 90),Z492,Z492⟩,⟨Z1447,(R Z6444 u118 118),Z1447,Z1447⟩,⟨(R Z2400 u102 102),(R (R (R Z7256 u82 82) u98 98) u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3848⟩,⟨⟨Z718,Z5374,Z718,Z718⟩,⟨Z1798,(R Z6777 u118 118),Z1798,Z1798⟩,⟨(R u127 Z3063 127),(R Z7610 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4816 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4977 u76 76) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R Z5624 u102 102),Z1076,Z1076⟩,⟨Z2046,(R (R Z7011 u44 44) u108 108),Z2046,Z2046⟩,⟨Z3376,(R Z7780 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5112 u90 90) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,(R Z5851 u120 120),Z1307,Z1307⟩,⟨Z2327,(R Z7157 u122 122),Z2327,Z2327⟩,Z3642⟩,⟨⟨(R Z562 u76 76),(R Z5255 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1496 u95 95),Z6608,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2501 u108 108),(R (R Z7289 u82 82) u122 122),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3881⟩,⟨⟨(R u79 Z747 79),Z5395,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 Z1863 116),Z6825,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u127 Z3153 127),(R (R (R Z7647 u44 44) u98 98) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4860⟩⟩,⟨⟨⟨Z166,(R (R Z5022 u76 76) u102 102),Z166,Z166⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5706 u120 120),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2081 u120 120),(R (R Z7043 u82 82) u98 98),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3460,(R (R Z7832 u118 118) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z380,(R Z5158 u102 102),Z380,Z380⟩,⟨Z1381,Z6052,Z1381,Z1381⟩,⟨Z2351,(R Z7195 u82 82),Z2351,Z2351⟩,Z3710⟩,⟨⟨(R u79 Z648 79),(R Z5295 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R (R (R Z6687 u44 44) u108 108) u122 122),Z1518,Z1518⟩,⟨(R u49 Z2719 49),(R Z7381 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4751⟩,⟨⟨(R u15 Z767 15),(R (R Z5523 u90 90) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1928,Z6856,Z1928,Z1928⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R Z7673 u44 44) u108 108),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩,Z4879⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5052 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5793 u102 102) u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2141,Z7100,Z2141,Z2141⟩,Z3521⟩,⟨⟨(R u65 Z434 65),(R Z5187 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z6212 u82 82),Z1404,Z1404⟩,⟨Z2368,(R Z7231 u82 82),Z2368,Z2368⟩,Z3761⟩,⟨⟨Z697,(R Z5330 u90 90),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6740,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2930 49),(R (R Z7488 u118 118) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4782⟩,⟨⟨Z926,(R (R (R Z5556 u90 90) u102 102) u120 120),Z926,Z926⟩,⟨Z1944,(R Z6908 u82 82),Z1944,Z1944⟩,⟨(R u127 Z3250 127),Z7714,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4920 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4928 u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z949 87),(R (R Z5563 u90 90) u120 120),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1999,(R Z6922 u98 98),Z1999,Z1999⟩,⟨(R u127 Z3257 127),(R Z7728 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5059 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,(R Z5800 u102 102),Z1236,Z1236⟩,⟨Z2146,(R Z7108 u98 98),Z2146,Z2146⟩,Z3560⟩,⟨⟨(R u65 Z447 65),Z5198,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z6260,Z1410,Z1410⟩,⟨Z2380,(R Z7241 u82 82),Z2380,Z2380⟩,Z3769⟩,⟨⟨Z707,(R Z5338 u90 90),Z707,Z707⟩,⟨(R Z1735 u50 50),(R Z6751 u82 82),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2984,(R Z7576 u118 118),Z2984,Z2984⟩,(R Z4790 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4948 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1016 116),(R Z5586 u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2035,Z6985,Z2035,Z2035⟩,⟨Z3317,(R Z7755 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z284,Z5081,Z284,Z284⟩,⟨Z1296,Z5819,Z1296,Z1296⟩,⟨(R Z2236 u108 108),(R (R Z7135 u98 98) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3616⟩,⟨⟨(R Z510 u90 90),(R (R Z5232 u90 90) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1473 u31 31),(R (R Z6515 u44 44) u108 108),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3863⟩,⟨⟨Z723,Z5380,Z723,Z723⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6792 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7632 u118 118) u122 122),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,(R Z4821 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4988 u76 76) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R Z5673 u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2051,Z7018,Z2051,Z2051⟩,⟨Z3420,(R Z7801 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z341 79),(R Z5129 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,Z5955,Z1341,Z1341⟩,⟨Z2338,(R (R (R Z7165 u44 44) u108 108) u118 118),Z2338,Z2338⟩,Z3668⟩,⟨⟨(R Z590 u44 44),(R Z5274 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1503 32),(R (R Z6635 u44 44) u108 108),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2514 49),Z7346,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z4733 u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z5409 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1893,Z6835,Z1893,Z1893⟩,⟨Z3186,Z7653,Z3186,Z3186⟩,Z4866⟩⟩,⟨⟨⟨Z179,(R (R Z5027 u76 76) u102 102),Z179,Z179⟩,⟨(R u87 Z1174 87),(R Z5765 u120 120),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2107,(R (R Z7051 u82 82) u118 118),Z2107,Z2107⟩,⟨Z3488,(R (R (R Z7844 u44 44) u108 108) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z394,(R Z5163 u102 102),Z394,Z394⟩,⟨(R Z1392 u95 95),(R Z6095 u118 118),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2357,(R (R Z7217 u82 82) u98 98),Z2357,Z2357⟩,Z3733⟩,⟨⟨(R u79 Z660 79),Z5302,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1546,Z6719,Z1546,Z1546⟩,⟨(R Z2775 u50 50),(R Z7432 u118 118),(R Z2775 u50 50),(R Z2775 u50 50)⟩,Z4761⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5531 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1933,(R Z6867 u118 118),Z1933,Z1933⟩,⟨(R u63 Z3232 63),(R Z7683 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4901 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4934 u76 76) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z5568 u90 90),Z970,Z970⟩,⟨Z2006,(R Z6969 u118 118),Z2006,Z2006⟩,⟨(R u63 Z3266 63),(R Z7734 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z238 65),Z5066,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5804 u102 102) u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2156,(R (R Z7113 u44 44) u108 108),Z2156,Z2156⟩,Z3574⟩,⟨⟨Z459,Z5202,Z459,Z459⟩,⟨Z1414,Z6328,Z1414,Z1414⟩,⟨Z2387,(R (R Z7247 u82 82) u122 122),Z2387,Z2387⟩,Z3823⟩,⟨⟨Z711,Z5347,Z711,Z711⟩,⟨Z1770,(R Z6757 u82 82),Z1770,Z1770⟩,⟨(R u63 Z3019 63),Z7584,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4966 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u23 23),(R Z5614 u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2039,(R (R (R Z6996 u44 44) u98 98) u108 108),Z2039,Z2039⟩,⟨Z3326,(R (R (R (R Z7762 u44 44) u98 98) u108 108) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z294,(R Z5085 u120 120),Z294,Z294⟩,⟨Z1300,(R Z5835 u120 120),Z1300,Z1300⟩,⟨Z2241,Z7145,Z2241,Z2241⟩,Z3620⟩,⟨⟨(R u15 Z519 15),Z5240,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,Z6571,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7274 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3873⟩,⟨⟨(R u15 Z732 15),(R Z5385 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1825,(R Z6816 u118 118),Z1825,Z1825⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7638 u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R Z4825 u90 90)⟩⟩,⟨⟨⟨Z139,(R Z5000 u76 76),Z139,Z139⟩,⟨(R u24 Z1092 24),(R (R Z5677 u102 102) u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2063,(R (R (R Z7030 u44 44) u108 108) u122 122),Z2063,Z2063⟩,⟨Z3437,(R (R Z7817 u118 118) u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u24 Z356 24),Z5136,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1364 u31 31),Z6007,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2343,(R Z7176 u82 82),Z2343,Z2343⟩,Z3683⟩,⟨⟨(R u15 Z620 15),(R Z5281 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,(R (R Z6656 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u116 (R u114 Z2687 114) 116),(R Z7355 u98 98),(R u116 (R u114 Z2687 114) 116),(R u116 (R u114 Z2687 114) 116)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z5415 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R Z6841 u98 98),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,⟨Z3199,(R (R Z7662 u44 44) u108 108),Z3199,Z3199⟩,(R Z4870 u102 102)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5034 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5783 u120 120),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2122,Z7061,Z2122,Z2122⟩,Z3495⟩,⟨⟨(R Z402 u88 88),Z5174,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1397,Z6136,Z1397,Z1397⟩,⟨Z2361,(R Z7223 u82 82),Z2361,Z2361⟩,Z3741⟩,⟨⟨Z682,(R Z5307 u120 120),Z682,Z682⟩,⟨(R Z1550 u96 96),(R Z6729 u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u63 Z2814 63),(R (R Z7451 u98 98) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4774⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5549 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,⟨(R u63 Z3237 63),(R Z7693 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4907 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4939 u76 76),Z35,Z35⟩,⟨(R u24 Z976 24),(R (R Z5574 u90 90) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2027,Z6974,Z2027,Z2027⟩,⟨(R u63 Z3270 63),(R (R (R Z7743 u44 44) u98 98) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z256,(R Z5070 u120 120),Z256,Z256⟩,⟨(R (R Z1287 u81 81) u121 121),(R (R Z5808 u102 102) u120 120),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z7121,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,Z3589⟩,⟨⟨Z478,Z5206,Z478,Z478⟩,⟨(R (R Z1444 u76 76) u90 90),Z6420,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2397,(R (R (R (R Z7252 u44 44) u82 82) u98 98) u108 108),Z2397,Z2397⟩,Z3831⟩,⟨⟨Z715,(R Z5360 u120 120),Z715,Z715⟩,⟨Z1788,(R Z6769 u98 98),Z1788,Z1788⟩,⟨(R u63 Z3037 63),(R (R Z7596 u98 98) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4798⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4972 u76 76) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1057,(R Z5621 u102 102),Z1057,Z1057⟩,⟨Z2043,Z7002,Z2043,Z2043⟩,⟨Z3352,Z7769,Z3352,Z3352⟩⟩,⟨⟨(R Z298 u102 102),(R Z5105 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1304,(R Z5847 u120 120),Z1304,Z1304⟩,⟨Z2318,(R (R Z7153 u44 44) u108 108),Z2318,Z2318⟩,Z3637⟩,⟨⟨(R u79 Z555 79),(R Z5249 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R (R Z6584 u44 44) u108 108),Z1493,Z1493⟩,⟨Z2478,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z2478,Z2478⟩,Z3878⟩,⟨⟨(R u79 Z743 79),(R Z5389 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1850 116),Z6821,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u63 Z3127 63),(R Z7644 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4840 u102 102)⟩⟩,⟨⟨⟨Z162,(R (R Z5018 u76 76) u120 120),Z162,Z162⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5690 u120 120),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2078 u102 102),(R Z7040 u82 82),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3455,(R (R (R Z7826 u44 44) u108 108) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u24 Z369 24),Z5150,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1371,(R Z6023 u118 118),Z1371,Z1371⟩,⟨Z2348,(R (R Z7186 u82 82) u118 118),Z2348,Z2348⟩,Z3697⟩,⟨⟨(R u79 Z645 79),Z5288,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1514 32),(R (R Z6676 u44 44) u108 108),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R u116 (R Z2698 u115 115) 116) u120 120),(R Z7368 u118 118),(R (R u116 (R Z2698 u115 115) 116) u120 120),(R (R u116 (R Z2698 u115 115) 116) u120 120)⟩,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5518 u90 90) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6849,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3203,(R (R Z7668 u44 44) u108 108),Z3203,Z3203⟩,(R Z4874 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5045 u76 76),Z194,Z194⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5790 u102 102),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7097 u98 98),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3505⟩,⟨⟨(R u1 Z414 1),Z5183,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1401 32),(R Z6176 u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2365,(R (R Z7228 u82 82) u98 98),Z2365,Z2365⟩,Z3758⟩,⟨⟨Z694,(R Z5311 u120 120),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6735,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2880 u52 52),(R Z7460 u122 122),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z4779⟩,⟨⟨(R Z889 u50 50),(R (R Z5553 u90 90) u102 102),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1941,(R Z6899 u118 118),Z1941,Z1941⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7708,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,(R Z4917 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4944 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z987 24),(R (R Z5581 u90 90) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2031,(R Z6980 u118 118),Z2031,Z2031⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z273,Z5075,Z273,Z273⟩,⟨Z1292,(R Z5813 u102 102),Z1292,Z1292⟩,⟨(R Z2214 u44 44),(R Z7130 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3596⟩,⟨⟨Z503,(R Z5225 u90 90),Z503,Z503⟩,⟨(R Z1468 u31 31),Z6451,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2401,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2401,Z2401⟩,Z3854⟩,⟨⟨Z719,Z5375,Z719,Z719⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6778 u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z3071,(R Z7617 u122 122),Z3071,Z3071⟩,(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4978 u76 76) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1077 24),(R Z5635 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2047,Z7012,Z2047,Z2047⟩,⟨Z3380,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z331 79),(R Z5113 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1308,Z5853,Z1308,Z1308⟩,⟨Z2328,(R (R Z7158 u44 44) u108 108),Z2328,Z2328⟩,Z3649⟩,⟨⟨Z579,Z5256,Z579,Z579⟩,⟨(R Z1497 u95 95),(R (R Z6611 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2502 u108 108),(R (R (R Z7292 u82 82) u118 118) u122 122),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3882⟩,⟨⟨(R u79 Z748 79),(R Z5400 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6827 u118 118),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u127 Z3154 127),(R Z7648 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4862⟩⟩,⟨⟨⟨Z167,(R (R Z5023 u76 76) u102 102),Z167,Z167⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z5753 u102 102),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7044 u82 82),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3462,(R (R Z7833 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z383,(R Z5159 u102 102),Z383,Z383⟩,⟨Z1382,Z6060,Z1382,Z1382⟩,⟨Z2352,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2352,Z2352⟩,Z3716⟩,⟨⟨(R u79 Z656 79),Z5296,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R (R (R Z6688 u44 44) u108 108) u122 122),Z1519,Z1519⟩,⟨Z2756,(R Z7382 u122 122),Z2756,Z2756⟩,Z4752⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5525 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1929,(R (R Z6858 u44 44) u108 108),Z1929,Z1929⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7677 u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩,(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5054 u76 76) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1201 24),(R Z5795 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2142,(R (R Z7102 u44 44) u108 108),Z2142,Z2142⟩,Z3524⟩,⟨⟨(R u65 Z437 65),Z5189,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1405 32),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2369,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2369,Z2369⟩,Z3762⟩,⟨⟨Z702,(R (R Z5331 u90 90) u102 102),Z702,Z702⟩,⟨Z1723,(R (R Z6743 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u49 Z2932 49),Z7567,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4783⟩,⟨⟨(R Z938 u23 23),(R (R Z5557 u90 90) u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1946,(R Z6909 u82 82),Z1946,Z1946⟩,⟨(R u127 Z3251 127),(R Z7716 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4921 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26521 ok26521)
