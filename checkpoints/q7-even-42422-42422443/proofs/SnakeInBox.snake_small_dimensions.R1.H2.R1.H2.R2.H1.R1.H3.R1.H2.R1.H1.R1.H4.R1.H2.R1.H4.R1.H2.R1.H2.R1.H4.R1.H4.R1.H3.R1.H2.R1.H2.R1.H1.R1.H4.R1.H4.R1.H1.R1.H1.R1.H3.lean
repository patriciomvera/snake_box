import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s26313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 981877085260431400) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712331) (lf 105014366765092) (lf 1712331) (lf 1712331)) (node (lf 1957999) (lf 747687701855387684) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 1008919577168183374) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 7084387489496965791790) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610195) (lf 1098981670956818492) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950812216) (lf 1044932977064607794) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237127) (lf 100063074762768) (lf 1237127) (lf 1237127)) (node (lf 31339772796967) (lf 9298023806540972556346) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 8117306057544056471560) (lf 1810525) (lf 1810525)) (node (lf 1827007) (lf 1098986069003272260) (lf 1827007) (lf 1827007))) (node (node (lf 1269903) (lf 1116978477548339228) (lf 1269903) (lf 1269903)) (node (lf 139100906021037) (lf 666607518017028104) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876131) (lf 846753701665669132) (lf 1876131) (lf 1876131)) (lf 3359035))) (node (node (node (lf 1335435) (lf 105564055535632) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 837764092583641132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990906280788394124) (lf 860285396503117862) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443662547) (lf 846766893926121508) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 1008892084880637968) (lf 10537246853) (lf 10537246853)) (node (lf 3020234769) (lf 1008901981559586862) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045589) (lf 111063492919370) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 1044938474622779448) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 981901273039798288) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 1008911877164236864) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 8117414143935113560072) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 9003056058540317540434) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813469) (lf 9150566931048665137180) (lf 15100813469) (lf 15100813469)) (node (lf 1564855) (lf 860277698176778252) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 92369915904040) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 8265006130714777223212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465169) (lf 882810541734133802) (lf 5436465169) (lf 5436465169)) (node (lf 112434676543674628493180980) (lf 8560226089090658467876) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5435957257) (lf 1134999473395925008) (lf 5435957257) (lf 5435957257)) (node (lf 92487031319406406334308386) (lf 1008911876090232884) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1098995421161226388) (lf 1044957723190165586) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599005) (lf 990907372917112888) (lf 16980599005) (lf 16980599005))) (node (node (lf 51131384569877) (lf 138546787516432) (lf 51131384569877) (lf 51131384569877)) (node (lf 102816351084699) (lf 9298140911126400680014) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 9003056017858387312648) (lf 16980353181) (lf 16980353181)) (lf 3178773)) (node (node (lf 88255274378863047984037892) (lf 783718701655769128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909071) (lf 936825694683004940) (lf 15503909071) (lf 15503909071)) (node (lf 2023655) (lf 945837291111645204) (lf 2023655) (lf 2023655)) (lf 3424599))) (node (node (node (lf 1237127) (lf 1008901984982138926) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 1116987273641852972) (lf 103915460059301) (lf 103915460059301)) (node (lf 102158438020456222074355730) (lf 105015977410616) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 6936777505910978658346) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 954858784151683088) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 1135030259721961524) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769429) (lf 6272523563778688778248) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007711) (lf 9002947960054632546364) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 774704905331245084) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977645) (lf 1008923971792142422) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471083827036192) (lf 765688906225369100) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3211559)) (node (node (lf 100617059377319) (lf 8264979106917989695528) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159817) (lf 882810540257738772) (lf 7047159817) (lf 7047159817)) (node (lf 1958123) (lf 8560172037099036901396) (lf 1958123) (lf 1958123)) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 1116985074618597416) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810635) (lf 909832139095752740) (lf 1810635) (lf 1810635)) (node (lf 16040911055) (lf 8560036937906308562980) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 1008923975214694486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 7822284274044454305838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 936856481008582724) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284712) (lf 7674728338052042227762) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 1135009369000722448) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 8265105217603160948794) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 8560036922513145774088) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 9002947967751213940810) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 9297996768450533867548) (lf 1564823) (lf 1564823)) (node (lf 139101174472861) (lf 882810539452432392) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 936825694213242892) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 872488965) (lf 119857706909712) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 94565516607532) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879407095822) (lf 909832139229970470) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16846315731) (lf 1044925280483213348) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 774711497837576208) (lf 1171471) (lf 1171471)) (node (lf 7583670289) (lf 1135002771931398190) (lf 7583670289) (lf 7583670289)) (node (lf 134705007206611) (lf 1044957722653294666) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 107758045659192) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 1135023662652096528) (lf 10537361555) (lf 10537361555)) (node (lf 11511056563710617616424) (lf 1135012667536048192) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980353243) (lf 7748515291257270468616) (lf 16980353243) (lf 16980353243)) (lf 3252619)) (node (node (lf 303139) (lf 1134992876326748188) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241696) (lf 860280996711710732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876165) (lf 765693304271880212) (lf 1876165) (lf 1876165)) (lf 3293515))) (node (node (node (lf 11074183301) (lf 1134999476013858856) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 8043708252224643252268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096337) (lf 105014769680426) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028069) (lf 8560280132286187012132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 864785690750451728) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 113257214492724) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151126) (lf 127550328922200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249050845) (lf 134148203937848) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736230924) (lf 756690502795198492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 8265105231896812109908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 666609716570521612) (lf 778331) (lf 778331)) (lf 3391773)) (node (node (lf 125905692598437) (lf 837761893560385576) (lf 125905692598437) (lf 125905692598437)) (node (lf 15436726406) (lf 990896930777956364) (lf 15436726406) (lf 15436726406)) (node (lf 8121098345) (lf 1098959680723943444) (lf 8121098345) (lf 8121098345)) (lf 3391835))) (node (node (node (lf 11342520455) (lf 102265520603188) (lf 11342520455) (lf 11342520455)) (node (lf 12684992683) (lf 837765192095268910) (lf 12684992683) (lf 12684992683)) (node (lf 133605361361107) (lf 114355585286200) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130775) (lf 93464394399786) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371454885892) (lf 1116988373152940048) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64324987412501) (lf 7822257256844736544822) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 8560280145480326545468) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 6862972507520915324956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311917) (lf 9150593986731289870426) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 765688908372852748) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309867)) (node (node (lf 127005875314855) (lf 7896071247040891846696) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 945860935041040404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 8117504222524730900500) (lf 16040943787) (lf 16040943787)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 6862972516317008347180) (lf 7046766601) (lf 7046766601)) (node (lf 14027366541) (lf 105014367027236) (lf 14027366541) (lf 14027366541)) (node (lf 7584161873) (lf 8560054952304818077732) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652990688889487364) (lf 138549404860528) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 9150449847353957941294) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076869) (lf 990899682979577924) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200477928) (lf 8560226096787239862322) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10134659209) (lf 1008911876090232848) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220161174) (lf 8265096213702441074752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555767837) (lf 846751500763332616) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 990906273405534288) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 7896161312436369653788) (lf 2214830097) (lf 2214830097)) (node (lf 1135012671898730652) (lf 105012487979016) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 990868890010189836) (lf 1876069) (lf 1876069)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 756694358065217564) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 7822239236948668891180) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 105014501244966) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 846766895805202468) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 837761893560287248) (lf 13892706443) (lf 13892706443)) (node (lf 7583834129) (lf 100063074762804) (lf 7583834129) (lf 7583834129)) (node (lf 134704470319253) (lf 114355585351760) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329235005) (lf 936859778536783928) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 1008926169741606928) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 8265096221399022469198) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218709) (lf 936823495189987336) (lf 139103322218709) (lf 139103322218709)) (lf 3227913)) (node (node (lf 1351843) (lf 7084324435803647606824) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 105012756152332) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 6936777493816350752788) (lf 15369543845) (lf 15369543845)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 95668450787374) (lf 2617319431) (lf 2617319431)) (node (lf 3020251149) (lf 8265096202707324796972) (lf 3020251149) (lf 3020251149)) (node (lf 15101206735) (lf 882810542271004722) (lf 15101206735) (lf 15101206735)) (node (lf 9298276040563618513108) (lf 9002812839971183280166) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 1008900880973791248) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 116555749425204) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 1044956066809110620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664395965) (lf 882808886963765308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 9150341751067296202780) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 981901274516242516) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 738667308461096972) (lf 1827035) (lf 1827035)) (lf 3490079)) (node (node (lf 1026913085091496068) (lf 1008898681950601256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094341) (lf 1098983321835044876) (lf 7047094341) (lf 7047094341)) (node (lf 136355080093924) (lf 846758099712180244) (lf 136355080093924) (lf 136355080093924)) (lf 3277149))) (node (node (node (lf 2885787659) (lf 100066497790006) (lf 2885787659) (lf 2885787659)) (node (lf 11611185293) (lf 1008901980485484590) (lf 11611185293) (lf 11611185293)) (node (lf 1089990970954121427) (lf 127558314950712) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577781975) (lf 846770194340085802) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 105557411659792) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 9150449851752004452406) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 7748299118475156291592) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 936856480538820676) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 9297942725255005323292) (lf 778267) (lf 778267)) (node (lf 68723570810909) (lf 9298276025712291807322) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 846753699786588172) (lf 876645) (lf 876645)) (lf 3162419)) (node (node (lf 8486322024707295297670) (lf 8265069178910537269288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 1044940126843371540) (lf 14698537163) (lf 14698537163)) (node (lf 2072811) (lf 8117513229723985657876) (lf 2072811) (lf 2072811)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 95668450738192) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 783720900679024684) (lf 128104447385737) (lf 128104447385737)) (node (lf 1810629) (lf 1044957720103157796) (lf 1810629) (lf 1810629)) (node (lf 7852679219) (lf 7674647265562168016932) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049483) (lf 85765396856848) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461201) (lf 8265096203806836424750) (lf 4362461201) (lf 4362461201)) (node (lf 48933972254741) (lf 1044957722250641476) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255135803) (lf 9003056040948131495986) (lf 8255135803) (lf 8255135803))) (node (node (lf 10738647188) (lf 954876376337989648) (lf 10738647188) (lf 10738647188)) (node (lf 31339772813353) (lf 8043744292016778559552) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839366271999406669852) (lf 1044909887320424456) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050849) (lf 9003002014245277368400) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 9150548916650155622428) (lf 6509830161) (lf 6509830161)) (node (lf 516155) (lf 1044957718224109576) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 738671706507608084) (lf 7852564549) (lf 7852564549)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 864780749122306076) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 7822257251347178405932) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 1098983323579875366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329169461) (lf 882795692824231972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837190347636870) (lf 963862685005709328) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466419) (lf 1116994970222805044) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1098992666073096272) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675216444) (lf 990906273405468728) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 123152819290128) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 963883577471844430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 9002956938666584981512) (lf 139103322218653) (lf 139103322218653)) (lf 3260685)) (node (node (lf 1351717) (lf 6715398561528040243240) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 882810539720867852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908967) (lf 846758097833099284) (lf 1908967) (lf 1908967)) (lf 3277139))) (node (node (node (lf 1122439) (lf 927837191689322542) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 981879284283686956) (lf 4094009381) (lf 4094009381)) (node (lf 102158438020456222141603906) (lf 97862910935090) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 1044926379994841126) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013756563) (lf 95661001654288) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 1135024762163740724) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288983) (lf 1099005865245966440) (lf 6510288983) (lf 6510288983)) (node (lf 1056879) (lf 7748569363040101335100) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 6715389547731715719196) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 8265123247394833252438) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555800657) (lf 738667310608580620) (lf 53332555800657) (lf 53332555800657)) (lf 3260709)) (node (node (lf 30239724199943) (lf 8264961092519480180776) (lf 30239724199943) (lf 30239724199943)) (node (lf 7046995977) (lf 860278798225293332) (lf 7046995977) (lf 7046995977)) (node (lf 136355080093864) (lf 7674728321559367811092) (lf 136355080093864) (lf 136355080093864)) (lf 3375457))) (node (node (node (lf 10403029131) (lf 1135009371618508858) (lf 10403029131) (lf 10403029131)) (node (lf 3154468903) (lf 7084369475098456277038) (lf 3154468903) (lf 3154468903)) (node (lf 1089990970954113170) (lf 909830485197799484) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528306077785) (lf 846774590507515954) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 117108525670533) (lf 7516618768) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325524299813) (lf 8265105215404137693238) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 6936714436824497684488) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 945863679793578052) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 963856087936040988) (lf 1319055) (lf 1319055)) (node (lf 106115557187757) (lf 105013293342740) (lf 106115557187757) (lf 106115557187757)) (node (lf 942187) (lf 990868890009927692) (lf 942187) (lf 942187)) (lf 3506487)) (node (node (lf 57727112241189) (lf 9298113868637915480104) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504331) (lf 1098959680724262932) (lf 14698504331) (lf 14698504331)) (node (lf 16980418733) (lf 1098959680724205588) (lf 16980418733) (lf 16980418733)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 1008898683024703528) (lf 3825541157) (lf 3825541157)) (node (lf 14027415693) (lf 860290893927120932) (lf 14027415693) (lf 14027415693)) (node (lf 7584211023) (lf 6936723459416915230756) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 113260637323342) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 7822257252446690033710) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 909834889686761540) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445145505848) (lf 1098976173398360114) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1499287) (lf 1116992771199516688) (lf 1499287) (lf 1499287)) (node (lf 30239992635415) (lf 7896134307331279798330) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 8560027915313891016712) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 9003002007648207601732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 1134992876326256668) (lf 1564827) (lf 1564827)) (node (lf 139100906021021) (lf 860278797419986952) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 8117414146134136815628) (lf 1925351) (lf 1925351)) (lf 3522875))) (node (node (node (lf 1335443) (lf 113260637044752) (lf 1335443) (lf 1335443)) (node (lf 127554691580040) (lf 864785690750517292) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 105014500982822) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 936838887815708708) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988677) (lf 85769423388688) (lf 11610988677) (lf 11610988677)) (node (lf 7583670313) (lf 9150593962542034059310) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 111057050468426) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 1098981670956531768) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 1008922871206674448) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023605) (lf 9150593972437638709312) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 8560136001704948105224) (lf 139103322218715) (lf 139103322218715)) (node (lf 1157563659344150720) (lf 1098999263142838360) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1581217) (lf 1008892085954936860) (lf 1581217) (lf 1581217)) (node (lf 1564847) (lf 738667311078342668) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 747678905762365460) (lf 15638241477) (lf 15638241477)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 837761900606865448) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 864785693971841068) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192783) (lf 882798991828877354) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104933028083) (lf 9002947946860493013028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907356971112272592904) (lf 783720896249823248) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031301390908245950482) (lf 105560632983604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002017000365523092) (lf 1098993770618060882) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980598973) (lf 1098993765584617528) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569869) (lf 1135043453861691408) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109979) (lf 1008919573745631310) (lf 138001260109979) (lf 138001260109979)) (node (lf 9298167940976811344028) (lf 666609714423037964) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 9150368779262130241576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430101639) (lf 945860934504169484) (lf 14430101639) (lf 14430101639)) (node (lf 16577781927) (lf 81369766494228) (lf 16577781927) (lf 16577781927)) (lf 3473751))) (node (node (node (lf 1368199) (lf 95668451278894) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1135001672419770412) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410953392339) (lf 107764957872184) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 9002812842170206535722) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 963865983540641808) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299827) (lf 136347495825460) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901717) (lf 630578718380752904) (lf 8120901717) (lf 8120901717)) (node (lf 115457138689183988937637950) (lf 990895278289256508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 9150359765465805717532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 9150593984532266614870) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 6936741460621285212172) (lf 141302345474209) (lf 141302345474209)) (lf 3227943)) (node (node (lf 96218610196615) (lf 837761897184313384) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237858288402440) (lf 882786897200971796) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 2056427) (lf 9002893894868871446548) (lf 2056427) (lf 2056427)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 1134999473396514856) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832722061) (lf 909817291058266148) (lf 14832722061) (lf 14832722061)) (node (lf 16040911023) (lf 765702100364902436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1008926174237950042) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 7896071250339426730030) (lf 3154485289) (lf 3154485289)) (node (lf 64327135158341) (lf 945863686705791044) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284712) (lf 9002893911361545863218) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 954868679756480528) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 1135009369001164858) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 6936741458422261956616) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 945870276863344720) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 864776897878818844) (lf 1826967) (lf 1826967)) (node (lf 139100905906333) (lf 882780300131205128) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925283) (lf 8117504218126684389388) (lf 1925283) (lf 1925283)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 123156241842192) (lf 1409359877) (lf 1409359877)) (node (lf 32438747488267) (lf 1116987273641361452) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027448523) (lf 936853736994242598) (lf 14027448523) (lf 14027448523)) (node (lf 16846315699) (lf 1098968476816965668) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 783718697226534928) (lf 3154255887) (lf 3154255887)) (node (lf 4362412049) (lf 864791188308672564) (lf 4362412049) (lf 4362412049)) (node (lf 121510330785941) (lf 1098989367538212938) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846119099) (lf 990899676335603768) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 981902372551442448) (lf 10537361547) (lf 10537361547)) (node (lf 11511308769138242388008) (lf 9298276011418640646208) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832853149) (lf 882780299661443080) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 319523) (lf 9298275991627431346204) (lf 319523) (lf 319523)) (node (lf 106115624304800) (lf 765688908842614796) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876133) (lf 6936741465019331723284) (lf 1876133) (lf 1876133)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 783720904101576748) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8265069181109560524844) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 990896932791222314) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028053) (lf 9003001990056021557284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 927836086473162768) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 1135020364117164084) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856315822102) (lf 127558314950744) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17249050813) (lf 1098999263142838328) (lf 17249050813) (lf 17249050813))) (node (node (lf 86322065875085) (lf 6862945485923151052828) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 963886876006727764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 8559955859918876213260) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 774711505958748292) (lf 864783491727261736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15436791942) (lf 990868890211549196) (lf 15436791942) (lf 15436791942)) (node (lf 7584161833) (lf 7231970434992514236436) (lf 7584161833) (lf 7584161833)) (lf 3539291))) (node (node (node (lf 11342520453) (lf 105564055535668) (lf 11342520453) (lf 11342520453)) (node (lf 11611234445) (lf 864786790262145070) (lf 11611234445) (lf 11611234445)) (node (lf 120410819158163) (lf 12818513976) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130743) (lf 1098971775351849002) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645553156100) (lf 1135002771930857488) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33538930286629) (lf 7822284278442500816950) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 666607515399782408) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 9003056046445689634876) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 7084333436405832597532) (lf 270363) (lf 270363)) (node (lf 68723839311901) (lf 9298167939321234718810) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005126304) (lf 8560054939110678544396) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326251)) (node (node (lf 127005875364007) (lf 864783494948585512) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 105013293285396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 8560226080294565445652) (lf 16846250187) (lf 16846250187)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 89620666875920) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 7084333445201925619756) (lf 92919941079177) (lf 92919941079177)) (node (lf 1810641) (lf 990896932388569124) (lf 1810641) (lf 1810641)) (node (lf 13577380161132323209296) (lf 9002776810074652622884) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887652997286160605194) (lf 756690501989793808) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362461225) (lf 9298023799943902789678) (lf 4362461225) (lf 4362461225)) (node (lf 64327672078421) (lf 990899676537126980) (lf 64327672078421) (lf 64327672078421)) (node (lf 140754200461544) (lf 9002947954557074407474) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10805747849) (lf 105560632983568) (lf 10805747849) (lf 10805747849)) (node (lf 1107989974220062870) (lf 954868681635692608) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057693) (lf 936823494652919816) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 1044949469739286608) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 8043735265026314502172) (lf 4362346525) (lf 4362346525)) (node (lf 1135011022429847708) (lf 74773166751752) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852597349) (lf 8560280119092047478796) (lf 7852597349) (lf 7852597349)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 783715955829489692) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 819749697698054188) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893197967) (lf 122606687289382) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 8560136017098110894116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 864783491727163408) (lf 11745222791) (lf 11745222791)) (node (lf 11215908652483279650832) (lf 1135007169977434164) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134705007206597) (lf 990906273606893648) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102025499227619388) (lf 111056580591672) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111123) (lf 119854284357648) (lf 14698111123) (lf 14698111123)) (node (lf 67623924949035) (lf 954876378217087054) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 8117504215927661133832) (lf 123709890928797) (lf 123709890928797)) (lf 3178765)) (node (node (lf 1368227) (lf 774711502401011752) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 76972189745164) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 7674647256766074994708) (lf 7047274535) (lf 7047274535)) (lf 3162451))) (node (node (node (lf 9597689991) (lf 819750800632234030) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 954857686519414828) (lf 33538124898341) (lf 33538124898341)) (node (lf 15034097870) (lf 882803389875388466) (lf 15034097870) (lf 15034097870)) (node (lf 1135043461982863588) (lf 846767993437749286) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 94565516541968) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376418857106) (lf 1135023662652096564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 1044957723861254236) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980353213) (lf 8117450201319434911804) (lf 16980353213) (lf 16980353213))) (node (node (lf 88521223348365) (lf 9297915703657241051164) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026797) (lf 9150593983432754987092) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 6936714439023520940044) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 1026915284114751620) (lf 92366493351976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436383241) (lf 1098955282677751820) (lf 5436383241) (lf 5436383241)) (node (lf 1117020816129425576) (lf 8117414150532183326740) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293533))) (node (node (node (lf 5033271307) (lf 1135007172595253302) (lf 5033271307) (lf 5033271307)) (node (lf 12684992653) (lf 95665028235310) (lf 12684992653) (lf 12684992653)) (node (lf 981902380739747986) (lf 134153237332024) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577781943) (lf 8560136020396645777450) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 113254932578320) (lf 10537312389) (lf 10537312389)) (node (lf 64325255864357) (lf 9298023804341949300790) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139091) (lf 9002677715489687502856) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 8117504248913009967172) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 837755296490618908) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 1135030259722092640) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 882782497342423052) (lf 942181) (lf 942181)) (lf 3309875)) (node (node (lf 1384489) (lf 927833889731887144) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 1044916484390510612) (lf 15772278987) (lf 15772278987)) (node (lf 16980467885) (lf 9002956945263654748180) (lf 16980467885) (lf 16980467885)) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 10939170832) (lf 1204359) (lf 1204359)) (node (lf 92919873962120) (lf 9150368781461153497132) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832672909) (lf 1098983323445657636) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 8117369123332002562084) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 837755296490422288) (lf 10537246859) (lf 10537246859)) (node (lf 7583834159) (lf 954858786031042606) (lf 7583834159) (lf 7583834159)) (node (lf 64327403610133) (lf 1098986074036666436) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599027) (lf 936852081955274808) (lf 16980599027) (lf 16980599027))) (node (node (lf 10067542152) (lf 963883575726948368) (lf 10067542152) (lf 10067542152)) (node (lf 66524279136309) (lf 8265105220901695832128) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861148) (lf 7231970428395444469768) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050817) (lf 9003056057440805912656) (lf 17249050817) (lf 17249050817))) (node (node (lf 6510092321) (lf 9298122869240100470812) (lf 6510092321) (lf 6510092321)) (node (lf 516151) (lf 1098953083654496264) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 6936714443421567451156) (lf 7852564517) (lf 7852564517)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 89620667564060) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 837764096207568940) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 860285396771553322) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 9002893903664964468772) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140957193) (lf 1008898681950502928) (lf 1140957193) (lf 1140957193)) (node (lf 32439284441139) (lf 1135009369000722484) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269653364932) (lf 115461539430482) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020102025498824769596) (lf 1044949469739221048) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1286173) (lf 1117015860944044048) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 9298122896727891165262) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353237) (lf 1044909887320686600) (lf 16980353237) (lf 16980353237)) (lf 3293453)) (node (node (lf 29140078370853) (lf 6862972514117985091624) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369674949) (lf 882782499154460684) (lf 15369674949) (lf 15369674949)) (node (lf 15638257831) (lf 882786895388934164) (lf 15638257831) (lf 15638257831)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 954858789453594670) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 9150566939844758159404) (lf 3020201997) (lf 3020201997)) (node (lf 102157552558725185994768402) (lf 990896933328093234) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982748884) (lf 7674692302657953431590) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161240211) (lf 819750793317302288) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579221) (lf 1008926169741606964) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 1099005860212703327) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056863) (lf 936852082492309564) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 7084324429206577840156) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 981902374027870294) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537232) (lf 8117306059743079727116) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3309861)) (node (node (lf 88859811120685952419553314) (lf 819747498674798632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047159889) (lf 860280997248581652) (lf 7047159889) (lf 7047159889)) (node (lf 136355080077480) (lf 7748515297854340235284) (lf 136355080077480) (lf 136355080077480)) (lf 3408225))) (node (node (node (lf 11476770955) (lf 1008911880586788928) (lf 11476770955) (lf 11476770955)) (node (lf 7449468971) (lf 7822239238048180518958) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 936852082962071612) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 936846584397103154) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954848892909928580) (lf 136347495333904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 64325524299797) (lf 9150593966940080570422) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 7231862342004387381256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 8560235113882099269700) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 981870486713958428) (lf 1564833) (lf 1564833)) (node (lf 106115557187741) (lf 105015977697340) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 1044912086343680012) (lf 1892581) (lf 1892581)) (lf 3522871)) (node (node (lf 3825541159) (lf 8265105207707556298792) (lf 3825541159) (lf 3825541159)) (node (lf 129207314800843) (lf 860278799299035172) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876141) (lf 8560280123490093989908) (lf 1876141) (lf 1876141)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 9150593959243499175976) (lf 2751766537) (lf 2751766537)) (node (lf 14832722117) (lf 882810541331480612) (lf 14832722117) (lf 14832722117)) (node (lf 16040943823) (lf 7674593222366639472676) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 981901277938794580) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 837765195719196718) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 909834883244310596) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554793) (lf 7674692309255023198258) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1761431) (lf 864793387331960848) (lf 1761431) (lf 1761431)) (node (lf 65424633258023) (lf 8043735281518988918842) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 747672308692598792) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 9003056050843736145988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 7084387479601361141788) (lf 1826971) (lf 1826971)) (node (lf 106115557073053) (lf 1004393985495842824) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990887) (lf 8560136003903971360780) (lf 1990887) (lf 1990887)) (lf 3277117))) (node (node (node (lf 729663413244969092) (lf 116559171977232) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 127554691563656) (lf 981879282806980652) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028331806795) (lf 860290894061338662) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 90165859516452) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119757) (lf 1116978477548142608) (lf 11611119757) (lf 11611119757)) (node (lf 4362444817) (lf 9298167915131978907694) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632852) (lf 990902975072010314) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315707) (lf 936856480001851448) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 116555749425168) (lf 6107144219) (lf 6107144219)) (node (lf 66524279119913) (lf 9298167925027583557696) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853205) (lf 9002857859474782650376) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 1099005860212703320) (lf 3162371) (lf 3162371))) (node (node (lf 1843361) (lf 9150593952646429409308) (lf 1843361) (lf 1843361)) (node (lf 1581121) (lf 860278797688422412) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 6936723450620822208532) (lf 15638241445) (lf 15638241445)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 864783498371137576) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 9150449846254446313516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412305) (lf 909820589593149482) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641320661) (lf 1044925280483475492) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 94561490010128) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 1116998268757737524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269653250196) (lf 120959097602136) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249050869) (lf 120952453791800) (lf 17249050869) (lf 17249050869))) (node (node (lf 85837127663781805736280084) (lf 6346436651858344083484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 9150593980134220103758) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 6936642381429482881036) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 88255274414894044026257412) (lf 9297942731852075089960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15436792014) (lf 105012756414476) (lf 15436792014) (lf 15436792014)) (node (lf 1892519) (lf 990873288056438804) (lf 1892519) (lf 1892519)) (lf 3211609))) (node (node (node (lf 1122313) (lf 1116988376039227438) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 9298276000423524368428) (lf 11611234469) (lf 11611234469)) (node (lf 133605092925651) (lf 107758515421240) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 846770192461004842) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 1008901980485435408) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 29140480991253) (lf 138546787516468) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 6936606350433440595976) (lf 8120967257) (lf 8120967257)) (node (lf 2105595) (lf 1044938474623008828) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 9297933718055750565916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311925) (lf 9298167937122211463254) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942032) (lf 7231889365801174908940) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162411)) (node (node (lf 127005338443943) (lf 9150422822457658785832) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 909808494965243924) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 9002920916466635718676) (lf 1925323) (lf 1925323)) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 3825541129) (lf 9298275998224501112872) (lf 3825541129) (lf 3825541129)) (node (lf 1663117) (lf 936838888822538276) (lf 1663117) (lf 1663117)) (node (lf 16040714415) (lf 6936741473815424745508) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 123156241973344) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461229) (lf 8265006131814288850990) (lf 4362461229) (lf 4362461229)) (node (lf 46734814781461) (lf 945863680263340100) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 9002920932959310135346) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429642887) (lf 963875879145439248) (lf 14429642887) (lf 14429642887)) (node (lf 855784546461073558) (lf 927847083871420480) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718605853) (lf 6936777487219280986120) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 8117513262709334491216) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 9298023790048298139676) (lf 1564815) (lf 1564815)) (node (lf 864795044787617948) (lf 909801897895477256) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990819) (lf 8560226075896518934540) (lf 1990819) (lf 1990819)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 10939662352) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1135001672419278892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 936839988334166054) (lf 16040730831) (lf 16040730831)) (node (lf 16309182643) (lf 7231970443788607258660) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 92362466721808) (lf 5301739535) (lf 5301739535)) (node (lf 7583834153) (lf 954863182198259764) (lf 7583834153) (lf 7583834153)) (node (lf 134704470319301) (lf 945870277333106768) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298289549712696230074) (lf 1044942872669356088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 1008923970718318608) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 7896161339924160348238) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 8560172030501967134728) (lf 139103053766813) (lf 139103053766813)) (lf 3318163)) (node (node (lf 352291) (lf 6420241649148895789096) (lf 352291) (lf 352291)) (node (lf 1153027620231151776) (lf 860285394758287372) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547845) (lf 9002776801278559600660) (lf 16443547845) (lf 16443547845)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 864785697394393132) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 927836088755142700) (lf 3020251173) (lf 3020251173)) (node (lf 7583965201) (lf 860290894866645042) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205973) (lf 9003056033251550101540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10134659219) (lf 954857684640038928) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 981901273039798324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650899) (lf 134153237332056) (lf 16577650899) (lf 16577650899)) (node (lf 16980549853) (lf 1099005860212703288) (lf 16980549853) (lf 16980549853))) (node (node (lf 103914386186389) (lf 7084306414808068325404) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 9150548947436481200212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 9002677717688710758412) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 1026915284316102818) (lf 954855485616848936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 126458200178822) (lf 1044912086343999500) (lf 126458200178822) (lf 126458200178822)) (node (lf 136904835915945) (lf 7453331363877431509012) (lf 136904835915945) (lf 136904835915945)) (lf 3178845))) (node (node (node (lf 92368171745412) (lf 10939662388) (lf 92368171745412) (lf 92368171745412)) (node (lf 103915460010125) (lf 927837185984856110) (lf 103915460010125) (lf 103915460010125)) (node (lf 133605361377491) (lf 14965997624) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 7231970447087142141994) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 100059182432272) (lf 10537312403) (lf 10537312403)) (node (lf 33538930286613) (lf 8265006136212335362102) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 6936642379230459625480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 7674755369545411149892) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 7822203199355556839452) (lf 778273) (lf 778273)) (node (lf 33538661785629) (lf 1117012562409291866) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564843680) (lf 9002776796880513089548) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211569)) (node (node (lf 8486285992611741450374) (lf 9150449844055423057960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 81370236518420) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 9002947938064399990804) (lf 16846250155) (lf 16846250155)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 92369915805712) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 7822203208151649861676) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832771213) (lf 990882084351082532) (lf 14832771213) (lf 14832771213)) (node (lf 1990771) (lf 801730897383931940) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997285959254020) (lf 774704900767711248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154452497) (lf 7896161322331974303790) (lf 3154452497) (lf 3154452497)) (node (lf 51133264076821) (lf 1044942878508122180) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615707) (lf 1098976173398622258) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970997764232) (lf 1116998268757737488) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076653868811560468630) (lf 9150539929242110165056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 74772696727560) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 1098992666073038928) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830173) (lf 8043744272225569259548) (lf 6509830173) (lf 6509830173)) (node (lf 1135012671898615964) (lf 990866691188293640) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7047258181) (lf 9003001976861882023948) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 89620667072540) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664843) (lf 9150404810258172526636) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717199) (lf 990896932522786854) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 9002857874867945439268) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 927833887449874448) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161132335144) (lf 864793387331960884) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 121510330671253) (lf 1044949469739343952) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658288700) (lf 945870276460675128) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 1117012562409111568) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 8043744299713359953998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 8560226073697495678984) (lf 16980386013) (lf 16980386013)) (lf 3195149)) (node (node (lf 1400995) (lf 9150359772062875484200) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 860290892316508172) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 8560090972305744085012) (lf 16040927463) (lf 16040927463)) (lf 3195219))) (node (node (node (lf 10134560903) (lf 837765199141748782) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 9150539918246993887276) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 936846585403932722) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 936839987327336486) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013723795) (lf 1116987273641295888) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 981902372551442484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401685) (lf 1098999268176199772) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 8560172059089269456956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 6420241642551826022428) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 1117009263874408532) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 7231862344203410636812) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 1368103) (lf 1134999473396023336) (lf 1368103) (lf 1368103)) (node (lf 7047159877) (lf 860277698713649172) (lf 7047159877) (lf 7047159877)) (node (lf 128108541542568) (lf 8560136008302017871892) (lf 128108541542568) (lf 128108541542568)) (lf 3342685))) (node (node (node (lf 5033517067) (lf 864793393975787578) (lf 5033517067) (lf 5033517067)) (node (lf 846771849111306380) (lf 1135002771930906670) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089988771796639890) (lf 882810542942093372) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577650871) (lf 7674728333653995716650) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 116553870114832) (lf 14295474325) (lf 14295474325)) (node (lf 64325255864341) (lf 9150539923744552026166) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 6125057697579801018376) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 8560226106682844512324) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 864776894657495068) (lf 1319067) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 9298276029010826690656) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 876647) (lf 936825693676175372) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 2751782949) (lf 954855487496159272) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 1044957719029415956) (lf 13893197963) (lf 13893197963)) (node (lf 1925293) (lf 990873288056700948) (lf 1925293) (lf 1925293)) (lf 3342709)))) (node (node (node (node (lf 1335431) (lf 100066497314832) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 9297942734051098345516) (lf 127554691580068) (lf 127554691580068)) (node (lf 1613965) (lf 1098968476817285156) (lf 1613965) (lf 1613965)) (node (lf 16577896691) (lf 8560090981101837107236) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988683) (lf 864776894657298448) (lf 11610988683) (lf 11610988683)) (node (lf 7583686673) (lf 9298113871936450363438) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045637) (lf 1098986069003329604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 103359999082552) (lf 16980599019) (lf 16980599019))) (node (node (lf 10738647176) (lf 1008919572671741968) (lf 10738647176) (lf 10738647176)) (node (lf 66524816023607) (lf 963875880890449984) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788973043740) (lf 7674692286165279014920) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249018081) (lf 1098993765584666706) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319069) (lf 8265123215508996046876) (lf 1319069) (lf 1319069)) (node (lf 1581247) (lf 860268902083624972) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 7674584206371291693076) (lf 6778560549) (lf 6778560549)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1134996726765027356) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 7600923344060025405484) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223439) (lf 105014769418282) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389300) (lf 936838888352776228) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361882121) (lf 92366493253648) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284424723) (lf 954868679756480564) (lf 32439284424723) (lf 32439284424723)) (node (lf 990909030104334484) (lf 115455096979538) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599029) (lf 1098992666072973368) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537050976269) (lf 1135030259721961488) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648923) (lf 8265123242996786741326) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832803997) (lf 1098953083654438920) (lf 14832803997) (lf 14832803997)) (lf 3326221)) (node (node (lf 88253503491431971867082756) (lf 7084333443002902364200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295801989) (lf 909832137485139980) (lf 14295801989) (lf 14295801989)) (node (lf 1958119) (lf 909808493555810324) (lf 1958119) (lf 1958119)) (lf 3424597))) (node (node (node (lf 1171591) (lf 963865988708352046) (lf 1171591) (lf 1171591)) (node (lf 4094009357) (lf 1008900882047959084) (lf 4094009357) (lf 4094009357)) (node (lf 102158438002440724053245970) (lf 1044940128856637490) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 7674728331454972461094) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 837765192095219728) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864371) (lf 123152819290164) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901719) (lf 1099005867393450088) (lf 8120901719) (lf 8120901719)) (node (lf 1007735) (lf 8117504244514963456060) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 7822194192156302082076) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 9150566962934502342742) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537184) (lf 8560027917512914272268) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326245)) (node (node (lf 88859811084653856798556166) (lf 9150404808059149271080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352457) (lf 860290892853379092) (lf 5973352457) (lf 5973352457)) (node (lf 1925227) (lf 882786896731209748) (lf 1925227) (lf 1925227)) (lf 3440993))) (node (node (node (lf 13624254603) (lf 105564055928896) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 819750797209681966) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076883) (lf 105015977639996) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305946681) (lf 97862440910898) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 138546787024912) (lf 5838921751) (lf 5838921751)) (node (lf 64324987297813) (lf 1116992771199991862) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 7674584199774221926408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 9002956971651933814852) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 1008892084880834588) (lf 1826977) (lf 1826977)) (node (lf 139101174472891) (lf 860264503768612872) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 7231970430594467725324) (lf 1925349) (lf 1925349)) (lf 3211577)) (node (node (lf 2751782921) (lf 963862686750916648) (lf 2751782921) (lf 2751782921)) (node (lf 120410416439435) (lf 860280998322323492) (lf 120410416439435) (lf 120410416439435)) (node (lf 2072749) (lf 9003001981259928535060) (lf 2072749) (lf 2072749)) (lf 3539321))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 9298167911833444024360) (lf 7046766629) (lf 7046766629)) (node (lf 1663173) (lf 882795693293994020) (lf 1663173) (lf 1663173)) (node (lf 16040943791) (lf 747687704002871332) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 1008922875703066708) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 9297996778346138517550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 936856487451033668) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283625) (lf 9002857882564526833714) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 102262098051088) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 8043744288718243676218) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 6936723444023752441864) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 936859779073704010) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 837755300114546716) (lf 1237135) (lf 1237135)) (node (lf 139101174472877) (lf 846751503112175624) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892515) (lf 7674728317161321299980) (lf 1892515) (lf 1892515)) (lf 3326269))) (node (node (node (lf 1089541) (lf 117658683621392) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1008900880973856812) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 882810541465698342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 990882084149461028) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907278172292) (lf 1134992876326060048) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834157) (lf 1116988373153480750) (lf 7583834157) (lf 7583834157)) (node (lf 121510330785989) (lf 1044946171204460618) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250203) (lf 945863679390810168) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 1117009263874179088) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023593) (lf 1116998268758130752) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766869) (lf 7674728314962298044424) (lf 139103053766869) (lf 139103053766869)) (lf 3187075)) (node (node (lf 15101075617) (lf 1116978477548830748) (lf 15101075617) (lf 15101075617)) (node (lf 4362575929) (lf 747674510333100044) (lf 4362575929) (lf 4362575929)) (node (lf 2007269) (lf 9002758786880050085908) (lf 2007269) (lf 2007269)) (lf 3260747))) (node (node (node (lf 11074117765) (lf 92369916395560) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 9298023798844391161900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 936842187357421610) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576213) (lf 1098968476817227812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 819749693805658128) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 1135012667535654964) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 120952655151192) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 127550328864824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 6420223628153316507676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 8043744303011894837332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 7674512144379207122956) (lf 794719) (lf 794719)) (lf 3326229)) (node (node (lf 95119098552453) (lf 819747494782468136) (lf 95119098552453) (lf 95119098552453)) (node (lf 14362984582) (lf 76972190007308) (lf 14362984582) (lf 14362984582)) (node (lf 1908841) (lf 1044916484390191124) (lf 1908841) (lf 1908841)) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 1135002774548742190) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460059277) (lf 819750793317351470) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211795902611) (lf 111057050353720) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130791) (lf 936842186350592042) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645083369476) (lf 95665028186128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64324987412517) (lf 1135043453861691444) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900407449987498068) (lf 8117197971152999383048) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2105591) (lf 1098981670956761148) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 783712100559470620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221912093) (lf 1008926170815397978) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714698912) (lf 7674611223571009454092) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195179)) (node (node (lf 100616656707719) (lf 7822284270745919422504) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 936830092729516052) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925291) (lf 936830092259754004) (lf 1925291) (lf 1925291)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 783720896652492844) (lf 7046897705) (lf 7046897705)) (node (lf 1712325) (lf 945860936114782244) (lf 1712325) (lf 1712325)) (node (lf 1076488969238724782) (lf 7674611236765148987428) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 80999653353768227677749252) (lf 136350381572208) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154485265) (lf 864786793483468846) (lf 3154485265) (lf 3154485265)) (node (lf 64327135158293) (lf 107758515585092) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905708437736) (lf 8117504239017405317170) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14429905047) (lf 981890277923356688) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161190) (lf 7896161332227578953792) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057749) (lf 9002812823478508863496) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 9002956978249003581520) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 7896134290838605381660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135012671898730668) (lf 936823495659749384) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1089999768121016482) (lf 9002947933666353479692) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 138549404860432) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448463) (lf 945860936248999974) (lf 14027448463) (lf 14027448463)) (node (lf 9224480056519836713138) (lf 7674692301558441803812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 819747494782369808) (lf 11745222795) (lf 11745222795)) (node (lf 7583637521) (lf 1008906378532012084) (lf 7583637521) (lf 7583637521)) (node (lf 117112149942421) (lf 114362027802704) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 1098986069003108408) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 117655261069328) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487979) (lf 8043735292514105196622) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 9002893888271801679880) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 417827) (lf 774711498374479912) (lf 417827) (lf 417827)) (node (lf 140750441922720) (lf 801717705861644300) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443547813) (lf 801722101290909716) (lf 16443547813) (lf 16443547813)) (lf 3440975))) (node (node (node (lf 7231862348606289805445) (lf 94568939651116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4094009387) (lf 8043735273822407524396) (lf 4094009387) (lf 4094009387)) (node (lf 62128917192721) (lf 846774592856358962) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461525) (lf 6936777503711955402790) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 963864884028997648) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 1008922871206674484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430134423) (lf 134148203995224) (lf 14430134423) (lf 14430134423)) (node (lf 16980549821) (lf 7674728343549600366652) (lf 16980549821) (lf 16980549821))) (node (node (lf 121506572230805) (lf 756690506821730332) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 8265123246295321624660) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 6272631652368769122316) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 8412490009117514285188) (lf 981877083783725096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352517) (lf 1044957718492545036) (lf 5973352517) (lf 5973352517)) (node (lf 136904835899561) (lf 7674692292762348781588) (lf 136904835899561) (lf 136904835899561)) (lf 3244381))) (node (node (node (lf 1138699) (lf 138549404860468) (lf 1138699) (lf 1138699)) (node (lf 12684992677) (lf 954858784151732270) (lf 12684992677) (lf 12684992677)) (node (lf 133605092909203) (lf 127556167467064) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 7674692304856976687146) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 102258474123280) (lf 14295408787) (lf 14295408787)) (node (lf 64325524332597) (lf 864791191529979958) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 7231790284410349322248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 7748569367438147846212) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 783712104586002460) (lf 221207) (lf 221207)) (node (lf 68723570810925) (lf 1135026961187209306) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 9002812825677532119052) (lf 843877) (lf 843877)) (lf 3244337)) (node (node (lf 8486322021408760414342) (lf 9298023796645367906344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 990873288258060308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 945837291514511380) (lf 15772246187) (lf 15772246187)) (lf 3228021)))) (node (node (node (node (lf 1335429) (lf 94568939094032) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 8264925065921484406828) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712269) (lf 1044940127917113380) (lf 1712269) (lf 1712269)) (node (lf 7852679251) (lf 6936777502612443775012) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997286160605188) (lf 783712100156669968) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583686697) (lf 8043735274921919152174) (lf 7583686697) (lf 7583686697)) (node (lf 64327403610181) (lf 1044942872669577284) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615675) (lf 9003001997752602951730) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970997764232) (lf 1135012667535654928) (lf 87970997764232) (lf 87970997764232)) (node (lf 35737953558581) (lf 9298113881832055013440) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492374438441861204) (lf 990866690986672136) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050873) (lf 8560280156475442823248) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 8265105201110486532124) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 1044909887320743944) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 6567779561946705330196) (lf 7047258149) (lf 7047258149)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 837759151358033948) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 7084387488397454164012) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714383) (lf 1044940128051331110) (lf 16040714383) (lf 16040714383)) (node (lf 66528305913909) (lf 7674728330355460833316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892968591) (lf 954855485616750608) (lf 13892968591) (lf 13892968591)) (node (lf 11216124835160998084624) (lf 981886979388424244) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134705007206549) (lf 1044957723055947856) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020102025499227422780) (lf 114355115524152) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698111115) (lf 1135026961187029008) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 8265105228598277226574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 9002947931467330224136) (lf 15101304989) (lf 15101304989)) (lf 3244301)) (node (node (lf 1466531) (lf 783718697629237288) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 846753702135431180) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375)) (lf 3227987))) (node (node (node (lf 11208302727) (lf 864786796906020910) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 963864885774172204) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 105015306551346) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 91265371144230) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161207443) (lf 1135001672419213328) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286643) (lf 1008923970718318644) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882133) (lf 1098999263142862940) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056891) (lf 7674755365147364638780) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 774704901304713244) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 1135023662652325972) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 30239724216359) (lf 7084369471799921393704) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973254153) (lf 738671709124853780) (lf 5973254153) (lf 5973254153)) (node (lf 1117020816129425576) (lf 9002857866071852417044) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3318163))) (node (node (node (lf 9597722763) (lf 102265521045562) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 6863008546213539004462) (lf 1433647) (lf 1433647)) (node (lf 1089990970819895442) (lf 882808887433527356) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2039929) (lf 9002947950159027896362) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 123151745187856) (lf 14295408773) (lf 14295408773)) (node (lf 33538661720085) (lf 8043744286519220420662) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 738665109437841416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 9002947964452679057476) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 954848888547082268) (lf 1319063) (lf 1319063)) (node (lf 95509714830349899516968988) (lf 1135043453861691504) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 942183) (lf 76971719983116) (lf 942183) (lf 942183)) (lf 3424567)) (node (node (lf 31338833174565) (lf 9150539916047970631720) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772377291) (lf 1098983322371915796) (lf 15772377291) (lf 15772377291)) (node (lf 2072805) (lf 1044916484390453268) (lf 2072805) (lf 2072805)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 102265520603152) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 819749693805723692) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1810573) (lf 860280998456541222) (lf 1810573) (lf 1810573)) (node (lf 16846332147) (lf 9002812838871671652388) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049477) (lf 981870486713761808) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444841) (lf 963865985285799982) (lf 4362444841) (lf 4362444841)) (node (lf 51132995510293) (lf 936859779543466058) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 990895278289027128) (lf 16980599003) (lf 16980599003))) (node (node (lf 10738630792) (lf 113257214492688) (lf 10738630792) (lf 10738630792)) (node (lf 66524279136297) (lf 9150548936441364922432) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890978005) (lf 846751502642413576) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018049) (lf 9003002015344788996178) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329821) (lf 981870488190664732) (lf 12953329821) (lf 12953329821)) (node (lf 1564859) (lf 666609717040283660) (lf 1564859) (lf 1564859)) (node (lf 1908965) (lf 8560027921910960783380) (lf 1908965) (lf 1908965)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 783718705078321192) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022219) (lf 7822284272944942678060) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583965263) (lf 860290894329774122) (lf 7583965263) (lf 7583965263)) (node (lf 112434528969722038816768052) (lf 8117504231320823922724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5435957261) (lf 1116985074618007568) (lf 5435957261) (lf 5435957261)) (node (lf 92484965266054652776169490) (lf 981890277923356724) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1098999269653364884) (lf 1044950569250971730) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067245789) (lf 115454627168312) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 136347495825424) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 9150566958536455831630) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053717661) (lf 8560280116893024223240) (lf 139103053717661) (lf 139103053717661)) (lf 3457297)) (node (node (lf 88255274414894044227608610) (lf 8264925063722461151272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125358554259588) (lf 909804096918732812) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040911015) (lf 936830091722686484) (lf 16040911015) (lf 16040911015)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 981880387217866798) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 9150593961442522431532) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020455122562727954) (lf 1044957721042681906) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 8560226090190170095654) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 864786790262095888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 1117015860944044084) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288981) (lf 6051162634893771505672) (lf 6510288981) (lf 6510288981)) (node (lf 1007727) (lf 8560226102284798001212) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 8264916049926136627228) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 9298140915524447191126) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 9002749775282748817420) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162407)) (node (node (lf 88859811120682653817520134) (lf 7084387486198430908456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094281) (lf 846758100181942292) (lf 7047094281) (lf 7047094281)) (node (lf 7181262891) (lf 8117450179329202356244) (lf 7181262891) (lf 7181262891)) (lf 3473761))) (node (node (node (lf 11476787339) (lf 1135012670153392192) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 9150404811357684154414) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369477) (lf 1044957721713770556) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 990889780730855474) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237139) (lf 864791188308672528) (lf 1237139) (lf 1237139)) (node (lf 1499191) (lf 864793390553235514) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 738665111585325064) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 1044942872669519940) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 85769423585308) (lf 1269911) (lf 1269911)) (node (lf 103916399599773) (lf 630578720997998600) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990885) (lf 7674692288364302270476) (lf 1990885) (lf 1990885)) (lf 3277113)) (node (node (lf 7046766631) (lf 9150548923247225389096) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173398212746) (lf 860285396368900132) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 138554170441900) (lf 9003056024455457079316) (lf 138554170441900) (lf 138554170441900)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p26313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f3e0da8fcea01f16bc7cb4fb383623eca1c4c19f07113dae2a98f6a9cfb06dc73e43fd87420ff23a2c7d70e8a039a806c5a10ba6402e2c286528eef1fec3bb5009825a057a803c19f075940160d183aca0073eac3f943cd80c617141e65001816602bc0124fff874219ac08183109df3151c38a855c9bdf0a8415189129bbb3774240849b092e376a6eecdef091e122c6ee4def9bde128c77c4ffd83260d5409181449df7128c2478efa9ff7167c2eb4ff18e1e13842888ff1032a1f940a2874d8f2a1d327fcc6a1068d15862a385609fef010c1df4ff58742040c1864ff38fba1fe63fd87f89fe3151c0ca85110ab93fbe2dd85d29e3f378c78084831df93c0e6fe8f03091a3c7a04cc12b0132057a023c04704e2073a1a4c39f06911dae3c4876a9fdb05f40c581149fd73f7c7f4c19d02fe058a7f3c0d308ed3f9602b81ee88e315442a984709fc7170c2df87029fc308cc1a342c3835e0b0a7efc19d02293f7614e8a909fb7034c23a4fd98d420d227ebc10306253f562dc83c886970e7c1a54fd3873e1a841a54fd1825a05927e7c5ef010e091a7e6c7050c6a1ad2143c3a3050d3f2e1ce819f0755074e0d885af03a508b60d6807104593f261418fc78c16181c2c743af8e420eba7e2c7650e653f0e37786e50d213f0638386b49f7f04142684fbd873e187c311834c9f7705d40bf81169f730e7c30f8623068d3ede0d68075046109b60d8826d1f511e763eb879c9f6b05d40bf811c9f6716c402681d09f6316bc3294faf819200dc17e848f1eda3eb67b380e69f571f5c3a24fa9808e074a7d3c5a70d9e194a636c3b1027e3dc4636879f0e8f1e243a3465b8b8a196a7d2c0e302893e8e270855c9f431c840d383ac87130e2438d83ac9f3f1c2c1d44f9d8a8e1c4c227855e9f373e1438b8702823f1c8408f4f9980ea08ba3b8c7ff0ee13e5e0d8804903a115b614b82ad11bd047e2a781a70ad9046e08d8177023d3e5606e8478860f0e6c1834f938b4a073a7c8c025020e0b241884f8f8aa62bc40128129031d3e363ed8f8b900e1d227c4c1a31f0f041408e4f858d3a1a6c2c741cf8362073a0f6c1b303d9196e0d9865a9f070e7438f83ae9f030e741d74f7d824a13ba21cc555016e10e27bdc7910fc31f8c3f046998206068c08e41278d32049c19b4f778a9e14cc2b44f758aa20e7c35587029cfb18b406e82d082d318742c786670cad059e0b3817502d131b617484a3018e03a2397c59703851a4e400872e82ab05547c0468f87b23aa22c8c6930dce1a3a0aacc6d02aa0f6468a41558b523aa40aa859118db16a4754472d840e38922c8c5ab1c4a00ec1d881a90b4e3b242c88c6d007e370c17e8f710f3a1cb43ad8207038531b62d58e25007606a402c85a71d9216442c0802518da1e74396875b040e070c17e82e71b86034473e4c6d87623dc41dc8dc30916034c75f4c6b834604623d1c19d02311ca613c8e688e4f081c79e43fd8cea043c188415582aa3acc043807d1cd235dc1fe82551ef90ff60aa8eb307fa1e64394873700fa35dc635806f1eee02420aacc6b02aa1e5c39387a3076215ec03780190792108c1f585df1cd201ec2d58d771c4a096c2ef8e6900f635dc3cc87290e6e16440378f7b012131ae6358c6d006a00e40178d771b86345403c8f74899f0f44763415582aa169c7644155876216441dc847b1ee212742458dc31d8a3afc2bf801f08ee04dc23a857b0032004c6358c6d0792133c058818f02aa03ea7c0c59f1d8d0ff61d8859100fa35dc01a83b908f615fc2bd801f00320f2421583fd1d6e11dc1e88ebf1d8e122c2d08ec89eff1e8c3ff87969ef71e74396875b1ef63df62d58e249ef700640098f3d03e601b47bcc0bb1a293dde03e8d770af6006405f8eb708560f220e0c035035a09542ce81c09eeb01dc7b9c1130222063a7b8c5990072128c1dc4f6f891e03240744f6d8b360bf40e24f6b8cea043c2684f6981d23d9e3ac87438fce1d0a7b2c7a30ffe1cca7b1c6850d0e1c0a7b0c17902ee0a1c37b83129ebf1a7c27d4f5d8b4a07327adc54f0ad9033606780cd031d10e63068438850b0e8c1424f4b836e3d2a7acc55508713d5e3ff87a28ecb1ffc3b247b9820a063a395c72b0f713d562d88f508f531e943fb87b68ed31ea43b4476190021d82140c3a305011ea639687a89ea71d8440087668ebf1ffc3af4f518362074a39fc7ed0e7d2bc6084810d0049041e08581070049277608080ff00490eb61ce83ac93af1a7c09784fa8cb7018c0f7465581a20b42190c65b0afe195218cc31906460c5c19089dc8633275c578831913d9275e18d832513ad3d3e0d9827d04813d367a6847d09223a9a7a6cea9090a3afa7a5c0d10c460b427a4c17702fe05927a3c19d020604727a2cf451e8e39ec1718ebc9e8f0bbc16b8e929e8b3a1474d82dd1dc13d0e0bc818102c93d061ed8ed49e7b06a40e04f398366161416381f09e673ce479e8f329e633cc47a082d705d638627a0ce8505b238ba79ecf3d1c6a0b647434f399e720bbc16b82eb1c3d3cfe37686e5025a0d2279ec2dd05e6385a799cf391e653cee06880249e733ce417182f91c293ce671582df1d053cde14d8f3585622372799ce211cf20b9c7514f319cf6388c16f8e9a9e5f1bb43758f2d80b6017c0c74f2b85360ac44744f29808a03ea793c19b0751) (q (ReplayFast.packedGroup 6 0x1ec43ef4129825203c40b04fc181a20b327cecfc11ec23e72851c2af055226d2850c55d213f3d8435a501f8e12407a84ed001050d0fe61fc84630dde13ea84dc1870509426605280f502cd31b605b828694370a7450d4ae78a7a05fc08080ff202e2b9c63650978cc60c1a1fcc46309f213441fc8af09f9f10e47e78fa2a12b0fe409b84fca127424c08e811b01ee2772849c06900d63c9e4ee8f270049423e1f8908ea06b18e40718dfc8f5f40d43d750918e4215aa847c6e50dd2423627e908b83023d62844cf81210f1b9c374907aa10b14842b450838a5e15a2840c045014d1d262898748a0ff08d4142507d85e638fa83cc1e105060a0437b9078a0f707841439079830e0c4a83bc5c500c60f2a83ac463079526061bc89809f4702dc7d150738e7a1e7a838c6a904760d2a837c03f1e3e0092836cf610ab941ae2f78f58a0331a7c80c506982060462833c4b9077d41962be85890cad418e2d28fa8a0c3010482fc5ab1ea141763e087dca0b7362c76e825f1c7d1f263e487daa0b31bc481250438246410a82bc12902560092821c35f208541560968fd2a0a719b438150518c4e1c0a827c19f1fa1413602481d2a09701247a847e18f221f842b05049806a0252823c46309f61bbc2684ab986be2ae2571c5130e12157a562c71b2009260680282330dca1ba41a58181204923ee47d8981158a0ac4571498183462602822c6f10695410e34b8338930326041d550418bce090a81fc5ad077d40f612d8d668f73154c3dc503b8fe21e323d0c7a10fbd40e607980ed004940d63e084caa06704bc80c4f6d825e405a4c0cae311f640d44c0838520652b9e05080f902c128ae3898f6d1f3926065718ae714560a9c56289811bdd40de14082870c0e091a4c0cae71456260438d82a7158940d61588ac4a0670aa45155031830e0452815c10706252b9e5718981070e40aa4c0c98114562b9c571502d8d5613fa573c2a911f526064c08ae295bf136433180fd09952ae634b85130e123db24c0c98115ce40b456f902b11f6144c3848ab91f3940be0818310a05b2b8c1d7902b958a0ac447d5029802a0b42813c6a502620b2c1a6502584660a12811c74d1011408602b81eca03f3db42af501d8b7607b280dc5350ad507362d581cca0330fc427e5017833a03d40b0501587ea0222809c3f10871404609c86ab09f93f8602081d09faf3dec2af46038c0610a27e4c0411e753ebe78f806c89db049434a845709d93e8e30682849f3f06942b44f99808216ac0e84ab98fb61fc41a7837915723e4634b86b69efb061c08e4f6d8d6e3d863f887da875f0e741d74f3b8b4a0742793c0ef02313c7e0298055031d37be0d18f808ea305cc3a84c6d813600923cac6950f29204638485130ab91e0e3c187e4901f037431682d2901b004400d80fa90170e847c8480787423f5a402c3a31f9120066ee8f1e8fff1c3c7d147fb836e3cea14fc29f1bdd1fde1d18fe08adb0abc2b647ed872e3e7a0d4c1a91f5d1f8e01c8c6c8faf177c7cc47958a923df23c9c17b1ec11cbe01b8f6c87df06a439742bf807a01b20d7c1af057d06f60d481bc846306b4118422f835a08ba1d9c3b307dd157e2a3855e86130e6c18441df8356077a0edc1ab03b507760d581dc87d70ecc1f5433587320cd20e1c1a9038506fe0d481be838b06a40e242c5835e0b12160c1af058111761cb8f2687530e5c1d443b987620ee21dac3b508b911661da845888c30ed4230445b876a116a277c54909dd109e2a684268f131e543c947838f2a1e0a3bdc7950ef505ce3f181728e971f8c3a547878f121e1a3aec7890eb91cf63c4873c8fa71f5c3e9473b8fae1cea3f5c7ed0fd51ec63f687b08f431fb43d047bd8ff61ef23e0c7fb0f811fc640388048f93201c3e447bb900e1eea3a7c80d0e9d1c9640687248f7f20343df47ad901a1eb23c0c80d0f011dd640687748fcf1f9c3f847d18fce1f423e3c7e70f8d1e163f387848eff1f9c3bf47cf8fee1f3a3d2c7f70f491dbe3fb876e8e6f1fdc39b47c590021f123bec8010ef91db6400876c801f1ffc00747b38ffe1eca371c8110dc51d4640786e28e9f202c37141738ea205ca392c74f02e5003e392800e8e9306542a3855f0fb6201c3a48123028a201434b86b50fb220343c082e9066f0e6419b433987320ce2276c54909d913262a584c88997152c26544298a9a10a21f4c3b307d10fb61d983ec87cf0ecc1f3445f876a117a2aec5470ab9156e2a3855a9df3066c77c4ff9873e3fe27afc5511ebd0ebe0d383ae9fcb06cc7f24fbf8aa63efa7ecc39f1fb13ea60d88fa89f3b06647ce4fb78bbe3eda7cac62d1f293dc61d88f709eef06847bb41278732049a7aec1b11eb9275e29689d685070e8c141428987460a220e8c1b103a1072e0d881ca839b06c40e64241836a0902122c1b50489090e0da824289ef154427b4655836e1952187c3a1061d0c4e1d08312862b0e8418a434d873e0d321a3c39f068d0d161cf834483df06cc0f741f1836607c2123c1b5048d3d3e03f8f4e859b06dc16642d1836e0b42268c55309a10c361d0830c86230e8418842d5836e0b52167c1b7059d0b4e0db82d2849306d412443ab873a0eaa2b4c54f0ad113fe2a884fe89f7154427d44f98aa213e227ec55109f9159e2a785668acb153c2b2456b8a9e15aa023c5ab008d) (ReplayFast.packedGroup 6 0x31c17283eea21b0e841d1910b8b8a018c0f8504180e6309a61cc059079530c603a85df07d930ae3ce83b8984f1d6c39d80949847057c20d8162984318843284bfb873e0e8416ac0dd0c5a0b525ecc39f074630c25d2c04d170716c41df4745873e0e8c82041d1873e0e840e88c2b17f62e0c0138745221607248868ba5006a00c46138bd91f82308c61082dd20ce30e2886cc2b221e2fea885cb83004e30ac82f8bfa984b055c1c647458e8a2e0c0138c2b17f616ac7a8826f221a30923a2c39f07420e7455a910b0e8a3f0461047459706009c6158bfb0b563d44132826f0e892e0e5c1910aa2272b0c14c8a72a21730ac5fd839f073a442c889826f071d444e8858c2b17f6443c5d28bd9073e05ec0c1839d184a057c09e90e9073e0e84889510b97b230ac5fd839f074243cc612910b22270bec1708c391842444631182cea21730ac5fd910f174a2f648798c25027a05ec0c1815f073a442c4ba50f3a21e0e7c0bd8183073a09bc36990f2a21730ac5fd910f17b205ec0c183a3184a442c0af8967053625fa887c5ab04e23ea2885cc2b17f60e7c09e835506ce2e941388a20983f0d5455d4b8398562fec024905f170630e41d0839f1f8230846158bfb073a442c60f826f184a0b8c1978ab5221b0e9c611510b985609945fd4c3580e20252614c0bb01212e0e6158bfb009216bc7a88271174a099460f807104de3094614824b03a21bb437d80950122050c05d8c35170612dc36682190d220c82614cc2b17f601242d78f5104960e841cf8fc1184205ec0c1839d0e661d948858c2504ca09c460f8ba5065e3edc1168c29081230d40b2814312e6261414d83650bfa26a2885cc2b17f60124884c5af21d709bc7a850e38e6e1d5a615d0e3184243ac61551058096439a881c5a3077d05660ac8f28a1f71b3419050f58c421b3432c50f382c20e32878c15f027a43a64ba897306ae260a61bc6d3072130c603d824087df039c7b383ee985706e40e88c231856309c87488fb186243b461b82210cf6440a618cc23031205ec61881190cfa12e461c50e983121bb40bd86fb21d243b4877c11909721a32876c5a3031205ec87d50e98dda1bec3484c2b831205ec08c81d103e600ec2ce81c30eb21dfc3a987b321c630ac6104c2f8b720f2a615cc230dda1bec6188c2b18721a3433e88fa985707440c4817b023a01a40358c31184643a447d867f186e168461786570b0a30aa617c47b096230bc26e83b58c36032c1da50e983a206240bd811d00d201ac61181f3073e1bb437d839d0cee1a4419585a10b9a0e9c61290e9185730c40c486f503061bec1e78c2b07960f24268842b0c42034c7f3865901f614b427e50e78b5a419a871c1d103e60e7c1d082cf059a39f47e08623018a30bc5ec8c39091e0bf401b859b1f5a070a3b9c1c50c7f18fc3f3875883a307445fd90ed074243c41ce8aab138e0e8c88241d1a1e20e841d1839d21ce07423a2cc25065e307a0e8c1d118423ecc61390f1187243bc5ec90f50072128c871861905861d143b941d1873e0e8416782cd0afe00540e850e3a1c60ba461050ef98720e7c1d08fc121e643bc610510780960efa873d0e71556271c882c29314cd440e61c91018b5a3fda87fc6cf071d43d61cf83a1018a031c1668c20a1e343d437686fb21e21a3287dc3bf21ee012c08a50f78b463fda878cc2321ee2fec10190f921e243d40c486ed02f61bec6188691023a168487d89d10ad212dc7fb89cd184e11fc617852121fb18847f350fb986243c487d84df139943ee87a90f101ea192c25b894913aa144c61a50f9831205ec08c50f7831205ec87c900f0b5e43da87cd0f121e643d40c486ed02f61bec34585a521ef07440208114a1eb43c41ce88fb18460c7418f89caa1e730e402481d10b4a30dc87988fb0cf6308a879c6ed0df61a2a878d0e3184243b45fd90e7187243be16e8c22a1db438c61090eb85b2308a874c0f50c960e42873d0e31842403c5ec82db1845439602085af03a1438e1cf83a1059e0b347e0857f0c4600545ec81d118720bf45fd474f86ca1fb21ccc3990d2e1d3a870c35701fa198c15d8317060e1fb43ba878aa1bf06d40d98282a1bb436c225843d1235436e4968441166d41463159050a1b336fc75e82fd1c4541fe012900120fd435e01b81bc8f870a14143823703ca163a3dfc17f09fd1ec628286950e1206545718371213d109e0cc80ad084e158236cc0ad0f861efc3d887d908521b6486250d583460eaa869c1390d5613ea850c7092141434638e868ca19f069480dc719203543361c08fd2a123069c84850cb834215a2864c3850759431e3748f2f050d43160cc844b0ac13d867b086baa187430c10882051c51430e68c820719ed0c2633083088673048c1af8697067135260a081431a91430634a901ea17f197c34040db81b6035c0c750bd82ca3f440958246a1770e7c096818ea17304b41a550b781ea045a835c2450c0a41aa80ac12b0162405284bc0fd212d42d67e08f32a16701ec82ac5e70489240e1c1905486731e0419c4779825a3f622edc317120517662ec857b0bb505ce07e866302e61de418350b181de03dc01250af807a029a856c46309a1429e8538133059931b63068c6ca1570a040c38314a14f39f485382cea1530bd41748306a14f18ac27d4f9d8a1e3e72213c427214b))) (q (q (ReplayFast.packedGroup 6 0x26440c281d312f3405c6458f6883a726443798fed17ea334c4cd8c7103161be44bc82ed05ea0bc416d8c7f19ba306462f864f0c8e3f8402081d304260e0418982ce8de7334c63885530aa203d47b7899b12f21bcc66e864b1996266428384e516b9266627289988de71bcc3758631207d25e62a9855115aa141c4bc499b9922154c2a8899a9edf31c42a785531ede2b5a81fc6d505e63e5e5d88c189edf1bac2a7855302fa1be43488b630646330e7c08b1a9323153c2a98551132230ac6698cc316b23dbc5de8cc109d61214654840719313dbe5fa8fed0942127c66e91011931330e66985530aa215542818b35198624ac2228f69882e32da661c55319a6140c2a88511132a05f40c28161177a03cc6608485090e326481f8cdc9857104c61549919ed215442a98b470a9e2d240be818519a6141c4c88cc31ede32a42758cc1177a105c0b04f6f8802330e2a9854f169215546618b2c9ed3154c2aa8b2d0a9e2d242098cc3887a32da4cdcb5f0a0e266a648c5530aa2141428989949917153c2aa855321b930ae65b854f0aa6155486d8cb70892154c2aa843d16712ff60c5817d02392f2613c81dc978716ac7cb4bbd8aa615445de44718c4211c25dec0d308e52ed60ad8542976309bc5d4c5ab20952b3602c83c694731c2435d45398e3214e4865475f8d5604e41a54577836606c410e44e99fe61a021f6c57908bd08ae12f822a85870be412f81c485830bec09e8f6e857b1a7c27b422b85ee04f47b481c483ef01cc04841df847204d41a241af81960b7c162822b038900265d6800905b22ec2007c1f51e7900262ce803b03a200242588bc30c36032c5d8830103ee0af2004c009176a002c5e481af177a003c2488bc4835f2f2437a818307ca13f487e8bc3090a2b32005c39f073a056c6154009975200ec2ce81c50ea61d943b8875b0f3a28e40d78bbd1eae1d7c0e88bb1060207dc00482c30af215dc30a861b03be2f0c00382c08013074400580090196077c5e185750c420b067f384e907d906be0e8832f035e0c045d841af858206bc2bc800b04612ba63ad879d14f700ec2ce83b8947311ec1dc4a3183a209e462447258e220ea43fe868087630e7c1ce90fe857b070c161822b8ee21d4a114c30118c50766620827903a106ae392878a801f167401d8bfd049a08a40e8839f074628e450a82bd0456167401d83b10356075c0ec800e84530e7c1d083a315d229ec1148a309837032c60d4c2b8da20e4260dc61b08bd303e13c87d694430e7c1ce8a2114460d544ab4ba98496094c3a28ba8981345040e84bfd84962fa661581c497b71b345ecc5a70cb12f562d390f48ffb1e243fe4b9d865e09e4534415d8a7e30140ae8c00959b13ac5664a9782ae09cc1c64a4f8e8e039a0aecba1152e2f54527839f073a2e741c8815d18252f565ea8bfe949f2ffc5278bd598060b5c0e8830107420e741d38aaa949f2ffc0e88301073e0e841d1839d173a304c368815d18360e3416e8267149d2e762488c10960b16243284a9797fe2a5c5d08bd5160a0744180839f07420e8c1ce82d705ba300c60d815707220e341338bfd04f229e453d83230c9629fa582c1d106020e841d1839d1556299c14c88ec952f2e845ff82db03a20c041d083a32276293e5fe827914cd14fe5ed8b9d0a7e2e82380c1fb228514fe5fd839f07420e8c1ce82cd1f820b3c00f85890c4609245fe853f0e0209cc1c74701981e30145ea848d073e1c041d1839d04e60e340ae89d71826130c2068c0909d62c1454b8229149d14fe1cf8589074609245fe8c1b181e30145ea848d03a2300c17d8279073e0e8c1ce8a6f14d229ac261835706aa29d429f8966973b3eb45ed8b9d17d1098e1318bd8973b45148878b9d176131ce3af81dc973b0e7c1ce8b9d04de43cc1c74b9d973a0bd48978ba903a20e8c1ce8bb504f20e9c5354bf78e861e6c7b84be99836443c5e84bdb85722f6c2ce859b22412f6e8a28c8b17b6452c645914517b62e745fd8bc300762fa46484bdb97b62fec5fb848d09463eb46614bf780762fa48a48be9007644fc1cf83a105e231ca5f4c1f503a12f6e1cf83a1059e2fec5f48fad17ee122c2c4911f17b600ec0e881f5049a44428a5cfad17a1452617e81c30eb61e747b8511198563cf2639d11118e5324617e8c910385451e2cf85d09f5b0e7c1d09110991745145dc8c8b17c1324624780c91f59019e02880669917322c89d8c40991707440fa803705722fec645914704963cf43ac87e70eb63eac3a987b30eca03240d582790fae320c8a482fd091e185c7b7864108be14342058c90a2930ae4890514797b2310412681a9224145161cf83a11f81450e13c83a7056545060fa81c2a23f0e7c1d1911ea27f30ac0e1513d83a2075410d4c2b98561d6a89dc39f0746179c88f513980e613ac1f64b7d840a3cf2017cb7d005e00a45dc4b7d971200d45be510d851e0a945474bbd9752446c5de43eb8e663d5c1f541d1a21a074289bc217023944d62d085d0a26701c40398c412236320a898c2750bce0922897c2650e8944b6158829d151144ae2d386cd0ca144a633d88faa24f162432951258c42034c2588474a2470b9c6285121873e0e8464d911118a1447e03d8248a23b01c4048511b873e0e8c88cc5ef010e092288bc5df07d5003e00787530385445612d8f3c87df) (ReplayFast.packedGroup 6 0x7767a981dc935b22a414e89ac8fc3066c3f0442d885a018c1e447a18f421582309c70d0c25458619f8246a2bf0c6c1918a2ea2bb14bc0d3515b80f60a02851d0a311a945660cd84e50fc1455e46682b1147d3dee77c8f7b08b91f8638a87e108b945565229153856223528a8ca0f053a23128a7d14f053a0a6c464514f94260ac4461514d83c2201a04bc2af1129024e33086828007025c0018092a29701647ea5149854a0a844f55143888a29323f4c7e911920ab445447e9855e0ac44d846138cc2184c34187f90fd11fae3ef87eb0c25450614c8a18a27f09fc307513b81aa0b42894c0590791447e30c80c7058944463069002a1fb10b480150c78092072a860c195206942de1558a42a1670064122507f84fe090a0d7c61b035d419e86f907e8f873f1c3e141738a9605ca004c53f00112f3e0ff8bce973301c45cc42018402019a115c033045540d628290c08db3110436c43ef806e0fba213c445084d2b9e0bb8ae6a067145481a474986b61d2280cc5b520cd061606c818497d316745f44c5f806e317a7e4c035077139ce05990c689db142c27647ff8a8e1ffa5eac4a917a9042e0858fc895c7065457149d78a52406243fc1a51f0d1f5e2959032835b06b43eb445d8e2a117243cc041216d15ae228856a90eb09ac859483d896243f22a8c55113ad20e612c824d1ce520de41c883710f20d5441e483786ae0dac41b483990ea21fc1af8838a1ff09641268e6ea1eb0e3c1ca812d069943ce2ce849f17d1430e8618203041e340a873c0cd01f5437601f90e6a1b716d42db87029457144c51550c9833e4322183c661060d43361bf82330ebd432e03d8077050942de10c8f92a10306842b35073833a42da81fc061078d2d0e0bf817702c1247681f891d088211345a1491da07e247421f8938a0cf17842cf858ea07f112c224843d123d400e2de83c89fdb01740c74fc983ce0c4a7cbc20d21853e5624e84a31bf536d67ca8e9905fa36d27cac2e705ca37fa7b7c2191f9100260048bb8830b06140c18f69a0a20b4a7b3c1b30b8a3e1263fc4db18fd33762a3854b16c5334e302858e8ad714841f8908f0ad605d40bc84fd19971bc47ac4603815a111c30141a7834e1c842b44cc18c4619425f4c03b17d132de03d82468d131c5c3444ca98e3e37ba64cc1950289322e15382b111a131fe38790be98e3188c3294c5f85e2070a619c21300d930660098f5087db13ac1f691388df308cc86643cd81ca0f341f086f8981f0e0c36a4bfd81a203ea2aacf670aa92fde0ab908097eb0bd489440e78192120c0734b85842643922aac03701cd0f362a98555079a2e125edc1ad049e303a5e7c5b304f20c040ed4bbd85a20d324cdc99b13512ed628388a29733095c5c1c14301292d5e31b8b5695ab16c40249066949f07cc7d9499b96de141c5b9499982760252393c0330b2e096c3934993896a2e0a3f1caff053a2a023a3c3b920e602523a1c5e7048d1ce631184b717b51cbe0728bfc8df3154c2aa83cd1865156602584a78b520efa23cc5ab04ca412a238c5f10b1d117e2f385fe8583188c0e9c0d105a5062e132904c82fb16bc075c0411ea103962a98555159900360068bcf03a6107464c400d801a0b040c5855302fa155407284b9159a045a072c0e519a6169c4cc8ca908e23304075910717e903ae045817d030a1544070813f02c213ac244899281cb074c075400d99ba003466980e508be129c23c8c70894f2ef466084191932122c2538c190b3600cc1dc80330b362ef466086170a9e15443cf879b0eba1f9c0e2864104be1abc5da8c7e894f2ef46608617133232a4039854f0aa216ac20c8c99006a166424583b90f3e1e6c39e87e70c821abc2a1813b2096092c04a447985e60bbc645445f81ca12d4160cc9903a72b5466540e599ba154c2a88bf50062117c07281d31f2a129c5cc8c5f1932031c5278f7083a733740728419098103965fa803108f2330407287430f36074a072c0c908be00c42a7855101ca0b0409d8c7f0da6150a23cc45f0aa615447ca847318be0314174841901ce2fdc64c445f894603aa0e9cf7101d7106464c400d99ba2664654807308f2117c0e98bf5027e128404a87390e7a1cec3a1879f0eb6039400680ea83a711e422f89991952337403981d31932166424e83b90f3e1cf43ae8095028631fc5d88c19038a0bcc6384479806200d45fa81d31931117e1258cdd0aa6154439781d308be330406984790afe412c3f1445f99ba326424e859907721e5c3d989991952185c275845f1836031462f818b0aa61be42aa83cd078a0c4c2c282d083a7266465481d30e8e330427586eb0a9e1be42a88ccb0d12156426e8b688ab315642078cb68e8f12bc5de472f84962fd43a38c990b521cbc3f1c25b18311d1e250813f0fc63dc462f879f13361d1c66080c901c91cbe0268f5081d700c409f8f71094203ac3978c9905f630642d48c7f009a43aa527ca4f0f3d324631182d299173e5c63f4c2b8032029a5ccc5530aa23e542558c5f05d22fd256ac5530aaa0f5c1e380591731266e2a985511f2926662a985510aaa0f141e3858300320ffa4c8c33b071925e601d91108de7400c32041d398562644638854f0aa6154466986f317ea074c5ac8979132e04fc2868141179e2d9463f85f704da2b5c1788c1892f326440c2897883a7)) (q (ReplayFast.packedGroup 6 0x383a8d2c52509ed464e29290d2a31317a41215037803202cc81b517f96420a9449c50b78de21ba420f86d4a15742ac41682a510f942ae15382a91041382e0da81b3036e42aa151d0b70546382a04bc097236d387670e917e85430a8415182a9118145963678658885b16f42165083834a420a8abc44b0879007600e83c8a283064c1b183a8835706cc0d8821a812706ac04986e91bde45028aac3232325450e2c285890c1d430e0bb84d088cb11942684f778a2a4702214c6610851334e8d187c0949b05fc7af4a3d82460d647d247ed88d20fc427b47c18bc217fa341c1b3036e0c3a301c3710a2618d48e2855c8853172434143978b6a17420d5c0930dd237bc8d340ad8c12334a049c60d012629342a691a3109e3f1c84b86e90dee234c05684291bde45345218a33072e065c8e58a5701fa180c530831d0f8229740d2856923363ddc28f8a6312c229641b587ed024a06aa3e0c8d3032e450c3e046038dd21bdc30147c18e2a0c7426d856109921f72214c60d0126293446980ad212e182c30086f714a628f48a68a330f82110452b84d50851322e4b0836b14c528f60498a530c1a293446980ad2346213c7e390970dd2180437b8a5d228628f48a68a330d1a188426f84291f7e295a51ec60d14ba450c4698a5314c213840cc870f0ac21f743fc86e90dee37bc8a68a4314660c7433086810c6e28a2049c093118f182c30687c107891f861b8895a8f8344a443f44c98ff2132431890be812745940498c8b14811eb618b87e081274594303860b23461ba437b90c30126137c272915722aa180e322868c8127468c305860722ca430c3068277234a425c37486f70c060ac40cd919d0fba1f0404987ad118e3efc310868c8f5b47341e2409384ee45948d28603033646743ee87f90e26425c37b91550b92024c8a691888c0745943068a3d0e26232486287d90f5a180a8e6c1e1231d430e86182b1109a163a844c465021b134408683c8919f06dc316858e918f231c56f88ce8f2742240f08792a12f45943f44093863a024a264c66301fa1bc437b87c10eee1322396c72d1d8d1326264909708aa0ae431751cb88ca3efa8e4c6d10641430e40b858ea147428c5304f979f2e430a6c6c55b1b1a1f6a8e3c195113927e631c80e30949232e31b863513f110f621e88caa38b1f743ed87f90fe21a0436e8fcca38701fc122442981fa10a28e0c6b52047408c0a2506d8c7223ea19ac69706693e468368f90a36b18d48da44298cc610a272fc20703ea3422702ce051c8207d472f4e05840e07fc7024e09842207f41028e08947341b451c51bf8e1e18d47b051a3a2ca468a7b0c51315c60dc47b051bd8892139430951bba2b640da8dbd1b7129d0a8650582a1128146e614882a911b1384e0f0821c9abf384c1288d5ea287450c46951b792c20a844514e1da1460a8c8b84db58e1e28226cfcdb51b3e387472651b58d661b74340517f94120a8449f4e0ba2fe42da6c6c7f1147135866c6867b1b1d35467058d51049a3582705c25b04a2382a309c5c90c25387617482fd1c3946ae14882a911d11fae22487ea942f46ac154829d142d46ae472829111a146a62908564a347468c8d491aa8f5f1ba48d844298f5e10a28d4c57b23520a328d9c25904ba35628d5d1ab1486468c2bd88d3053246a450c51b1834a46be7ad84130ad146b6289836b1ef546ae2bd91a3234e46a63069128a34f0a348a751a58892285c306843f1495468e8cf87e8862b05fc18a51a189fa13dc09984749faf1c547eb845ca33f16ac2cf8224a33b1c4c2b04d9f9b6a367a6d6cdad049a36823f5c5c90fd5466e29885688fc30d8c3f05199851a453c8a0c8d32282290a8cbc36d13154656272843d0fc11fae27287130fd615828c9c3631ef5464609c813108ed463e0878312a31b1124468518b8076070a639cc730ea528f651e82b111952b2647c84411591462651782b1118d461e0c9836b0fd9461629e9016a30700cc88e9163a1c63cf20b5cca912c505268b184fc828f051c0b58148a16f42dc4e9494585fa25128c0c8030d6545fe51482a111f142de4d782a9115925162518be8812f25141518096928b224c1548944935b0a2c4d689b311a60a5450c47e9853e1fa44d990b711a51d263848748a2fb0f240598280a22307b40319110a2f723fc18d88f0a2f30a9c154890aa2ef0a9c1548914a2eb083c0fd8e08a2e72a9c147893ea2e322fc1548a08916b22f445a88df888622ea146c28d054e0aa414888dea2df017c0f74d19a2de34640ff8d04a2df08440fe8e58a2db276c18b89d299eb08340fd8cf4a2d708f41c7516995520a3c4a0415180f205427cac80f062938e6095813507250a2e14582a905220a8c455429f9f2a0a7c15382a9116533ee71c916907ba0f3c67d51699c6e0f5c67e4e3999fe38f41e98e38a2cf04e41a641ed80c607b2681ccf503fe340a8adc0af22b545963748deea14b34f479283d91e0113a631a84e90ac12d5e31a8b56961b0a945908b0d164e066405684450e1e10a48528560a2c704e409783928517458c45e828b11cd458e14782a11381452647c828f14e5443615288f8851b4434489828d11cd3e568a4829f117937866f08f951bfd457e38286350d0130ae0088c2a9ea7390c16e8e18946b457c51a8317148905460a880a6935b26b414b82af1185) (ReplayFast.packedGroup 6 0x123c69446418c2e190258bc5b5151b167c2ea49fb93c60d544a7491f923e137427289fa95172a2c6918d1b07a23472545ca8b07be0f647674a8b9daa0f4c76f497193ba04723fcc62d22f51fae2ce86b68dfb1bf44b08353130d1f8e2e48f128f5f37c42458dde8f0704942838c988dfb0d9c1aa8a3a8d6f09548c146b38d2e048c81186b68c5f034c317468195c61e0c821460f8c6a18dc58b829915390cde14c8b14813b1ebc04e4127838e01ac112409d8dd237bc3098601013a049c2fe9113066e04a2264c5a718e10cde7958635163a06643878a8d218a1fac3ee87db23e21fe43f891b50d660c8c34b87e2824f02743748def0c26049c63f409d8bc2184c37b809d100e40bc163868323d902762f0809d0b7a183a04ec6090dd237bc4768f2b12e22c74889831b0332198438785e1013a184c30086f7151a112c8de90c509d21f7409487f9070217e434091f50b1e18dc37e84c923ee2a2c486833692e31ba46f788ed0bb625c263fc5fd23ad25c63748def163a3cac04e86130c022a348de882d1226239c37e85fd235924368e5858e89d31c3c27448039136245a3c7c17f030e02244ee478d825225c41b891ea866f44b45894307860e05bc19b46fd8de21bf437b819d025a0dfc85c815f069208e407980ed207227748f390ba8253450415891e8824f1ba46f7915f23b62c74795809d23b20d6c34b8129024e200c7e685010a1e14144858f6d121d049e3748def23b6457c34b835b0e1e151c37886010dee1e041cc866111da40bc08582b9101e049c19b890f0242400c21884fe825306743748def22be1a5c8ed835b0c6a1c3c2a386010dee0c8c0cd874f23be1e3c3c5878d0c061fe41cc87f118fe19847e6890d11da14048e5902f02520b4a8f3c05b016a201c8a182d0a3b33cac31a8b1d0e1e47648f3851306e22a3451c51e7a3ce228a8efc63309c2143c850515fa3be241a3fec7fd22bd47d60da81b104e947ce48b837111e147c61b291f4a3db07a42fd858ea3cf202c44e51df9e6e241244dc89b113a0d7c48248ed91da477a8e9c35906b62632388c71123a52a8e551893a91370d5c1b5889a813b1ba46f7809d163a06947ee51dd85ee37b2579d12d15e62c4a8a0d1e905322aa2579c2991535180e301890a95273aec33c8ebc8fbf3adc39fcf150cf63c4a301c92505362382214cac706362bca061ca9314d60d6c54040ab9b7239e41728e20813b184c052809d0896180c04e81990dd237bc8f6870f1cca022c2b084290fbe1cfc889914106462a3c05580c300ca47728a0c09d0dd237bc7328603085206648f6870f0ac21f7c39f91130fca1e2404591dd00ca030c0558a8f228225ba8eec61304e20892301c6e91bde155c5464429813a47b40cc8428813b184c05286e91bde155c546809d0dd237bc8f6860312260c8c8ed46038dd237bc8f691d9085318043f5409d8dd237bc30991f10dd237bc8ec91ed0e1e15843f2878923ba1ba46f791d923da1c3c2b087e50f1239942bb86130dee476c21491e723be227408588070c0602740f491f323ad47de14c87ad12dd47c622485fd23e1475e8eb891688531f743fc8428a3eb0d6c57f51f38bc247862fc858e91db23b415891e0a3e3244c8d688e6a3df089410e806903e147b63748def1e55479e8a0880b8536225a04ec683013a028c405517b81ba11da533c323063a299a53fc31714fd23b68f38aee8bb7176c8bd89148bb7176c191831d11d9176e2ed88faa3d7262c4b5c29d12d547a6594829d1525477e47f91df1201479e14e8a78925318d431b8928a3cb47941b2836b11314796453836311f9478e416829b1041478614c8a7ca3bf0a6c46d51dba3b62362889d11305620a7453551db91f20a6c47851ada3ae0a6c8d688a2a3af23ac14d8940a3ab06947ad4fdd8ad210547ad4b219516243648688e2963b2c847ee4a8b95160a7414c8b1c96432c8415891da95172a2c1588a9e9fbb475c49c490d921a0a6c4974aa395460a645914a8d9e563f7454684e516432c8414c8aa0951b0ac414e84e515193f767ee84e512713f7627291d69e5747547958b2705322a9a795cf2b1fb947568ea893ea3bb244c47c91411145476e14e8a8ca3b3066c8e351d791ca0a6c48851d59e5624528e9c70516493e462898f908f4308e404443e38f420f8a1d4c7110751474674982df1c85473e7178e8505ce3b82552c29b1549473631182d0a38b119c26851c1a3820f541f08d1aa3833b541eb8d22a36f3b9476883d91a3d34c66988ef107b23c4a8cac5bd07892d2e594898b06be2bfa58fc10b101526261a8836306ca262254ac4e309ba2a5414d8b4a961f2c3c26e8b1e9ccb167c1cb4e539ca609e47324bdb8eca2f6a4b4c36306a225a24b8d19505360d8c1b28970a32b0d8c1b289a8a2ff1bfc37886fd0dd246da84bc34d072101e603c8077031d184e3099096961b036419e82cc93ff01741e4491f940a13644ff48c78106063a309c61301261ba46f788c70519184e04986e91bde0a3437b914d0c1a184c15282a7127e240447c891f22fe0c741b091948c271bdc04986e91bde0a348a6860d0c02247458682a922ee23fc48888f109ca0c6c3094b0d81261ba46f7828d0c1a18045938b21122613945864b1f89aa2c52587cb1f09c62c3a8dbcfe303e1469e0f880111ea143fe87f8e2f049e)))) (q (q (ReplayFast.packedGroup 6 0x13dc27c86f1211540b609c902ca46348c45b452378a4a221a91ac92d089a2d82234c54b0a8e22242a68b370a922d6437880ad08d2469259fc54d0a922cfa351c6a30d4e163a919c59b090e1ac417c8640a46318d456d522f99a212742508b41992e441c5f94b3f967e18cc5a0522d809612bc1df522b8e4e301a914c49d198d489e91383db07a2323a913cc5f0bae15242a383db083a10642038bc7198e328c5cd87a70e561f441ef8b931fee11ec28c920d027e32f42578beca44b2e6c911c13f0f4e48863e88518a43f1c742b2521d8bca163a1d9c54d0a9201d42ef83b298bf16a462f521b8e32159290ad12917252e6e2a6854917353f9e2558fe6a41b15242a5861708b1317e2cf8c5f23ff0f441e78cc898bf167c5fccc9707b6323a03ec07700fa3d62105c20b18bd2e6e03983e88baf175c9068c9c8baf175c8ff8b9a8baf175c5fc80432429486609f8518a42f15242a580c908b548562a685490a8e16a420e83bf17a61064203847b19ae32ac09f80730a32483e1f48cdb9eae1f322ebd20d193a012c9078cab242e1ccc90a8cdb0b4647fc20e83bf17362f4c25785d700e6086460e825b017e00cc04852178a9a15247ab83e900e610745e9521587b6333a909c0d30049175e2dc8c390bae48463348fbea41f48342038c9ca41b0f3c66751ff87ba333a82ac26520a908b612e832f04f208b28f3c48517d1003e2ce800e9eab01347aa505d90f21694825811a899741742654fd783363f5a619c04100ae30ca8c4d18922323d628f0c6430c9202b284fc3a10cd61c0a836c06320d941ce0d285669adb19a43454d5f9abe096c1268d6c9e5b3cb40f8506d8b8a0f227c7d051059d1dce2cd87728eaf18cc83646258c52189438142b584b61c9c10387570ede0ad276ac5bb03dd2c3e30f861d0e052a562d786588fdb1a8c3f649c181e203e4800455b8e12143c31c8697213e156a4dec6670cca163a455c5f323c121fe0f0907904ca0872307cebf1d92122c754454f820606943358fff02320b0486845318a62159229cc66b2299069e3698160834322ac4e088bd053227aa00ec5370342153c8f392031daa26f454a8105161e42ec0d385690ace14e40c1812f02561b9c22884d1003a21fc7c791ff20e603cc0a68fe70b0a15fc2e883bf0c1e3cac271860395e6180a7c7c05900d63e3a43fc1a1152a041443f811901e646da54ac5391529482e2e08702a413436c2e852078b0e1604902c5d10aed47f68f685d89e4716ec10d4a959e462a548e083c487ff17941ff4a95952a1c848644a958a6e479c76a9205034247fc07a8f471529232e46591fca40b3c8c56651db8086129a8cac0f5214b2d0c08c50178b4a28fa54ac1a124062a5255bc31b11d9183e1908ab71e56183c8524f23834214dc79149bd834214dc4de8f2388a2159a4dec181161e26f400c83c6961f479c29b90170342058476a8f22952b465454a8b0ea32b0c8479588b311da183c18d8ec8952b2a547955183844a086c2dd9146a2d7129c21049bd9daa017405c460f8c1e24a2459d11323b522ae45982b1053622aa459c9bd053a22ca84dd077050e18348ca4ed5834214dc84d8ed501e603b48c191e7034e15a429c86e9023a3d2408e8101036a25c4833916aa4071c742b4509ba30614dc0d08569023a1ba484d520181e603b41d19001031e04ac81c51ff968604528c1c3a30342153c76a8111230604ac057818ea307068429b8ed50ad21ba407980ed1df7437c012900100ae0a1a76ac5370342460c2b44de19daa3bec6f051fd91f627dc31c8a0ca3f727b48fcc8bf0562282272cc1f5040639628c1d1e7034214dc0b08181025604b40b386e9050a09a43a14ac983660a22479cac9089a10fc4794f23834214dc2b384510ad21bb437286e70f723efc4ff805d0b0a02e484a8fe6956f0c8447d9183156e2afe57288fd05622b1a55bc4e30c663c8c7738abf06ae2ada791c63309c6142479151f7a1c630d28f8c10302292c162d38b050bfd47b610d91eb8b7617428f4c5850ba128fe2dc85d0919b233451f82b1054a294a466c8cd121545e649f82a514c1233649282a7119928fe51f917916253b5676a8f04a3cf14dc0d084170acd29165229177164d00762c3801ca3b34764886d10d15860aa4478510d854e44328ecca23118a0ac451451cb8b0a27fa8e0c57b0b0617fa8dec3cb00ba3d628dbc05900d946d62f185fea35b0e1c5624f95821e3dac0f68f94879b02940b3400d879a00328cdc1a5231f1c747ad518395a22af415888f4a2f716e42ea49a986ae26a2704c7130e122ca2388cb6716e614344d142019d4a0f5475d402b805608022f4c5e91c111c3e387871088cb19b4232515f834a466a83fc5e920fd450633691caa27f19d48c741ed8b8a07b23bcc3830ef144462df9110a25b16f42c751178e1e15722dac5b52087168c2ea4ed19dca0f44768502380b2400a7b6c8011bba126423f8df28f33145c3e787989e4309547374ed59e4212346ff4e5f84aa2fa24fdc9fb13d538262df913e9be316d42d285d49bbf3adc68a83df1d8d35ce8e091b699c7338c1ec8d729a7301d488b4d298dfa290a681c297055a215a678cdbb1b92122c6e04cef9c12397c6814c999932128c2468ec299333abc2478ea698ff31fc6778cf1091633ca63fcc7f0946123469c4c7f9a5e) (q (ReplayFast.packedGroup 6 0x15242a5834f06d60d5c4ca8f3f160d0ea635a903b075111a61fb80db0c421b9c7df4437886a036c31083f70dce15242a585471f7e2d6221ac0db0c420fdc37486e508762cba1fdc26f180d0fde06d843b07ee10d421b83fb0c4218742388469168e1342234c5490a8e11a2238c3fb086e10d41fb85490a8e0fc4234d141169d0fee62f843b086e147c234843507ee15142a39237015a0f04351858f07f63d640c684710e05147e2348437086a0fdc06d85490a8a151c21d8b4f111612a425983c1091e317c056858f0a3e1bbc37d86692411147e268818703123d642f5870288d3151c234843516cd11a621b843507ee036c2a3843b07e248e431084630782221c234908d0b4e1a8a234c0db0c0a44b4234851e8a530fc48464437886e0fdc21a85470a962d24444854916b2036c21d852d0fda0fc42d380ad211614a2296c5490a8e152c5ac83f10a92151c2a58b5901b610ec91c84ad0b72123a294c6a30b1e0fec27e4437886a152c2a383f7169215242928b58886b10ec8ea43f788760fdc2b284350a6a0fda21ac0db08f610d433b832087ef10d433b847b01b60c842a485470a960fdc5ac80db087614a42a485470a962d6434f847b07e246843109238886b0fdc23d80db0c621b842a4854502e205b436d854b0a8e10dc5ac888919ba14b44cb8ad701c610d41a78f7716ca1a7c8f086430c921b4435391a1224a0fec5bc856a8d4f1a7c8f086430c921b447af91a103060fec2b5c1690e0510d621b854b07ee151c296899715ae038c66e854916b211ec06d85450ad62dec5ef91250d4e3ffc21a80d102263ca44968b87017a2eda353c5490a8e152c5ac8af91e96313c15d8b0902721aac1a444358cd63ffc081862303a604e48168f75086a063a2b5c363200a2c6a296c47b07ee10dc2a3854b01b615245ac819d0a5a317c32c861f0a8e152c21b83f70a921f5c5ac45518c422f62296c12f0aa214b489286cf02c510de2b584368baf16e461c443787ee15242a5843b167d0fde21b8cbf07ee05e421d8f5a88e31bbc2668470886f0fdc0c6854501b610dc58781810a8e15ac4eb83c10bae19a438186a70b4e48ec2c745d788f60c8406d4437886e0fda234c5ad077e005c2c743f98a92152c6428c8d1776032c23087a917350fde06d83f707f21bdc23484738c423efa234c0db08e6169c05643f987ee11ec06d854508763d641fc83c108d211cc5a0851f8b42123e8ff8bf888e715242a3843b23aa222a234c5ad077e005c5a044318b4e48721fbc43b07ee22121fccb0f0c4218740c484d087ef317c06d843b07f21884302860907ee163a1fcc6f709a210c45a343f78a8e15ac91d40db8876036c1fb91a901b60fdc29083f90876036c1fb848f0dce147c23986e50bae15342b3817509fa11a4599844d12310fe621d80db07ee123c373851f08e6317c1df8011002e0fe41e4451f8a3e42b448dc1770acd123e2a6854b08e62ce4226891a88e70fdc2b580da88db04cc012446988d2125c2498481192613c46464469991e122c24e8cbd09e2331a1fbc5470a9a11a4440854b166e0fe423683f70cda04321fcc0db244e317c33885b9199211cc1ee8b971fee010c29290ad02fe0fe21fbc5470a9a11a4440854b166e036c62f85d707921a8c2c7801108da04343348b45091e0fdc8d2448f8a8e153459883bf09c632f42458c8e88db0f24008912901b6317c23183bf091e48541e98c8e88d3036c1f88b51078211a406d846d08c6317c21d8b6d077e005c05686a31eb2060420c84fc96db11cc21d843916a20f0423484cd18be2dac7ac81790a8e17447c18b1c96d71ba4346839696a3152c2a3923488d3036c1f884688f7f123c64783d31725123e1ee83cf171511a62a585470f7e036c62f85d7087648f424784ff03023d642348b490c722b5a247c43b01b648e42a585470f7e22249138c5f0bae1a8c2dc848f0a4a2d225a3c17f030e332c27f47bf81b62d1c37b86f108621efc2684b478876036c5a3818711092d1e21d80db09a21bbc597c471110b0fc47ac4471830210cc27f40db98be15342a4854b0a8e036c4428b59167a222c59783c1168e13443368470968f15242a3854b020a2d62597c5d7110a15242a38b6b2462151c44285490a962d6406d9210910b15242a5843b110a2cbc59fd19b16b92cbe2a5854916a222145af843b0bae18cc4908b46910b2d4406d922718be175c21d8885165e2cfc1e085d1091d2cbe8c7866921852216442843b01b613440bb8f5b0dd2463c2b3818716a2317c2eb852f247e0f047ac85d1080a11ca442c43b0a9a152437386f70aca3d6c0bc88851eb214bc597488588761b9c2b286710cd219b45a88c5f0bae14bc2a4923f110a2d025a8c43b219d14c638c853081b732fc21d80db124314bc8394473a44e33241e78c9681b732fc2eb85490876036c2b2871d0e322db206dccbf0876475465f853516de489c62f85d70a92151421d86e90dda1c742b1923f1242036c7ac844d08e60f045a885d1245d2dbe2eb8549087605e42b3918f1eb61c642978b6d924211345a88b6d0c662dba91fc54d0a922cfc5974921924224d4319893696cf15245b3522fa45e33242028497192d32fe2a4854716cf2d9c226893096830fcc2c7448f88f632fc245848f168148f621d92390a96151c2948b64a47720ac226888ca473) (ReplayFast.packedGroup 6 0xd3c0bd81830bfa10740ee81651441075e1cf83a11f82315c16f81a9005e012c1a786f50dda05ec0c1839d199a075c65d80d3095e03ec1ba8cc50daa05943588abb158e0d4c0528a2c86eb06a420c802e83af33341cf83a11f82315c16f81a9005e074437a86ed07460e740eb82c5883233120ebc59b069e140435892330daa2b1c5598a750fea2aec0eb875d06a606fa118c1a9083a00ba116c0731705077612987451891071612581d10d4e15ac62441af883633120d4c1c517d606bc04581a9076e05ec0c181a718fa057c0ee813d18ae3eb45fd8ccd0982377417d897683bb06a40d7808b038a069c63e912f18920cbc0ee41a7873e05ec0c1839d04de0e340d3838e83bb07145f581af01160e7c0bd818318fa057c0ee41c5835e022c0d4912f189207441cf817b03060e8c1ce8bb1228a31f462b832f04f229a454082e312d20d9466681650d9a2a1a0d7c1a9221e2f120d4c1a9035e2f1416190f8835f06a43538c49045a1b3c608803b03a20e7c1ce8255072204ec8fb800e835308b460881a918ae00ec2ce839f074631f416f837504be26640e2875b0e7606bc62485e7049201bc04880bf082632ba0d7c2df04be07143a987710eca01c41978231035e3edc2bc8cbb19420b1431084a909e2031423b437586ea30440d48c5718fa08b42d3803b0b3a0e8c5e290f910ea31241978253035e32ec31084b10cb10dd660881a918ae31f416f822d007616741d186af0d9a26645e290f910ea30246248759065e094c3c281af06ea32ec09d80d309623ca24ccccc5182206a462b82df045a00ec2ce86f50306097c0e291e721e61d6c65d8beb0e7620f45cc84fd22363122116c22d1999122e24e8fc8845b30440d48c5705ce07441cf83a321f208b45e2887518920b0c5ce8c7c85870e7c1ce8a96845b0e7c1ce8a0f093a33141168a1118f908b6507848b1976034c23d81a918ae00ec1cf83a304be0b0c3a9875b0eca1cec1168c490bce0924009806f133203ea116c22d03a1283e0d48c5705ce283c3538e5f189128460ad8c3683532fec65d8fad199a0edc29f839f07420e8c7e082cf059a2fac2c4801f0492312412a81a8941f31f412f8be893af0bf41738beb1f82315a4d1c3870759154e2a9905288d7118c8c94133826611ac27c42c38b360b0a4cac59d1f91259e01f92128f771eec3ed44ef8abe1f24277492ba3823fea48dc37d075924662bd85850cb1231e1ad830691131c7c8034887848201fc46347bf8cd61a423bacc9919e11c862e685cf0b1d00260048ba087ff0ffc21046d180660714871808e8d8f3aa475f848d1b85174e2c385810ba515be2c1857d0ba114de0da8ac8876314dc84042d58cd60c42114c66b100d0776170813d12e5076e215914a83b300c409e8094805f0e7c1d1839d005e076c3a28c4103b2093c5098a1106a2283a0edc02f069e05ec0c183a303b609941388c4103b22ee40ee8c511f5a451464d8be102be0bec09e896683bb07441cf83a107460cbc1148a7683b707740ec826b1772092c0e88c0503ea00cc0178c6305d606f43ad873b073e0e8c0ec9119190601cc048802f18c60e9c1cf83a303b2179c124801f03a20e841ce829d03b631441808aee83bb301401783a3073a318c1d382eb14d5076e1cf83a1059900be0e88c750d4e31040ec81db171201440fe82d5049609cc1378bb9005e077460242d598ea1a9c62083b1049a0b5460243b198ea1a9c0ec83b119360b5460286d121f10b561cf817b03060e745d8838f071a443c0d341db98ea1a9c0ec8c4107460e7436381db10f23014126914f1431076e35381d918820744125827304de2ee460282d5006607d464181ad0ece1d943b087531e7a15bc2cd81db04524482363cc75192a1b1c125827304de2ee460280330e4e1d6c39d85fd177244cc1cf839d13320e42363cc750d8e418463a86a703b20e8c6208251180a0ec464d86d117c20bf450746d1873e0e841d18a0f1f82448a363c39f073a2ee461290f88d4f09a43a242d598c6446c0ec81d1073e0e8437d83a3229616e402c842b0796321c35380bf11b60c0462882d51f7d1a9e2068bb88c3b16e454645eb807e439c0a78f728aeb01247c941cb84ca072a2b5c27903b915163848a3883bb01c42a285710ade077411745459e7a14b43a985750eca08ba296cc731e790c1e18d82bb0d2e1c1431a83072301123e0d28118860f1dd43c0830688e707b405b906c88db144c0ca90a0886f05dc7c044358c9a19142c743f78b720f1206dc43701b610ec21a83f70a42123c2d685670aca05d438e846d0c4212b432843f781b610d42d6843707ee15342a4854b08762cd429684b30a6a06947ad918f0dce11cc328452d887641cc21b448f8e32148c2b2446d89f61b942b24137826e11b221bc3f7123910d61fb87bf2296123a1fbc0db0b4e10ec1fb8437086a036c84786c70a4a196228fc9a3089a2282238c43b124111a62d38650886f32fc2a4854b086e2d6c226892a886f0fdc38c84370cee10d437380db0876317c3288469091e0f042e84469895a12cc48d84d0886f10d41fb843b197e10dc3738105034a41cc08c8fe71f7d10de2a4854b0a8e2d6438e8b5c886b0fdc21b87210e321c7421a80db0c461b9c31886e10a9205b436d854b087611a45af8b1916ba41cc280847107520c748178af688e3))) (q (q (ReplayFast.packedGroup 6 0x1b2503c35f158d279e6bf8edd027e373a492c19503260644488490b836e06d4355834c8adb2074410881b105e207c8708826834315b40d048b7830e02c405a8a0702391f0e49289e7121622da326c6450c9a1f0a608c2170ba91df62888a3c8eab1df43aa4c098cd60c4a602c71f06f240125fdc71922bd2fe61bd8b9697d70d94191845c93471c6c4d14be983de0a1a4c9c993092e11fc7614be1833a057c5efc17f02310d4e0198352828b064c0928144978b080c0fd8e06977316748c54b9d8cd60c3a5cbc12d068911862a5854908c125e62ce8978965f1ccc7ab913893132cbc4c44b9399520e425c8c59d1e791f2637786e50d1915766fc848d1e3913b628981950e12134c27687c90ab92e2657c833b07550b7e6548612858b0b7c1624af98346040c57c8310970f0df45624b8386fa07725bdc19f1f052de637284f696df05d437283ac96db392c70d82dd1c4d2c4e34b8b1295732ae45714b678e3637ba5afc0e30c723dda56fc1a524051b6656f84d90db12d7610c900e96b746cc7184b518cb631b25a5c19d21752cbe1b58230931308c44c48c1e88e73af472182eb1dc10c1e83b8c6d1599043e65487e881cb0c1c1d180e500b2043c59f818102f2061c7d7803f0231043e183805900da005400990770cb62cbc8368fa3222211cc1d1810f034643543dc902f067a0b4c2c48269048d2d1e71d8eaf05e2378a087c7e9204a043c188880f09a12d16908880f1ffd2d065a082f905892d065a08da105c6365a5a0c2e105f6387a59fcc6d20060a1a599c6c90d821c0a598c26907292c9e2d38af6940f259c08c430780b207b40368041060e15b465485d903fd27860e881fb03ea3002183c30719520682183c3071387270c5044307935a0c1c0d049d986fe4022183c05900da010401f803d0026068c18383851662057a183d1ad164e27641bc8307075e281a4eccfa1137f26fc5014307964e0c1c1d789e0860f2c9c59981ed16720164036803d00260104898834f13b20c1c4db829d13a52ce60818b2f0625276659383af13b12cce1d788ba964f01945998b27166f112445e4b33a35a01940cc844b07c6282c4a791bf13a52c9e4498b2711792cc60969130965f170433a8c3896533dcc0b04b27832a0f8a3d0c1350f410f8e38985c909ca0f8a58dcef11e2a128c6f34b198e3a1a42589c513032a407a4c2c5c10cd230e20ffc98522ea07fa41fcb1313950a6e423883f05362112589c9d3053626da4dfc8bb053a26fa510c5e10bc61c0a4ccc99907590ab61568a209617188432c4a219586288447c42ad855a23c415789ca855b0ab415888ac96130bcc1758ee6960f17ec2fa858e9603387485142ab92820aac5944af98dce3e02485c2ad12152bde7e3858f0bce0a1256ac7170d2126a6718825b1b01261e5a589a9130e0dac58549a986aa26a2564c57d224d2aee4f9844514052aae451829912dd2a5e2b38565151f05e43748284897b119c25e4a878cd2471253bc6f70dd21a4253ac6430c92163a538c3851f9529b60bc828494d30de41604a459c8a19ec7234a39889e1d22518c3f31eb1288615589d2922b24548fd4a13833a480408c491594260abc1568914942724fc1558b26941f29148bc917722a5249649289f505562c4a4f3c2af0562279a4ebc3711601270e4e1829d117d264e75384811d5d239e66982868feb179c3fa442b8b1210aa2b6c56d1326239a4ccc179050d264e14a82931225239e47382ab151d1ca63948e56839f084c0e741ff930a38040ff8e28930b081c72c49739c5219e471549698c4210c23fac743048601fc1434785883e058a3a2c20f04063912368c80f07f915ae33484d089e3179c1358cb6863f0c7c55544c1820645ba23bc1a323e110ae11b8804883710ac81f43758b0a15fc2e843538c2e1dca16fc2e705f20bf46d842c5858a0b9417b8e86858b375c16f8db684c70784143424186e218d435d41dd8e3e40120ebc241016246220e2c57d0b1219620d7c1af11820ac44f741af855a0abc48b41a9835e31f40d4802f038a30441378f54838b06a401785a9035e31f40e8839f02f6060c1ce81d70d9e0e3c1c8827303ea2f1401981c500a22e4486e8ff7096605820ebc1af18fa1a9c62481dd035200bc37f818d0dda05ec1d18ccd0b36075c1ba856904c629c420e8407081e2f147ac8caf04aa01c4368844514d9098e0d78c7d0d4e28c20eec1af18fa0e7c1ce813b072217f41c641d7873e0e844eb41af835200bc0bd8183069e075c5f58c2303ba04f40a081af178907760ee8263073e0e744b9897506a617f451041dd83ba075c5f582e11f5a315a131c1d717d60d3c0d4802f073e05ec0c1839d04c6106c5e2815f027a08c2131c1d717d60d3c1cf817b03060e746628163028208c6874898923a626120eec1d717d6333417d826304620772131c6f5069e1bb41ba86d483bb075c5f5834f073e05ec0c1839d21e22f120ebc1a9005e012c0eb8c1113260e7c1d08fc118ae077466682e303ae30441a786f50dda05ec0c1839d198a1b543588abb158e0cbc1aa8c491306098c0b241dd835200bc0eb8ad51821075e0d4802f058a06a401781d7097216b41cf83a11f82315c16f834f0dea05ec0c1850103ba19643108cbb09f610742038bc502ca32840a184eb12f507760d4802f073e0e847e08c5705be) (ReplayFast.packedGroup 6 0x2d32434c5a710b9219e1328f5490cb02ec4614863a29604721f6cf570f660fb2153c2a70a2614144bd48618b76175242fc5bb1ff521762f386cf04d217fa42dc8a7113e141445040398b2a00e41dc485995d22ee242bc4dd1691215652082b114b9214e14c892290a30064036484d854e2b8235ac6390a2a1ad2425c5f10bee26f240ac5df165e08b22e9c0b1016a42c2153c97d0a1a2b6a147c0a9054e0a74147886c860b0bf46d7428f851e0a9e42585810b0e48140d881b30ba62052147c28f01520a741538870851f212c01080a9060a0a74147888f109e0e1c1bc8891118e21da425cca9060921260529184908b06748ca484393ba045a420c5a722c920ee2d08658906f167c2ff406180c23fb241ac0870bde0912418c19d02c500360ea8fe30b760032417ce3505d2385a416c0b5004920ae0cc91de82471a5c091452788c642b42938a4c905310e483644ef80b2307a092c125032a13ba223c44711bd1bae37586e903aa07440c78f2f0206277486581f0904f1bdc374868a8bdb16ec0d985a10d0e3d8c58785ed0b1d20962dd8c108b7b16f490547fd86de3f323a7c3230ffa1d3a35cc36b230e40ec35c4823a35645ca410c821049a40f2410ce0f04a2355a40fcf630bda10d240ec6390a1e1ad21cdc19507351df60ca877c90370e944c44817869e2d022c6c1a31711069e88781a6801f00ec007438b8b1a0e2a199c66d06651f2e38e87ca902700ec5c8448b8b32122a105c59704151fb638a8e088f6314943f640db81b62f9a3cac0db19111e0e06d8b8e8ea3036c65a474d81b632ca380c0db18591aee06d8c548d67036c634460181b6311a2c5c0db181915b606d8bc08a6f036c64f444581b632b2221c0db197110de06d8cb0884b09dc0549000875b0d7c359439b8e123e421c5c66f163d0a8e12582a28667161484443318e123d8215dc24f0e010a4e1a891d280430084149838905750c16054830505320a7443e4305a3c602a215dc305215602a440b829d109d00861498ac5004202a418282bb10990c162fe8292804300840db81b505263fe4054828f103d008612580a90042005c053830510260a7441d430586ba1d32149c5810b160a4c12585fe85270a4c19980a905770a6440b42938526435405481b7036606d48fa833105760e2c90386bb106e103420b8347068a466c37881811eb2247472a82791ccd0aee86a82bb06090e2e198833307160d9418b887287174354199833110de1ec421b838a86630cc419983ad07360b64054829910350e6e05481b1036606d41cd43ad815206cc0da8e528737383413c8e0287170d941b5883486674354054887d053a2082198c0a9036e06cc0da8e6104f2393a18ac0db18f50c1635d88368537029413a4293a1aa0a6c149887d015209dc681429b815209dc14d4293852602a2181c03518690aee0db81b3036a0d1c1a286ef0629048e0918b5e854f06dc0d98ff482e705e47c040a9884a14dc3c18453084a0c1405484430662111441640a9860a109419981b7036606d486f82810dee180437486f1105a02a40c081871c160d346f78713104205cc153881682e720840cd881f103a151c1d6830302e620bc40d856d062e3f5c282850f0ea105ce0cd839b0716206c40983170576048c7eb81730a22141c4138751904a42b44144303873606dc0d981b51d0a39bc1818e5a875b0d3c35d882286671d44182884b084a06dc0d981b521be0a0437486f1030205e41a68333108e210c42283ad10821e54864838710621d244244333866610923a8c84b084a0ac442383338a6e06c40d9821b229615da198c53711050c163c18425111a437c41586e9056237bc43d430386620ccc18183050ea1212e212853710962144221882d088a220a428c5810b0e07cc0d881b30baa3812425c783111a0abc41544438f06109429b884b088620aa425c783084a14dc2278447110120ce70c8e2305b63672411c821103e0d5440944438886208a40cce5703f23b1a3e5c52f0ac91ec6435886f06ae21a229bc0b70c1a14da3c1c42521be06cc0da828102f21ba43c185688f2b0aa40494783884a437c0d981b5050205e437484131eb51dee7908d7e8e9b06c40da86d70dc7354c1288e0c8daf093412d8d628d7702948fa4425884a218a21bc1b7036a0dfc5cb4425884a215c1588818861f0c3c18686e7086d10960db81b3084a3fd4429442599521b5c35d842510aa16340db886510a20aec18d8e831f4e39e22e9c5d303fd1b5e212885510a20d641ad8867071220ca35dc6bb16ce219a35dcca910ca18d44284425836e06d4212855f868a2dbc1a3442586f2212c1be886710a206dc0da8bf91066163401181b10b02005c212885b0cb203ec07186391b591096212915d10c110961be8867069e06dc0da8bf910661aec42f86d70c6218d4432855f08491b5e1be8867036e06d45fc88330d76217c3d8844910c5157e3bd874d036e06cc0da871f0f922e74346834710a61974334834f10ba21443c180fd2151109635d885f0d2a1c2428381950fca20243e5855f0d6a1e54318842510ca3f34428442587ca10ec35d885f0a9206dc0d981b50e3e1f245ce868d069a214c32e86f703020e6c3718f59084a216235dc13912151ae635d86d70d71308e45f88b909b622ea400c5bb042e3f922aecddd10023db42ae4c1f8086)) (q (ReplayFast.packedGroup 6 0x736125821f039a0a9464f824b043e3d542d58f510026010482a824f0de631cc1eb85e0849f327c152821f049616ac7a8801320aa01047aa824f04ba33846b283d71ad10a96473821f049616ac7a88041054a3d546b942a5854a239e10f824b0b563d4410a8041175200845c7828711ce1bdc37486130c16181c536ca750d190a9610f824b0b563d44020822303ca097464f8f55004226645368c57054a321c1d3889d06da23c2536cac514d9327e887821e817301fc05c435d93160d7457f4c7598ea327c775867d1dc9327e33d867f1dcd326e64d8d7e8de735f41288e6c81d31bcc0744c9b9dba3b5c6e787411db11a2e4de868a94db0eac6208a6c993335846ba4c8799c635ea63acea31d4219e474e4c69a0523d42441cc691afd0a9615288828bc3178473849998c162662639cd0b04a23392634c0bf0176347262bc021043e092c62b8999050a31042a08ba902cd315e0c081791752057a620c5ab08bd2c2e17788fa91070aa48cb8c568dc732242ff430b83aa0744441830b1442163a2f0c2511b0116fe00d8efa843f1b8c585824b0b7e178420b821e8bc3456c2f08c9900a60a022dfc6e3082e16fa5e0c18102f2058a545c59f104916fe10f80570dc62c2c12585bf219617823c2c6ef0dca1a2a2f0c03d0042029c0ce90390f09087e371841d043e33ea2dfc0212346184c2f085be935330246ce49998dee1ba48d186130bc21f0453a868a8dc7087c3718b0b0042092c4d4825d151626642078d550dae31b46ac83d72296337a4ccc21f135209745858a8b17823554620859f0dc6179c010824b0dae2662620d14b188231b25e0c21f135209746ab8bc107a6337a5e0c21f15161b8c585824b00421b5c5adcc6d22952a2e545821f135209746ae840f18e63552545c21f135209746ae8a8b1aad26a610f86e30bce2c2c1258b5b18da31d44d44b5b843e1b8c5858021049626a436bc59f0bce1b5a4d4c21f1c662d6c10f89a918d12d6e10f8e2f15170f6c5ad42fd9d460bf46dc46d78bfe0e8c13f85bb19290b2e165858e84b32f04770421f8dae179c12c8b0b0496087c20e8c87082e3264545859f133317fc10d8998993301ec2788021215e04b420f8c9911ce0a1c2fb86131f8e190c85b4c99807a05e421280ed02c5321e36b85e716160e8c010824b04fe321c2cf85bb0bfe32562e88c89937a21ea643c24b043e1b5c278807b161609f412c841d0042320c20b8a8a990700f48578c7b93ba284a10fc6d70bce2c2c1258c7b18da087c63ac59f0bfe31d44cc4c7d98da31d68a5821a93332c5c14f871b1331087e5858c7b18da1b5c2f3825b04b2092c63a8d7d0b5217fc2078d7f123a3e8480d87e902f2087c811828698eb096412d8d8518f6087463a4c7b8dae179c12d825916160e8c010824b04fe31ec6c2859f0b7617fc2e889bd0bda1c5c3464c7b84b6096458589a91afa103c203882893530f544d44c7584b609641ec80e519c920e636288de8daf096412686d7083a39b45858fa3082e43fc1e8883907a6452c68545bf8f8216fc53a90b68dc71b8c127825d1a9d31ce1ea8b5a98d3103c7164c6385ea38d2585d0d505191e1682b8784935346cc4d44aeda0ae063a2d6c5ad095a2c2a3d1c9dd0f4528d618d8aec943f28d450f8a230aab0c7447d44418aaa435a21ec4410879317e361888c98af0a941548ac298ab0a0c8cc4c518d4613da627c0ff01bd292e0818a4a98933cac26e8b208993188c39084c8984f3cc44594c0985e20bd472141bd984e06f2525cc09062616dc2e84441a2ae1104525443d887a2342623c6f509f931062dd8217208530de0199114985b10746a143eb84b60faa614c25b18510fae614857107d515ce27585710ae644e43d48458985302fc019916303ed0fae05f807307d607da3e5c7cb123907de01981f6821b19a40864c2595ae23ea608c43510e10216490891c81030214040888e981b38940fa8e568b6b307c02980570b6a2fe62ec8be7995206822dac5b5050d2f0617e8dce8e83032409f803107da1d040744ad789ca137456b4bb997720bc416c8db2977336fc1728e7a973b04d45cbc13100492e460148c28971f05e48184b898742040c0c74b6f8162114a417c71d034a19ac0818229226e1a4208ac3a3020a067448587b9022a01ac82b42c5858a20bc6cd4b5f847a04d482282848a471c64291856889eb133427984f50e06018487e4b4d8e3214d42b44b4b834a2d06082811880bf017c02d818e966722443d7c14b031d117618b845c890f1ebc2438df3093a376a243c485090e378a3d7c7af1bf92cbe1fe910a96530cfc0418742963f020c0c74b0f8cd61a2a574c69706be11b256dc4b10aa1271e8f486508e5f0c644e388fb063a272a030c72f00c117b639785ec8b7b1cbc2de481f8e5e207a526c72f1f1d29063978b2894431cbc5104a138e5e2d2a4f8c72f166526263978a12910f1cbc44345eb8e5e17aa4bdc72f1ed1248e397920892171cbc90040798e5e01e2312c72f0c49237e3978b0e91871cbc79648a18e5e3eba44fc72f213d224639790e6911f1cbc7b9488d8e5e436a441c72f20a12206397906e90fb1cbc78f487b8e5e3e6a43bc72f1ec5033639780cc8e071cbc381418f8e5e063a439c19d214921c64de868c90df015c10b901c889f113c4f8486d8b0a15fc2ea486b89b2) (ReplayFast.packedGroup 6 0x1fc041888e90b311fc24c8dc090a3005445044c189824362387c8591de11a0e009885081bf188c06f43118e1e1c24595410786221a0c0834b0f9c5e081c76f4af19a2608147114ad1840e3aea1d4c70507512956341902a948f098484b4a3584720d3211dc02104760d2a503c0d9031d215e42b8b528597007c09a8bbc847708ec165834893af281c55a42938526275a4d4caf109a1118e23184f8933f020c124486b89be1394435498d840a3922431c10510c524a63348ad48fc3087483082228aa7154c38146a9945a1aa451146518ca21f84523439b86be0e6a473c88719ee07f470040df8c42037a443c1f5040a080c6824823937a1a2c35e87028e832f14606472f9a2a081471244cf899e137c2718a5e8d530dac4ab465186ca0d8c4b246139a3e3b941ef8eda801b074400644cf94aa139452844898306311a1b6c4890e810da60bf8089020d0c9e0e6897506d2260a004c00921f10c7e16890f48633237c328429f879e133a145c39f031d09b618c826c819b277401280cd023109b639788fb064e0c7a0e6c36106da0dbc4c6405b95a209b412581cd00b6208c14f828b0e3e3e040bc8b17050909b602d859f051e0734125826d042e267c51a86a905061bdc3748cd30d9e1a32260c9a918120bcc6f6426d80b6167c14781cd0496267c1368def19521ba438d888708be086c14281e3015e2e3c85884c084db267c02d81cd15a2184c13688e712522c0656f84132335239e10a8bb1171e0a02136c05b133e3e8c2cf81cd04da41b410d4613933e2b4483c805b039a092c3098a0f110e0a140578b8f17ee44344738d5095a3016c2cf828f039a092c354805b039a092c4cf8a35874619ea4cfc05b039a092c8cc839d195219ea4cdc6eb205d20d641a84209257020c8b048878b4a21e410a904b10bb2e3c14346d18da2086a411c92b0d961fa41ce892b18be3fea3fac5a520951b462dd88c28d53179c22f885d137a1b2c346467b8b3e451c8e086cb0d86248a2f0c27f0435170e4cd85130a0a267a2dfc6f70dd21a322c6c6a50d521c820a8c6a50699016e0a8805b0515097612e888689873a9433d8ef687173b1c152c3d11d510a46207882082a3016c125815119524662126ca210bfd05ce355916682a3016c0e6824b23322b44125817300d6417c125805b233247040a8882323de096c12685e70b1a090a0a8c24b00b646640e68ad1049605cc01e905f0496105c8e0805b052207340b99199007a107420f887510460a3c10e805703e2054457c807717ee0e2c0128fa701ba16fc2618635054a36b45a382f118120f44726425b8b4e2b242ff424d9abe093433d8d5084a30ff483b424d84a2093412d8d6a860f0fd47ac4291a2d20aa414888ea82e705cc5b383068b7f46e48a444778da23daa183c47700b60a2c12591c1060d11de0b9805b051608940e68bb108ed0c1e11282230b56469a150c08d12fd0a3638f8b0e837701841e54173851a016e183824b037616fc60c871b039a1b0c0b982a100b516fe0dd824b19a60a0c0dd8b5482e71c6c0dd81cd04961b3c587861302e60a12260cbf70bc1016e1d18283050a016c5bb437d803216fa16fce2b1c2a0ba46cc42a38e2e227a150c60b16ad06ee0e681bb0d861b2c12585e7060e17dc60c837d0e86006405782df04ee02a41d18703050e1bac2e181ee8377306412581cd16520c1c1d191c108be468c0d181bb06f61d0c3fa80af0982063a0ddc30705420a8c1258c1919522c0431a845f0b4e310404b83af146a06ec1928e2a946b18d40e6834f164628d428984e50a89306612583070fd12dde00681ee964722ec1548a02946b06540c888ba922f037c01249118bc61a942c745bf802216fa2a9c5530ce2163a330ca35164513a6330831b09d1243e48b890f206a24425abc2770152184c303899994ea209a47fd027069a1aa42c748f583462242473c31b064623fa3bac775093e128475747759d56128c7654487893a3712183c30704ee02a40e6824b20c2121c3ba8999050a05e47c086cb11cd1dd62d58c190ee9239e12581cd0b563d44009877517621f045c782848eeb31041be8742890f092c1839061090e3e8c8368222890f0c1c12585ab1eaa07348308bb104ee02a4620885d0da6266411181e511ce093c2618a0f174a23343ba8de1090e31fc47a867b07b2122477e48f58eea378433d8f028dd719cc337858e867f09dc05483a3047a0cfc4ee818e82a300f40a88def03461baa152c321054a23d2414c13709f90c1e1d181cd04960c1c10e83af105224a4594827d03461ee483b4829881a105c4144307843a0894035824b04ee02a44cc83a3039a2d5c36186cb0da61c0c5aa83a3165209f44478b77060e0e34520c19d14810c1e13b80a9047a0cec4ee8efb01be13341834b7784fa09dc05490cb190613c25abc24b039a0e3c1ca8b5504ee02a413e823d18f52d567d1906c95df1fd41414ae58bce163a568c6cb1bdd24a67d1891d08a62082128ce1104a2357247fc8ff05522bba47ec6d3072923d6715824d1cd5239e13b80a90746179c13f86e28de7037c21245e184962c146af82a5854a178449382a916a917862f082a916ae2b422f0c92911e90a963ab82a512860aa45bb42a58c6e1d5c57282a911f9097619f818e849f09dc05483a30d9617c42fb86250b1d087e36186cb0e05))))) (q (q (q (ReplayFast.packedGroup 6 0x471a453c9110695226e17882eb05e6375a261c4c31de9200e7ab83e884770b4411d82ce86ab200c44d890906aa229a115cc1f0c2503266f38f0b019238f46c4822b1e25307e1ed83dd1a452b661538ad8825704ac044462d9eb218241e540dd8c5a03744f3496b856225aa4bfc057183d19e676d8edf0cf23b824bac89912fe0ac44ba4b75887207b24f3c82d015a3d62018c9e7006200dc6ab49e79b3a00cc6a342ab96ea279a0d7c1af0556282a662c10d07860c1a65fc1e320cd2c368368439129519b63368fbe90a32c3442882cc997711242e14add997623e42258adc9977113422488f699730fac6f24cb5846a2dca387c70f1c790c1e012882d060d08ae2cb822a938b03948118c6d013923064eb910a916b22d44e28a0b053a2302094c12923ad275e7d189d69967426c05980b7078d32c6402902716e532be0f1865093af275c836857b22f931ce1638b069813167c50385d096eb05040a18d4696271af4362892293a3004479d49c9929227444ea8b1313911fe609f81431ba918a631487f896e71094140450d8a1a2dd24b7c2af12dd2d8e10882071a0123a647489da966f362c05d8d3292df25bc14a894e95430abc14a8aa08f1b22cc3c68774933f05947e8899e965706d40f2827f19112b3e5ab8656929741dc7b5910a86a30d444a54aa5954a2dca4ebcfa320da20148e582808de70a040c081870de518be141880505021bdc378842501a218ba40dc42505091e863d083908ebf3efc37d875e8a6731cc567853307aa0f846934533959e3bd41eb8d34852714cc840423193ae08c440d829293af206c4eb8230962b112c59b4ae18a7a4262416c0b110590b8e12c81d305c521ae43584e309aa2d8a569c00d11550b8e17191ce959f0f741e783db1a5914b62d9852c930722347fd497d9f0a1b5237ecfc10caa18ac85c4343831e0d0c37e4977827a364a3fccacf12ee144c2fe8ad28ebf041426886e716290d1e3af87f9068d18a631485110a1e17f44c1462992fa14542fe8ae0868f0d1c1a2862923212c5637786f70aa52bee22983fe95eb00d46ab42e385c64742575c6ef0dee1bec2a9485790d6215a560c5bd0b1d096612c8c091c860bec6ce4abda0723f7a557c57b0b0616140e9899a955b27244a48355139513fe35184fe8cc319845568323062e2bd2214c429165519865568aeb06362c5218ec66111f62b0418e8aae955b23ec55e831d15591986330831706462bea441c883017e030467246eb8dd6201a656c5d3171d2c7e03f8b1e84bb470c12e40a18142026c4ee4ca18cd21a424c9cf791aed0e6e45d889311820e6c4584775a3ca47cc44e44878eea36ec2438dc886d3061c1b4450d8a1a2da2327c6470c9e163a307c9930c1d327e101820d19f9013e051804e990f168c883456b830e15aa641d1bd07ed31fe83e8f188eab0cac3aa81c298af12dc62b887698f70ec41ca4c198e321b4c2b248a9a0da31ea087c10f1832016c4544c5f927e2f62623cc5f1cf530660d18c190e363e0260cd1c1034604740808f8907952c265848c1893630f2c84d90b2903f06d440f48a9936226cc15888a88aeb05e47be410f821e15d242fc5b9037515d608d8575218e3e5a2bac11b0aea217c443481f903e21ea473ced5110d1cbe3978c47041a1cba443c8e7110e33d2189c6eb062531ee89f83c5207e170418945298c1a14a2639cd3118e634ec1e88d2a98e70f7c1e98efe8a5302dc14445258a4a14a217cc2f91d35317e75e82e71c4521ee343868510f6237c41d49318a1a24c262bc61f0d7e20ea623c20319fd31062d1917a81b303641a54b09961238c41778e4685fb0bf47104c199c4a3a7417c8ec88dfb1bf4169493f8b1224fa606ced1079e3d02604c2f923b9096612c8e2e902f15ec7f247ef8f9e1fba162c81705892c9e0bf8b26826f04dc27f48ff826223fa503c57b201525ee169914312f51bf606a8a0686bb1bf41ae8d28978b0b9c74047bf8e3a1efa5dec6a111191dbe3b782b2868344c41a0827496ef169c51086bd0bfd0a2e8e6862301b2035414582ce96d71b3c5624b5f8c4619625abd14311bd2b4610782031c810b8e17182f91c312b1e325859086e717f41c8436786e60d9c56346498c9221ea539cad11c4526de46c89d3115a0a744db48d991b20a541578a7291b323e414b88d88d171c5c3454abb9dba362c09e8de89553364409e8df4954f160c2be85d493733bfc6fb84a31e49250602c90fc90471c5c411493f8afe17fa227c44f13851d163a2872c91d710c421048e9853a26e245ac8b5052e0abc47548b592820a54554444f889e0a5c15788e8889f2a9c14a893e888f22d455d88b5088e113a5aacfc7050d29563758a548ed306b43b48c30964f05dc0af45c38aae170a092c507024927e628a89f882470d6c09146b586e21ad240ac25710292076384881c8c9b0a3c32648b782f222da57bc28f15ed242e1478b268ca3067448541cd839a1942408d0df213910ae2be842a900b0a3c40242b380b60aca15bc05b056d06560ca881096a709946204a87815e2d7a0d3cbb1034d003e02d800e82130424543400d83aa00325a3c6f716d50f8e22483e284831c14120455b86b6156a33ac6751f29024e02d809296530ff40f588ce96470bdc17c8dc8847704c411d4859833a02643d1448390b236ec2418ea68107) (q (ReplayFast.packedGroup 6 0x3a4a000c00104de001c7aa8e8b1d0600d415988790b4a3d743fa82151a1e3d446db8e510026016c04980bb00561cc439b8091223a01cc7318e8d0bde217412242b39d320acc8308d0e85673d542be4001a1aa00047438e8300b60e9c51182ed175236da000c001000f443c6b7400180020acc68780bf1d263dbc74c840f0c9100061598d0f1ede3a64741820f0566343c7b78e991d0e3a0c0008007042639441d385b30ec60ada003c2b31f32343a000c2b31a1e3dbc74c824b1d0e001c00080910e6a1db415d8fb30c933a2c2b4c3d51d290aee74182131ca20aec15bc2651cc50ace132802904963a1c73180bb223a1cd43b682b31d163ecc0f98e83074e0aec15b8e51042a3a6430885688567092c73180290176447439a876d1d0e3a0c1ec8e99041a0e9c15d82b31ca209dc10a89d12039160620b8e928afb0f647454569881e3a4a262c4c51a8234bc1ea8d3c898b13141eb83d91e49131678283e11e010aa6154837106d6272a154c94906ca2532121c5530b7905a6832865702d218844d4408d806641045bb4053811a0ebc8cc808d034a0ebc0cf85a70b3e164402985ab0afe104c2fb8569072a07343738c75229a090a046c19f00a6105c2d585a70b3e16042bf857d0af610ec20984530bee1004389821d00ae0aa404681f1016e3e8c4d8821d03aa07443898057098a041463544c5807e020c47a408d8afe167c2d385ab0b520aa438985811c26023401f81a315f243545fe81d3067a174c5c4408d8b22131402d88d71646025c26786492066294404642a98552384c8cc42a98b220e540e68c75011a090e61a88fa833f0394087408d91f60d3c1c990110a1a067c0468097114a0aa44d3408d811a24ec4a190c1126902360c8808d14b6297c81a8a64833f35e46ca82f31ab504ae4b9867f0cfa3932029c5ab0b3e1c4c20980530fd200740298581033a01ac0349057082e05940b087930bee04445b78a13071d014e2c0857d075e105c20984011666014c0cf82430f262dbc095419f8b0201643b7887280a72ccc2c089ad10e6067c1ce876f0032014c02b887d0e86053414486e9200d1e4e439806920711dbe08886508e270894087464982ce1dbc04b44499cfa434c8534221a09a08842d085cd103d03a60ea81d10366192204bc961012e2574074895f10aa0ebc4ad416b842e31b204bc895012e1c4c4ad409782d6025c8ae895e812f112404b47138562258204bc4e5012d18660d28b4c81d3155c38984df012f25845498b6701d2258c44a8199233a1f943c489650c3225644ab8beb12b625543c9809692ab255444a461992ca03a44b18895033213a44ab40e999522254158895a818f186406380e88e2711244af470d8e1a1c4c6da470d94061c345024c1984d2117a536c717109617c45364bc9805e25e40ae4bbd9d5225e47124bb99e9a3aac760847f1d8911d62cf8c9481af11d47ed80d7023121ae0348fb490af21ac42b4b7780663cf25b1c58f177a32da174c2e9223d2d5e00a801b00d92aa61e0890c92fb1c6429a85f712f91dbe3b78d4915511dbe6e88d81027e3b8a3b1cbc904f21dbc3b1444988922582592c6cb0d86327a57ecc8b148528de1ac8363146d2a965528b24948f291c1ca46c7a01a20ec3438b568907120c3634ab18b222b5432c46bf90761afc43b45bd8b7a0f2a368c6d10449229e0d9806300490c9e01088a684b3094c155825912ad07360e683268d530c5c1918afc8aab15545584327864e1aa2419cbb91065286e37786e516ed211629e88449377367c107820705bd19c656691290ce23efa4c6cb63131922c64f189bb053a22c22b0c7090ac1235660c811f18f5098e049826323310d9e50d88d4864f0d9c1934c9f8be2154a5cbc09323320e8c3814a1b80b6286c5304ac194422b0218cc5a70631130626082f305ba074c70c4af199921baa568cc9f15e129ce5688a7295a7081c766498d931a34fa488c6c50d7a17cc2d3899b0dd6188c56941df868a077c5cb46ad92221ab259bc7df05f223ea060c0c1166d32866508d2099930c2c4cd4ca18176360a041c083216103260648eda98d310243c7490d88e6243239fccc90e7d0bee85a82fa96ab0a3c5aa48ff804623fa631c09b20292cce1bd904e96531c746504ae5896e4722215c28f0855271e0da8ae48f9710ec3e544c9836e1322185c1b7061526ae0228b32934b16844e349a1965244fa47ac39d11e9143628689a5135614144d04c3585f62a3e32a8f3286d30da41894a1da00a2a3c1d548d780b6287446b829d14c52dc657581430282350a57bc28715de06047ec407180e230d47e2822e837b00cc0de40f9a38224fc57b40f181f203c4012450d8a1a144c2838b7098ab179441b40d985a203641674a51a37e29424aac05b12aa0a744b04abb8b5631a2155c2ab15752c8e02d915114512bae6dc8e9f027e35c2060c0c1017e339a549c95b12c2215615888948ef7024c62a425790aa2342129c25704a61dea482c1e1227d094e12f82531acd095e6ab8e0f04ae38ba44dc4251f8e0a1217ec29d12090bee17d889b05fa318c6cd42fd85de0bb46d042fb85fa2c8c71582fb1b3111ce3738aea85f30be423982ef05e638ba1a9ce3f1e32362c1a98f0c8fbf1f7c6648a9299973e5c7f7888685f311cc17c8e22999319f433f8f1a983f08cc1a349098332) (ReplayFast.packedGroup 6 0x26aa162c02105890d0e37a83428017002c3b74135826a28d2053c045014e054c0ae87ae8337066c4844823815a46f240fc1f319951fde1d18b2a8daf06d436b462b851e226a0dbc1f312dd03760db80dc868718ac1a145878b0e2aba3d1c5b919051e4e2d0881e8edf315c57243ad8a260eb23b6c1a521091d1e2d18a3e8e6f03d43d147318bee248c4468a6c8e2317a411146a784ca4182154c2a913de27541b18952862717ec18945c1a3da0892268cf390b1e07a4168413d96e22bac6bc813d1b8909762f382690d4e09721e4c4d10b820f2237ecdcb07a2375232bc6571c82165471b46578b2e167477a464992423fda1c5c5b90b8a10e41c589ad043a15ec075822313590e2e3048f59030e05e421c838b0c9215ec2c185870b8a16e40728cef062606842018f81075646b438f8379116a113c45888c7136d0e2e21c86091eb217142dc85c1078202c437e818702f2161c2c285830af6087418981c721260efc32b838b023e1c421c5cc4907151c460bc843910ae0e2c13783aa87173cac133838b0fbd1bf60bc85870b0a087456a859121262a52363c26f21a919263048f5902f2192413786bf87560682324c5c518d908262d282088b871b1c6f185c30dfa37fa2e1c6c71bc61afc3248cf30b8637e2363c40f0d8e19246798ded07ba37e2363c7110e6233cc2078ded080e37946ff86c71b42165c614873119e61b1c6d08dff03e607e44bf8da68e6337fc20783df1bd91c4620e8d4c8d8f41843248dff1b9209bc1388dd721aa35341d386c71bda103c6f186fd87aa37e2363c611017e244a352c323145119263528de30c921afe6f683cf1bf11a963248ded229616d421181f30432368420e840719723532324c649081e378a324c0e500b608646d0821703e601a46fc914b0bae10bc59f8105169631ac58e84df12f117be16c80008b87103c1eb8de28afb087400691ee8ad306040bc816086170ff4185913e891308c411988b2882b170c388440b8a2624c203ec10509a20f2437b807c880723a4457428986960a2435286548587262c4b5889c82d348440b4415d82ba1bb40bd8fdc831b2c7459084db1e55057620f82c3031a057466a840b0116107402d8403005e2f2424b81a882bb0e741d1841d005e100c045840b02ba1bb40c686f50daa016c58e81290a1e25e2205c3a3073a09c48cc440383e60e8c1ce81a0831b0634138904c85970e7c1d1839d150a3cd4540418d87460e740c681a085171bd437686fb073a2e5a0c6c1d103aa087489e8069051e1bfc37d818d0596452c03e896705150b2e20186fb091220f4145cfbf0bad063689e840b082a1bfc0c68f5922950a261a29071058e163c122c1e90dd5088601a87468173169c589407b833a01ec08c807b023602e403d8221030e0a2c0ce9069100216fc165837b048a0a248cc433f80d61752122c07b051616fc0ce9069017220041108187067e004c0358aa7050e091219fc07b059608841bd8187033a0cfc8cc42cb851e02845f0428b817201ec0ce8119044241a40c385a1073e0a3c145877905962464049887a859701ec0ce8119051e2b9a05cc19d00f6046405c8221833a0a3c1bf89d90132027c4ee40b9833a01ec83485911f8604640c382210236015453b812d073e0a3c05c8be1070605f457381c512320b2c19f91ef11410b2e009806b17d20912110c12d0ad102e614780a080f703d407980ed025a0e7c0ce828f0b0200642be876f00f608a47ff866b058e21bc55885a70b2101ee1cf812d0afa223c05c819d01da03cc2c080771e860dfc599828f105a00643b7807b120603d411082cb0f92163436342cb873e0a3c16590f50b0a16242bf86230b7e1b8a2bec07b120606741cf812d01da03cc2c0828f1e8e15f41bf810f0442163449f82ca844316447e18fbd059501ee0ce839f025a03b40798581017203d403d807f047a08fc11c90bd1712290408783830bde29dc2c882211232230a2c0c28f110225c205cc0f501da04b41cf819d02b602e42c083491cfa3d2c168866d10be16422f7d05d0da2043a2c0c39f0de23f0c3e486a50d7d15f609686fd068902e607980ed025a0e7c0ce828f04523d1c5c4805f084a20b405c886f1f8642e22b4c28b069913be53b8822858b2e747e942bfa0b21fda15bd1290a650ace0bc81870231099e7958ab71165082610a88608387166c01682f30412070a003c6cf04b500061338e9305663a6400083df1a1d0006000800705663a641338e9307a23a2c10e84ee85673a541338e9305660f7468742b3856e0acc74542b784ce3a4c1e78e948567001c72880011c3e07d41338e932296107420384231ade0fac7464267800e39440008e1f03ea016c2078e8b12f2104c74b84911d29081e13589d6800f000470f80071d32081c2cb82671d16103c20e8e931ade101c6148e8c84cf001c2b48e98800f099c6b782b3000e343a159c5bb042e0acc7fd4267857e018c2dd83cb056e0ff4460807b04ce0b145fb8db6858b019415dc0e102350ade2dd805b0002387c74382b71b6e0b1415d8d0f040a435c3ac877f1d060e9c1958677228d0afe68782bb842e015c15f42b7808a0adc687821700ae01b215bc41d1d160f4c2c042b39ffe2002015c66b0d11001e0008e1f00b6081405d80071d16204c1e9875b1d261cec20081f71d19001e74a840f07ba))) (q (q (ReplayFast.packedGroup 6 0xb94000430585ce0c12398c09703260644464400980121cc22c0c0090b0113be00484ee8173002405c408180120202381c009163d090e00482428dff00245924475801211d237ec00916c516f600485bc8df7002456746d180121b4237ac00915810c6600483188107002404146ed8012260a371c00910a119ee004885e8c4b00243c9424d801209322f6c0091435087e004821e8aa700242a940cd801203320ddc009037517ae004867a8abf002441c44f5801213d22a7c009191114fe00486e280bf002402f406180120182296c0091499147e0048a2089fb00244f84483801217aa1eec009124501e600480788747002431243a18012237a1cfc00911850e7600488a0871f0024448438d80121ee21b7c009111d0d0e004888c8593002444042c7801221f2151c00910ed0a360048702831f00240c74249801209fc2f6418580122c7c1244131962a22ec2268a02805700ac0ee836e821700fc5fe402b99520e740048ca9030a040c1148fff0cd60a3c38b86cf043e00ac0988b1705920b1c29c810b042e0e344bd8c631579061608182291ffe0cec7a7907f030a26441c7819d06860a8a0c2cfff0e3e068c0c28b88805700ac146839d872a01ec1c7436f8fd214e48cc43579ffe19ac38e8adf0a9e0694834868d0f7e0b1c25b883a841b08340fd8ce88607004c18143558b2e14b21a2c48317790cbe004819d15d90c0e00f8cb485af002408d806b01990b2e0d29092857f32fc408428b801222340068222825708c409581cc85130a3c42c425d892e12642e141ff83fe07cc7cc825d041e346212ec25d1a1207ec68c425d841a34620fac0090b3e1a1c34285cd144229d412641e7a39a20ca0e8c18b009207448848ece83a339d4752904d069e0e9c00c8e89065e0b5c0e88a1d02562ad20e8c1d121aa2ad20e8c55f11650066807904d009216bc0d886231e96074400c810b03ce295433585f31f61074631181d3201e413402485af03622e7414441ada1aa2b0a0c4c86d16aa0682048c0910312104c6e7418983121064048c09103a2024420e8d4503ea37541458ced017606b402d843b123a108c2038dcd071601cc5c887331eae34e46d581a9151a09940f9825c851710746a2840f080e16d48a587af1b9e37340f9842304bb0fac6cd41f58122103c6e783db1ba107462078dce835b024420785a9035a192467641ad8122103c6e783dd1ba1060e21183ea812302446e581891b9e11440c18ced16962b320c4cdcb079e3742048cdd300b602446e7891d031210341f88d4502ce02fc0d485fd1976147c205893c8353463446941898122373c48e84231b96016c6e68421087221d46d58d390f561dac3ae81ad04f236945ba81f31026366c10a86fc8123372c6e9805b082e10042298d4502ce373421180730122025c0c483e90a0e142c4688a5d017633b4157805b12f241846cd41899b9a01cc02d87ab1eae1cf43ae87971722122c67685c301ca169c0f9881301d6366a048cdcd00e6372c01a84231ba6016c2fe8db90352366c5a98dab031234e480283ab0f561b940ba876b0e7a13f40d68091053a10520d4c07300b6167410181a7811a204c4bc87530a16200a0c4c0730846016c6d58fa31a722c7409487ab0a261cf4824418387ae37420bdcaa90c59057e17582d705da365a0aec233196104c680c8826825708cc1a28181057d030e0958a451c4900be0108233150e0d2c13a8131038e0094005c1e316e5002600481890dda05ec37d80c3005e43bc005402f805e07440ea83a3073a08740d040c387460e740d0802f00121bd437683a1074643b42be402f80122e941d1839d00120624376817b0df6047484187af0d222c7479584e50351002e3a38009801200bc1ea81a880130024061828b02ba22940af8183228a002a0c1c15f00b600bc0e88bdd225e300c0fa885712f1057e0af85fd06dd057e017839f07460e7489785fd025206a41e7815f130e0d5414e896b06be0b2a0afc39f02f6060c1d083a3073a05942098fc1184d05761458c3f034e09d40ae914502bd069e045853f02b9057e1cf817b03060e74138815f0bfa08c2061d0f900124514061800b989a002c63040c38516074413c839f07460e7416585fd02520d5c0614009801243e20aecc3b001630f2007c06900d60092005c8e903a100260d38bb107420e741d188ed0012278402d9145005e002c41f8978801707445ff830118010026004815d228a0e8c1ce88b300162eb45d082e717a1002e00489e1228a00bc0c4817b07460e7412e800b1826335462d8c4b0b3a0b9c88986b680170e7c1ce8a108013016c8a2802f03a21bfc0058009115e304c007875b0e7606241cf817b07460e7412e86cf18960e4409d8302915f00bc4f0805b115e25e45ff81d1180223a618083a107460e7447648af805e20fe24881a8834f07440ea83a3073a069c8a28c5d1762305c4f0821d18de0b6441f41a783a2069c60b81f517e207541d1839d115e33647d68c5d05ca087441f48af805e069c60b8bf100b62512004c009114b057487c436f873e05ec0c1839d02be08c2001c36f06e2000a44ec4731351226e2ee822e912b136c88b487b884641b242ec85d028204fc6c2485d92ee3ba242bc02f093206a23fccd4b1bf6016c3fc809690ab10ec47d919b15b91ebe10c85b4826f1b9409b476f82ba) (ReplayFast.packedGroup 6 0xcb40134095a0320a8a013c1db0676009c64b80950fa201bc2d08c930f2a32140ec8b8b06320a3c2dc8941228e0a8c30f85e30d461ab2196c4010f29009e19d81db004e0cb404ac7a701290cb63e88c8f07c22e2c23d8c930f2a01bc2a4854b0a8e01642008c851736070428c87ab17c6050c3ae84b1007e31dc646806d221215cc0f98c37180d0c6603785490a8e1abc367851b028631da0ecc05b0771009e0ed80270f9a3d5c04ac0950f29009e3ca8c8f07c22e2c4a080590b8e0cec0ed806f0b4e100414783770632009c2348cc11842185419640278dca01bc02c87951282100414783770b4e1c7438f80272382117c894842f0609009e6428b9b0f560a3c3ae8c8f19261e542a485470496076463b81430a3211f46468453116e009a0ecc26f2455009e6428b9b0f561cf41478073192615242a3814303b208b45f18027100620a44ce43198632261434843778b4e1b142f886bd04850cee2098794865b0fe462942e980b6210a123d10500dd076e0378247173e076c8828bba83b720fc5e58bc709220f541eb8bcd03b62dfa12ac61b01961182123cbc7048e2eec12a83d5179909565e38247177620fc5e5849503b62f1c1238bbb07ae2dfa0edc06f0b4215b40ed8f6f177e2e8c53d879f0c3a1d7441d81f30496204a123c40f0ad907ee1eb8f6f0f050706039854d0a92483c0a0409588022e6c642406f838201bc39581fb08860254123805305d209542cc832d07f62f1c5e583d5179a20ec1eb8a7b16fe21e45d1432d892e48a212ac24700a615242a38bbb17c6323c649849317361eac3d3875d0fa2146428b81430d5e31dc5d88c070b3609543938c9684ab117c2ff8c43154e09540f98b7685d30254221872b0382104c123c56d0f2a10dc2cc849707f50706037872b0e0207ec2218095177e14dc6428be50382104c65241c186ee1ac463c8bb11816122c3cf875d0d5e14dc0298ca307aa329c2dc85d508be07cc0e08c4480df1cac38081fb088602542a48547107201bc1238c8509462142123c095088607ec380872b00de21642c988390f32217c42c859300de1e6442b8838828315242a3921880df20e42a685490a8e2eec5df84a308263dc45e587970f361dc47ab87d107660fa41f38519175601bc2ee8141048e2edc196833b05d22eba42cc83910ee21645dd8bbf179a167c43e47c78f8e139a43ec4131ee22f2c41dc7970f363d5c3e883b310762eac357845e90b321dc2a4854710b23214428c4131ee23294428879a90ef128c42fc4a10826324a42cc8570b320fea42bc5490a8e104c5cd92231925214609f9220907315b429b87950b321e6625183fa8e571c042218095081e1caa3c3c5490a8e2e349128b948e5716a42b685370e5610643a6472b8a92151c5cd87a70e561f443c380db094248623c3d107095e11ec90684448e0307ec2218095080215b438084070f291c063c387510e0215242a3848b093a0ddc3cf879b0d621d743e883150a3204fc06d8bb10e4e162a3c3c5e5106e1abc1bb870188121d321bbc5490a8e122c24e879883f7110c04a81fb081e092c2b684070a6e0ddc359c783077301cc5cd8f6517210dde2d485490a8e3fdc20c847b17361d343d3872b0fa2483428c8445027e12bc06d41fb888602543c383770ada1e543598599006a0fec29b88390ea2167c1dc81f303f62184380483986ee1e1c221856d0f2a02542cc83fb0a6e00d4359820f0773166412585490a8e0ee44bc84090f36162c3a687d104de145c358831487f72e6c7bf8fc886ef20e404a885718ca092c2098401192632145cd87ab0eba0ddc42883fb18ed215e41c8787049602542a4854710ad0dde358814306ed215e2cc8035082610041dc87970f363d5c3e88b9b18ce329442b851904de050c63c4857806a166420083b90f2e1e7c7ab875d1736214460548398496110c5dd8857107217942f38aa7177e2eac0f98bc707661eac3ae881307ae2e8c10c8b7e9073110c3c388570b3e20e45dd824b012a151c30e85b903e6163c8a3866521a216fc34684750e3e104c5e589791746099413789d7176e1ac45524857812a110c125878717762ecc5e6820f12f22e8c132826f17562edc209840117962efc35883b319b620ea41cc1b5036602a45d58279174d1e1e04a88390f2a104c04a88391926124c647437784961d743c38851180e09bc63b83a705de0dda428c59b1087080c5bb4839892e127441c8cc6907f104c2b64839892e104c21b4443812a110c41c483b8a92151c28b48398a92151c20b840d083e107430085370f2a1d341d9849d0f4e3d5c3e887970a2e3dc453d86b101b6162c5d883148887016c20b887504d615342a4840d08722924278841f20210256221840f193a025460e88391956104c20b8cd717a62e6c7ab8797132a124466748398802110a04ac443081e327402d84430826105c2008cd717a632ac039803517361eac39e8095045a04fc6408bb10b85209e02d8b7c89eb3efc0d2871d15be13d48cd4099833a0a3c04c88428f730a3c21282350f71200e14780f302220cba3dfc28f00d601a419747b993ba063a3c9c7930c062a64470844b0346435402d8a1513460de45388a6f153a2a0c3a4896c8f272a6c3c983af15111e4e15888e08ed726642a7430581260a148cc42e5881e433a063c59b018d0b7e16f83050b86)) (q (ReplayFast.packedGroup 6 0x281c7f281ff03ce0b4e4d683790629079e636844716ae114c0f342bb85ce068c7c086e721aa26b41bc82bb100e40bc810858516ae0b4a15dd0d5135a0de40d18f810e3632a437182bb062b100c22788b5118e22c2173c1a3168232ca15ec1a320d10aee15e8ca905750af67b78fe1102e07fa15dc5d913750a2e14781051f0e3efc08c80590d06259a12ac60d13ae408c3884251832e1c92127c6ef0cd216f20f7c24f0f2607bc27288531621093e27184df1545091e01f889d00b2259a0f7c337124d07660ec885a83b70d3c1e6877483b3102c49b8507127907062ed844b063906a60d28b8882d316842dc91290bae0a3c25b803f022605a40588482831725ac4054163916608cc8ec40cb955a032c4a6835913bd032e1b18350815309dc0548fc680f301e4065407f8d7a1b1437640798bfa01fc36686cf00f24134887816680f301e403f86cd0d9e3d247a180a7833a1efc08e407982c601fc2d386cf0d7a1b1436685fd051e01e4321802b03ea07642be80ed01e618aa03cc07f0d9e1b340ce81630b4e1b142fe828f0316040c83c81d900f203d407680f3014e20b437d418b80fe1b3c3668163120617f414781a90316078c0e081d99fd63fa45e087be8383028432841a980fe169c35e86c507ba15f20c5d1bb206e061c3288bc082c701fc2d386c50bfa0a3c43a84f10bce1de431189c70dfa079410e4027804e0e6203fc5fd00fd041e3fd810680ff01fc1c4919882c3007448e407f8bfa01fc0ce8541051e04b44818383047a062c0b18e73207101fe065807f01262bbc0f281a9033a1504065828f15de0a140f18181030e02bc3288abd02c601ac365881b0a5a093c627407f833a1504065828f0bce13c403f90bd125605841b786c30d962ea4112828b0bc211d20d4c19d0a82032c147810320f24534843866f0ce61c0c0c588ab0e85062e3508c0e82a706a4225844d14b905065a1819d022e05840c087be821b03cc19740db8be216e423a40cb871217f43f4407f80fe1d0a02fc05f03dd02567658e2705ce39fa03ec05b012d01de1e483c680df016c5c8403d8b420e842c740398b7204341fb4027807200f4013405d84a2230201ec417086d00e601c82bb00b900e601e80390ea20f54037403d804e00f402e80e1236e175c0828c6b1696085c8a58c6d0a8e2c72037c0cb02810176013805d012a0174123814080bb01f406d802700de12c4069805d0316054c794405d804e0a3c069804500ee0174012418b804e01bc258818b02fe1dba0c5c06f096218841c68fda81b700e406d407d80fa062c0e083d517e507062dc85d72422451a0c5c07d07ae2e020b8c5a1147d01f61ea8027008a01bc1eb80390ea21e0c2dc80590bae01f414785a1185e42c40b4416d81721af4151414180721e52065c41d004d02565f1841101b500e620b80278316032c013809502e200e424c849117dd00e60ed809500722e6c7ab87970f4e1f440b880cb004e050453d83d702da2f5c7b78b8082db07640e0403982e20254065802703b615242a38ca517ca05b409f85190fa21e6c01c8a7b07ae329c60581d99ede1e1a0b8cca3012a076c5cd87a70fa205c20a0c02703b60fec2ca80cb19a205045f941718196009c0ed8cc717da127c0a0416d8196009c5f284991945032e065806f15b605c2065c06f02e218840658fdb02da1a7c2d3833b0d8a17c401084730de905c60c5816d019601bc04a82bd09ee187c5ec409588260252065c16d0196062c037854b0a8e12dc25884f709f21bbc372817502fe42b44968b610562330a0b6c0cb00de15342a4854b0a8e222c41e8b59167a05b42d392111f7e450432986f707860dda0b6c0cb0a92151c5a780cb0a8e15242a58b5900de20f49088b690316076c7b58f4b09c6328c65e8c5917361ea412a40cb80de15342a4854b034a05c4065883d166a48447df86e7169a420c19040cb80de062c0ec81a5019618847ed816d0a460c82065c06f031607640b880e10a4240b400e82bd09ee032c3778fbe83b312dc2588b790ed905c6228809482db19a427a40cb80de18c4370854d02e205b436d854b165a263c59d80cb1605062e200809481970d7c7bb409580de076406d818b096e43ec2a58095088a1524196806f03b2036c0c587390d76032c22d87b50f8a151c33b84e7086d02560ec818b062a008403786cd0b4e036c25b8621107a0c6461084f3012a1d42196c02708fe10da18ac06f0d9a036c25b86310dc205c40b686db0a96151c1a7833b15ca056c908919b16ca265c7bb8b488317076406d802700de15242a58547065a062c18a8bb10676162c2228a7b0f2e1ecc22c845b1836185406286bb1f4e3d2c648921f1ed6434c5ac418b865a1d3401381d901b6076c01a806f0a92151c0a185190faa1f4439e879b173229ec300818b0b150cee258862110810cb63a68027092210da0fdc5fd2099076603781d9088a188401381db0a96151c0fd84a9081244ac29b8677173610dc3d384990f8d07ee18c875103b6009c2a485470e9a127c09f85190fa21e6c53d858b03f610da18cc02707aa10da0ecc1db004e123490b87b70f4a1f3c2a48547173614dc20492190e99070660a81c11815009e0138407004e076c0ec840f0a6d0766037910503b2103c06d41d9881e01bc02d81d922021aca0ecc06f08f612cc0e0874c804f) (ReplayFast.packedGroup 6 0x39bc1328e2f161e165c019808d03ee0aac2bc91050cf23b8417c8772840310742078d7f080e3b5c03984191dba452c76f81db0bea092c2d480430042089c2ef827518663a6c72d836904f208bc3b4876709d61d8476c8e7d179e3a120fbcd7f1dba2ddc046875305563d5c25791391db1076e01091db03b6101c20785a9008616d48a5808f0e8e07d45a341db8832103c8398419083a103c0ed910518ea164486a8a0e83b703ac03ec167055601f2055c09101560bc416d8e16839f0104024811a8373174c15941ab8b222c2a0d3c59b05e619f431f81c282db168c02590f7229606e41478b47011d055606986210579043e7ac856b104502fe081913a80131b4c56284130a6a17dc2f885fd010a008436486c10d9a002443880bf01d7016c0a940bf8e7e283a042c6c90d82021405f859f07b902fe20984190006080414f83db1d5902160428413017e17f404940bf8d921b041a1859f0da6008427e854f0cd217943d140858da60084366884b0d1101c61068b6c806b0bbc17685c2800702142078035033e000c68a807100b607cc0aa80851d5200d405f8e25082e35dc20084131d66069c76240bf8082073a038c035033e0a3c04284131d8a07cc042840f1d5201c401a821d00b6024c5de847b093a3b240fa816d134901c60018d15006a05540754035806a38941258155010a103c20b80710802104c7548bbd1aee3acc7628bb90b3a023424f81da810b02fc754841d010901c60f9874510c21d0201ac03504e2043c7638eb7010a0a9201ac0031a2a3dbc125840f0bfa105c20984011d5235dc7628eb3006a06ac0fb838916a639a439485df00e107de7638ea90b2a3b147128819177a023424f8bb903b712740a180671d920cec74e41ab9d52092c0018d151866389439681a790f6069a05fceb7021e0a7a042cd77000634540878ec71d6e055430880bf010a22f47f08744810b043c2bb8eb7000634540218155035602141df41ab9d6e043c76386111aee02fc02d88d3000634540218155077e192449c81ab071630e42fa8aa88357000c68a804307ea0fc4202873712662ed4762410f80063454147810f1d5243dc8a58043080e060e047838b0e8e181421a85be82d300fc07d410f8006345475b805b1516043c0b49199075e054a0b4c0031a2a03940f982191c4a016c1db828f0b72175c8a58059228e2c1c5de81691d9216fc307894508de019c01f830682d32ef40018d150c422ee40b48344821f000c5ad8d1481b7466c48e40038006036c20b8eb681b70d7c20e8002811f08143a34003811e38946bb806513261cbc0018e6901b63adc20787eb1d51036e047806507323b1c06d8a8d04361cbc7128d7707a63aa4203906d03063aca06dc3990b723b1a001c3991d8e023c0328003017b08848a3400387323b1c03280030b9a0e0a001c0bd04d2077474e85e7036a01944c9808f1c4a000c2ce859b1d523b24882841914ea076a001c08f00ca0e6476380bd151a086c13481dd1d3a06d44c9805b1c4a35dc01488270eb61d6439d87e701b609fc2f485bf23c204a400188b281b705544e386150cee3a7471286251d922c2431e86b103ee3b142048eb2817b01944c9810f03e6016c0478e251aee02f420784071d6e3acc469843f07d502f61cc8ec700ca043c04981ab132607cc0478e251aee0554754859d0d6e036c22f8e68811f016c0478eb7017a0d7e1e98ea8817b35dc0478eb7017a0e64763802900ca0e0c10a8e571eaa35dc13782651d3a39a4203835f2239023e1cc8ec71aee00a4032808f04de09944c98e9d1cd2082472b911d08020d7e3998bdb1d65023e1cc8ec71aee00a4032899306be055420984011d8a3acc1c48073012e023c03c873308be20dc3b28e690e52226a1ccc3990b8e01946ef4399881e1a3a1c4c13f0286019c5d88e9c87070e0c6208383081e377a1c1cd151d5205541ec917b1d8d0dde7c191d886bf08547ae434781520a12185c105208d091e4008574848b2d0c7ef42219e46176203bc42f00ed083617985ee840b3d643d18109105907f683b821a83730a3c2d1914b01020fcc12385d6827b1c0c40d406780ce36fc207813d041a33aa033c35f1b7630b4110835f1b76101c6de805b00e62e4439a8693037236641ef8dc7017a00a403282091b4607f403341b987be371c032835f1b7606e410284071b7a0fac211906d04363102110cceb027b088412280e503e60ddc09e4245861607cc2da422181ca07cc1858dbb1b8e0f4409ec13d1b7d072e147857b0b06091209ec413082e10046de813d1b32016c1c1413d9b7616ac0208347027a371c10c820910da072c4028bf8827b016c02085ab082e350c2008dbd00e6104c2ca822121d604f21a3c05b0b56104c6e284171b7611ec24284871b8244246dc8167027a025c2fe826518420d1c0ee82308707350c6e28dbb0b3a204c4bc808d0ea6121c09e850b1eae169c3678c31183236a21bbcdbb06bf0f3c6e1430b881e10742038dbf1a8636f418587af2296060c6cc430b9b8e36fc1ed8dc2841b36ec1eb8dc283fb083467581fd1b4507a689f81e906150d4682a801303950cde882868c865f05d45ef432d851e16e448643198bee17c43b542e78e323e7a0d3c59d00e6069a15ec049152a01e407d42bb8b5248b20f3c1a31f021c6c65490d5075e0af415d90e5201a)))) (q (q (q (ReplayFast.packedGroup 6 0x26f4348409b805e20c204ccfb50aea06a204ac4db217e3fcc44a4081825e0c2a030c02f033a045c04c809f164d00be0408a71019600bc079806101da2dcc0d0406180c2020407680f501e600740ce80950f7208d40a5812f18da129c57d4095812a09a40404095833a0204030826b0bce267a030c09500c2020401780ed01e606740a7839d0136179c3dc81850202040c0b9409b810203d40ad80ed02b209d404ac02f178501860968081005e06741478bc3012a08e40309038812b02041bf829a8103067c017c02f0102055c86a4081805e435407680f3033a05342c0815b01ea0074053836f01022dbc8b5402f805e026c04a859101e603b453b82bf209a08741128111014102560ce809b005e03d404a807b0b220b047ff816500f2071400e828f044601a40889101207204340c28c6316de0ada0b2c39f10d607c2065d077020a032a017c02f014f026c0ce80a70445032e07680f3051e018c836882d0219029e7c39076805f03d403c80ed01e6007414780690222200c328882d115204440708acd0792115401781ef000500be2ed8661063a00bc26f82a5053243143ee87bd08521d5c28784a481430a3c657409b8136029405380f301da06742c080a1019606740c3809b0e0615d410c82748143029c0ce80a08197026c03c80a701ea03cc076801d033a0d3c1c280a1051e1094416891d116604a43018b1d0c721c2428784df1b1902861c6867a813703d403c809b02b61fd441b893f18be15bc0ee80ca81371fd403c80a701e603b40ce828f02ca028404d818f059210940bf856f106d05fe01586d082cb01e405380ed033a05942cf893f236a17ac22f802b19520c7a053c18102fe029a152c715062105de1b18361012d00462bf81768017004400542a3805a209a0aac4b102a90a7e2c88b36851b17dc37f41f983f20d52115c0e50a65077e01081de836b10ec1154083836a020a131c2dd05ea365a000c5c300020b6c16f42598bfa067a129c1d9089a10520eac93f238223aa0bbc5890c46266a099c28f087624741f880a30af60eec21085fb02661bc43eb84f7185641d2099c3f1110a46f40c0846281470fc409987b1015a279c29283bd0d46108405191c082df05bc50283af23f505be0ea816f02ee28344a8825313ca282445f8a3911f5094e4e1898123f505de0bb81d5a2e226d20bbd1f9235a27b20b7c19f122a113c47d8385141201e4506898113ca1a5c1ad88bf15c228344fb88cb1f39058e3348526827331fc75c410f815a0e2c08740f78556059c1298096819f059c12c404586f2435201fc03f127e2ea40228c5f019747648cc819f002a3ccc61a80d1084a098a022c0ef23b200fc5d491c1127e46640cf8015084a098c4858a8e807f067c8cc804503c200fa022c093002a20440688af6807f17c48ec8ba9233200fc0cf8093002a0084077881103ca078c32790b1150e0bea01fc5f10bee476402d80790e62025c8cc819f01260054070802101f62ff446680cf15ee3f640ea81e5146e14fc2c78a1f141e157c0b7897d03b500be0178a6714fe23ea017ca7914d60c6c54840178d52155200ac02f007e032c187913f00920a3400a8045002e004c07b898106f20d0435f907102ee0c4a07bc01103a616141e540cb807e0a3400a81ed13ae09a486a403f805e00fc1fe90771fe900fe06580f7002a0a3401f804b0bb20ab40d087c3122a18dc09c82c1098904e611989d6819700bc1148fff002a0a3400b81a103d631cc5a28cb2802b0a342fa828d008a01240088013002a005c017803f043608948cf85bb228e04e413a80f30e42032c65483728197078400b80150022134406581508273078413485e7226216342688349019705fc16a402f805e2c04065402f805e032e065803f0092460a017c0cb007e01241128011043616ec0f8828d008a005c0b1858d130200bc07b813882c700fc02480cb044a004410d85bb03e2275c065803f00920894008821b0b7607c4124829f03ba058a14fc03f009208942e7828d04360a7c0798b928197004401f828d019601241518ca9235a43541bc826913ae0c544db42a391ce3e5a065c65b0342275c0d08049007e012c146888701e608cc13480cb0c3a35ca09cc28d009200fc134919f044a04e48fe41738342089410d85bb03e1058e1468049007e0114008827502e6058c1198c351e66068479c821a82e70a34022804904ea089c07b80f3007e0bec56e86290546122455f817311ee23bc340889882e7220c2098ca082732c04008803f0092089410d85bb03e23e8c146804504ea173c1518453027215d41424139815205cc0ad8543072204e47de85be82e7012c022801307fe11240b980f307210a8e2fe828c853f08dc3fb428d833e00fc0248225051a086c8cc86d713ad0a360cf8049007e32a48c1427f80b60d9a12bc71d0b9e0a8c438403b841a311a019c257007600cc6c3425795ea38da127c71710960a3204ac57b0b0a199c558407180e20252117c645015a0a8a0edc05b04ad05be28884e1222e3fc47bd87dd02de28bc3bb8308827b0a3c07b90b101de04f2074c71720ee093c0748d6c811b02340ed8407081e476c010822187162c1c8a08c38840301640fbc1b90f1e3d6431684650159023620c840f011a41cc48e408da296076c1258419080e107420791db08f63b7c6bf8ed70402) (ReplayFast.packedGroup 6 0x147c12684c9015e0a3c390861f0242038a091c02f028104860908def051e30642e68391026a23fc0074121851e09cc60c85cd005e067419f887318d20462071c0a518121a1c342851f051e1c8430f85a1015e13240718c19024237bc1c841219f6a0d32071c02f023502be0528c090d0e1734342851f00421c8431085a11822093431880af1ede09947dc806104ca08547b781dd046248442ba82811602038a057c0a518121a1c342851f015e032a071cb21022e04a458e860309aa249428a85448197175c0fe40af80421c843109210814b02e42fe86cf004207d204dc5af16bd01ee057894f025a032c1a7809b140202bc4a7801d140602944fa88bd0d2a20ac03d816e819702944fa80af129e0074501809b140222f406589eb01c6282c34a812102de20ac1b289d28243038c505807b815e253c03d89e3003a280c05289f50262137c2ad89d281c702bc0a240cb81962b1450540cb814a27d4057894f003a280c04d8a010a0622f40cc81dd02de1ffc3ed87f114e2004c34a87fd13a5026e057894f025e032c295809a819702944fa80af129e0074501802f033a01e4505834f019627ac0cf81a1219a278c4e98697103a20243c4906908ba276a065c34f014a27d4057894f003a280c28788bd03320dec4f189d30d2e18e426f90a0815f02944fa88bd0322032c0b780e313c602bc50185110ffe1f6c7c5877d13a502be065816f075e27ac0a580cb02de0ebc4f5813b01c627ec05789fd0cbe02944fa84d7117a0644392863713a5038e05789fd019605bc32f80a513ea135c45e819113a618dc07183af13d60d8c191872481c7032c0b780a513ea274c31b80e3015e27f426b88bd0322280c38685110ffe45543ee87db13d61ef43f884a5170e115422b8a0b1402053435a40cb93a6048c05289f5015e27f40a38a0309a622f40908a0b0e120dc42768639019628042368455029b40b436f83e507e2109c4f94121824602944fa80af13fa051c50184d30a2222f40c88b8313d63be402d83630fb626cc7c581a11f4a048437c4123814a27d405789fd028e280c269851113c6274c0718123195227aa0a3c3af13d6051c30c835722d9051e56f8501075e27ac0d280a513ea274c0a38b4d1415051e31c86b8815f02bc0d281470cd20a2a0a3c0af075e27ac0b7814702970c8c4e94147917a064405783af13d6051c50580a513ea1454319836b07521b742718724828f1864057c8bd032202944fa8a030a2202bc50589d3028e052c0b787ff22aa1f6c4f58f8b0e36068c51e891b13c5052e50180af1416051c4e992110cd2052c0d1828a829702944fa80e30a2227ac02d81231366278c0d08381183d02be05789d2828f280c05284df13e902be50180a513ea02bc0b7921108aa137c065c1950f7627e2057c0a513ea18e41b88511117a06442708544814b051c50180af02de13940a582591416051c50180a5015e05bc0d189d30c6a2ba44f183ab06f2032a0a5c147140602bc0b784e5014a096450589eb028e280c28980af02de45544e940af833e02bc4f5814b129e0e14444414b815e27ac0cf82591416051c501814b13a61d2460289e2815f051c09880af014b253c0cf80a5108902be1d282591416051c50181a1015e2ae44f140af833e211c0a6902501660acc05790b0829b181c2df860b0869052e0988147828e0ebc0d04147828e27f429781a51f3e1b9c1454147898e32ca0a2c079129d04b603c8a0a82473ff47c68ef8822f0b0c0c58aaa821b3cdc5428299120d03d60178bfc81e70a3c7df910b00ba41b445b8b89067a11da076c28b123d032e02d8012814f09843c740a18b2205ba042c1cf20bd02062dc9146805716dc8a340278c6219f40d54013804e29741d7919900562984009819f120a295c26e819f002607840498287030e0c340138a5d075e290c469819720f61bbc32e9079210e28a40158a6106461d3c531801d02ee26441288631010900ae0138a5d033e20bc009ca33004e29741d78a43014e009c52e83af2332234c01580970026294c05080810a6a009c52e802b075e234c8cc80970026294c05082e70103038404b802714ba0ebc5218093109e298c57e8515230e1e443a58081028a051c52c80bb0a421aac68b90d3212a0df44b340a18056025c0138a5d075e46640098a531696295c26a80028103025c5318a430e16064c51d81231451004e0138a5d075e290c0cf8093109e0b2c5fd8013003e298c40d9187044e08f43c58339147500ae013801d14b9009e050809700f2298c3848557033e28a4065802f033a234c0a98b410332431452b87d90f0200ac5218b7b21aa37bc530834f06f61b9c274865f147628cc0138af9229a0ae450c827b066900ae514808106460c5c530802b146502862ab80cb01da290c0508a610056054c51987ad145102860508a4281db032c6548def14c21c6c53181950a261f6c3f882411451032e0768ca9019503b652180cb010200ac51980a7862e28a2050c6a50103155c1d280a70142294c04080970a0e144c52c8a6301e603b4659846b02c60d748ac8a6081e70e948cc40818142294c280807914c6141452c9199010232ca076c43b202610f2050c5110a1e028404b40cb89ca2982053ca290aae054c7eb817706ca028603c8a62810b021436a403b988e00ec7a9400185be00041798262813f)) (q (ReplayFast.packedGroup 6 0x11da023c02d043a38dc0238e371d4a3b3c17588b2808f3a9445982f305e23bdc6ec86cf15b6252a016cef5006e016c07281ed0342349c72e81ff074a01442d9807b235a29c41d780471c6e00b40fc83e1053a17241cd8c0502dd011e028804706a2361c73a80bb0ec5021e1678e8880df166c0a2403780de067c06c8037042614ca01bc03700de3a9477a8ef10cfe008c5074037806e01bc0cf822501b2005402b81b30126171483b9129060e01d60699210806f01bc77a8ea51c6e376410587590efe1d6c7d5803705e203640cf807503e6024c04381a31de219fc073832b1dde0e9c83b8ecf099a087c1ca408780de3bd47528e371bb2082c3ac877f05e20ddc02d801300de3a9477a85c9033e07cc50783a5065501d603a8ea5010e3b3c01f8dd905da4762043c0d900ea01e40d991d91d4a021c6ec82f105b60bd471b8e891dee443c04d853d03a9021e7528ba902ae056c71b81d5027501d603c806f1d4a3bd47e58b7b127e096c1bd84c31dee23ec5fa8139098101be0998e75010e067c06c82151c6e3a9410b8d27028e1d4c7ab85bb036601bc779807518aa3bb4618805b0026466446b83af0a0a285a03ac0930be211d2037c1331cea067c06c82151c6e3a9410b8d27028e1d6c39d8409083e3bb46c3807500dd04ce043859f08be00240994147838605160528ef6810f0364049808702f20a140d1819f03c23a9410a8e3700b6287c8ec824902770bcc77b408781b2067c0f18217036604ec0a28093050a10e404380cd002a046a0a2d06d01b104ee06c819f03c602dc7ea40d9833e04ec06c8c7d00b6004c8cc83af142e3bc465484e504fd04ee3f0819e81b3016c10c85a501b2418c6c385e70bfe01e400480971de604fc09ccba91bb1036669385a51cba024c73a828304f23ea402d88651b0d013609c80030f5e03642c88ba5009a06c44908c3303fe04ec098891d028a1bdc37488071bde07020a2c06912420c1c59c80ef01fe31ac0e0413b8f5e04e400180d90b223d543ef8f1511f609bc177808c8273219c06c85b10f5e013409c8c33027604bc140862f056504ee3d785b101b216445d28921027230cc43381b1123a14a40dc818d22822aa40568a30826f08c40ae878c81b316c402683bf02722e142d88fe109723d543d7832f0566212409d864d1f8619142fe8229026e0364130878d011903667aa826f01b104ee7aa84b9065e212409c85fd0b6231c4329861f026d04e63638f54826f047c5238348826b07dc0dc906b03ae08fc0bd411f8722047a086c10d15020bf40868afe826721d441a412f8b221f7c795412d804a1c0c5b94127923a114c092c5910fbe00ec47d40d79636035c77b849b1bb10486099825281e3029430e40b58b7e1f24127409f836a027a058c0b50ad202c4078411f84620232083c5a71fee0a3c11040d784ba2c6a048c0911afe3b5c76e836d1db102be34e869b0e421e1201ec03d0d0e44d204fcd1d1dbe0f843094077901a0e3c07d80d300ed0116430818880472d9c0d18f810dce0eac07980d7008a027c057802300b2117c7d18ca9228e15dc0358107019a30e471c838c820f0acc0588107209647ba079c04503463e04373828b01db30e47da81ba81c707b432d907713423daa022c0ed01c6470486a8ca9008a09bc1348a070bb23e8c4db844f018603cc0f3811a81e726dc22788b50c6a281c2c281d30b0e083456982d281db02bc8e040e3875e067c229891d19521764076409f875e038c0cf845301c60ebc2fa85fb123a2a34147809f01db43546f781a304de1b9c539807b02de03b43f140e3a252035a011cca9015e035c2bd85a90b4e014c2cf85f700460ebc15b805b0026054c3ef827f14ca297c21c90131f9e1c1c1f2840d14b62ccc34a8125012d02be2fa85fb01c60a3c05740e3875e038c22990d504d23e8c1378081043a37bc0d186e701e641da071c0d701c6008c86a826f0102087402b857704e6108483683f50346049c21980cc81c7035c86a826f010215dc139826914e217ec1d78407081e10647fb80430402247420784070bfa0ebc6f781a30f1e424c3728c6b212a44143ef88fb0a1a04e206bd19f1952035c6f7871b233e046c0d185751f6a1a6482580f90da1035e86a826f0b8102be04f80a50241008e65480af0012008c20984092382451c04982b31eb20ada057c023015e104c08f8409083e0a3c19782b321aa32a46f781a3071a09bc13486e9058e18b4044828505ae24740f3812c813f1c7c04f40238826102405780230956035c20f84b70bea17ec0718015023e0a3c09090d51bde0114077875f176209a4374881b04022474096803b03a616141ba82b6825b309446c870e81c70a3c09080e30a65048638f887081c71b1c8fe40d7804614ec2558413081232a40d191c11f021b9c3748fbf228e46f415b40238826047c01140af8826047c23d80af0047008c204800901ae056c7e540d78a8643540d18393127e40b406980d702d23e22011c4090bfa00545388543101a03ec6f7802301a604da057c47b0826047c20490d50da602bc2fa85fb070a0de4137854301c63e0c38f8175051e21c45ea891909fd038e369847b023e0c842ae880f00022b7447d80810fbd02be86a8413023e32a4369847b08262c1402d801300b611ec2f584cf163618444dc40a58b42029460486850d0e) (ReplayFast.packedGroup 6 0x28b451288c5144e025c34a8a2a807b424456e8820807743d447980f6806f103c203800708722c8a016c023083a106401b8167000e00ec01e8407081e12b423d80510ace159408d81750dca00b2028c16715ba22cc0958c9a806f001c01e8037014a03cc156403790d2008c203803b095a0a3c20e83bd0236014410e805705660cbc01b4051877a25fc37981a0807b00ec2568419083a001c2d486cf0d7a1b14325864716d602e447d840f08f60a3c2988add116601f406480a90be6154c56b403b8076001c2d48ff7007a1b3c203840f051e106420e88410b5a2464628886d1f2e22b44ea89cd139e1424060403d814a089201dc407081e106420e800702ce00ec2fe85ad0642077413a803d0912024201ec3210cee001c42a403b881e106420e800718be0b9456e807c800f00ec01e80ab0002001c3678419080e21a42078023106601442b39081243e05d41c88fbd1f4d014648e81070235001e147803b000200f405586cf083216b420388690b5217b4003893f21ea103c0879091123a20ca01dd10500763ccc20c804b0b520edc20e840f000a1564203805100aa235448e805908720a3c09a40559e6609a4147820120e6049a028c5911e661c4c1348225103e008c0988a97034100ee02884070ab2103c882816d0076012c14780bd03061f2a028c0f1000100f60af806705ee0b8470a401f881e101c87b914b0086023a00dc40f003644142df8179076e001400f8026807304c4129898c8037103c00d804b0086046a00fc4071eb1006e20c8adf051e00e42d191030036007c37b86e90de216fc19b822f2296046a00fc03d16820cbc33d401b851e007c00d8f268073129c028803908320a3c23d859114ee12e408c811b00aa03fc026806d060e07cc0138f171c7e3a3c1f78de880a300e47ff841915be0a3c2538ac70b2229dc7e185ad0972484408c832f02362b9c090805501fe13ec026830703b220cc1538ad9109a2acc36c8aca807300e4025802f17fa00e425c84af0b2248442dc80ec807b12e402583b7051e00140b6891d023a040418340398072188c05f81188073046408d8591020a175a014c3bb1219002e00d8069057e178400540278876036a00bc5c90b9605ba002c03d002e00cc0028027005200e4028841d1afd0146358841d1b1500e60148027000a4414045803905f2014435885a90ab23c4475c905b245a11ec33e835280a344140468edb1dba124c15d808680730144025804d0b622e94916803904462f0a014c027220a3b8478c85a9083a48b46c784071e1e050c784807300de013469b8029102a11e473b406f9dc20be4721825f0379009e0289105096a321c5d2806e800b441400284b5174a0144643806e800b44142d48559083a48b423d8407004e3b8478c8d8f1e1e3c240a184eb0a3a1f343ea8f5707da1cf46188005045a39dc12f84791c85009e2d484070ab211ec916841d004e3b6c0018f111b123c2c78382ef028613ac28e87cd0fa63d5c3f991390ae21902013c5a9080e48b420e8559220a026c3ef8027011a027a013c47b004e3a6c75c8ebb1d6a35d475885930c2e050c275863b0fde147204dc04b0b5215649168039880e00840c180390e8d01468828051190e2e9414f40879a3a38bc74d8edb1dc23b6430b81a680a312bc2038b0c807b005c0198051007a19dc88280c50fbd00f601e80c502de026c04380bb245a252a062c5a323d502ee2d88224810f026c0f280871762089204dc02f0366012c02b81110226026c05d80230ab2107420380ef216217f421287a08177012c049813d094d026e882816d004604ba01ed1050366012c2c885bf0b4616ec881922d007a41da043c5a30ba10146019801700a244145d8806f8b221f7c10e816e80a3012c15d828f190e12e43a380390b7e101c102403d8212331201bc0890f1e245a019c1f3002e293c56885b514e500b61a4811e802f00b430e8016805b3a9400b802d042a032c0198037010e3e8c11a82370c1a005c0288d27005a085471b806f05461d4c3d985b9051e131c01e8ef70136229c05d80d101a63a2477783b509023bc205dc02d006600dc0438fa3046a026c45380c5002e085471b85b9051e183411b803d1dee0bcc0f9805b1bb2035c220409b802e00cc01b802d042a0144027c015009d021e836802d802e00cc028802d043501460b5914a808f099c73e921080673a9401981a1005a38dc00b804705e60512023c8b300673a940168e37006e00cc4db80371d4a005c023886f21aa0de401680cb227e397471b82030066016c03781bf0eb21dfc1d2832919520c041ba8086808f00b471b8ea5040600dc019805b002e01bc0df87590efe0e9410d910b05fe0ca2019c2f305e20bac16c8ef71bb23b3c5348e88805b005c7b78d27006e09c41378ea50102361c76781dd01760e9c02888f0802f3bd401b802d0136005c75289d704d209947678e370cae00cc17583a7041e17243aa4017805a3bd404d8d8713ae32cc02382771d4a095448280d91c6e089410e82b500b2079413e83a5074e3b3c00b803713ae01641198cb3051e04541c8401781d2005a06cc03704c23a9476783a700a206b204dc02d040e00da023c0e500f60844693402d806e3a94016826f1d9e011c459805185de0bb477b81d11bb1011e3638036805b00dc016821d221641dc02390d506f2))) (q (q (ReplayFast.packedGroup 6 0xebc33a89bf1472308c574401180222f9a014c947053a224a013c9e9056222e2008c027016e31b40148b5103d600444854027804e29dc072857520da0a1a014c591004f32a401380830b7e00c41434027804e06bc041819f085600a2013c027006303942ba4027804e168402240278d5e00c4156808318da067c4368027008605e40d28281050e114c1198df107220b8a021c08318da218c1fb40318062020c2df8287030e02cc021403180f2020c2d0886d031219640bc818700620462041c5bb151900ae0158eb8805b0a3c016400f851e003a03fc28f015d0046147801080fb0a3c1274077851e21c2039c28f063101be14781f480db0a3c2774067851e090a02cc28f0d150156147828c80a30a3c414404d851e2bc2025c28f060d012614789e6808f0a3c3af4043851e2622020c28f160d00f6147872080770a3c21a4035851e10c2018c28f138100ae71f82f11bd1008613f863511ad00660158f6f0032261458c40199ede00ac00c898515a900660108019008200c47b7802b0b2205f414485af18660acc53b828704524354476811716422c7409b8129124a198c07e84d9011a3034265856080433dbc01585911f3201a4018801900424842015cf990062435400c82b3065e010461980350b5e05f401e8f2b00562d2c89f8b1d04ce1394001402b9866010400c832f05663e6401a85af02fa00f401d803121aa0a3c488802a807b0a3c5aa830313ba037c007403b806a16bc7cc8069051e0c845648a07121a0f2a01ac03100323dbc01a8019056630cc3538280806b435479588b318ea00d40018c4909ca2d2c58e4031806201047b791090b2100c60188019056630cc01d828704de466201dcc33138900c6887801905660cbc020828f034604641c680311ea2029c02080190566068c197838d023203fc7c086e9058e106c1478307159900c62bd80ec8057099c624800280332ec45d4803100324354017804118663dbc12c806903921644132802b0c5e0b1408b810d1e560d6463a403180324354017803110f216440e68c75141d00c600c803b1ede164461981ff01de4354089811100820a3c01e803118ea01a40968f2a807b30cc7b781ff005e010415481c9026d00ee01e8ba500324354089802f022201046198f6f101a164403681c9026e31d460688fb00ee3d1200cd0d5022230cc2d78155220a07ec00c8659123219b461c4019a01e01a45ae904d022600bc020828f096e03bc041812d0032077c18682310252045c08688b311da303455c88c7163a2b7c79540398bae41dc10e4025a0da08740724021925215442338bd51652077453b802102fa01048878b5320ce00945f0832f056602242008969078224741558116806f00e401b803a807b012407a4037876e35cc01c80370077103c68d40378072105c01d8cf90b3a0edc6728d1105d21d6c3ce8036807700ec01e81711a4900f608d8d1f007600f4688867d11f60b7468680d10fea01242d28397057e4354795403b823600f43fa803b014a349201dcd1f007a17340ee8d11042a341c2d280210c6216fc3e480430e3a434412b889f0cca10ac476823b0075010e01c845318da22cc58e82dd09b234345908229008d00f62d2917a80770c0468640398072346c68e83cf1a3d00e60038d1c806f347c6728d1b1ae616e454680a51a4a125c4ca403198ea0282016c06b034a01a4066402b9762012401f82650c5e22ca014c6cf00421af436280a5068629d403f400d8d7a003200fc28f0dd5001e00382e50bfa03aa003c02b000e0ef42d480291ea2007c003c007005311c401540078056101c147843b0b5224742fa8007009a32b45548f5920ee1ba43048c110102088c0ff8130800f17d4015891d080e0a3c21d8007071600a461c4007805616a420c8007080e17d448e828f0876028c6568f590dd2182460880bd0b8200e200fc01f02a500ae2d485591fee046a003c41d0b52001c20c85591fee0912003c419005e0a3c2d48031123a10ec203841d005a02b4015816704de00cc3118006806310ec149402b883a101c147843b0b521f0420c802b005a0ec448e402d81623d62015c4190b521f0420e8407087615642b48f5902c1001e21d8407123a16a41de800701ba00bc25f401f8b52101c125893f000e007c8e087c1087624748de8f5902f22d0200fc28f0876012c06889e71239001e00f80070ab211c456e401f8066007c20e86af005a001c2d4828f0056106420782e50be217f456e868b006223ec64c80370b92390478b8f1b1d2237ac250813f018d00de47c82a1002500ae03c8032803f00cc016828f016a0a3c2078033000e399401584fd24362b7400f811a80671064207841d000e16a41db803702ce00ec01e8add055600cc4a4897503ba170201ec41d006e059c0039091007a0aac4ba403da122101c4798439116500ee1478007003e41cc56e401f805a16a40928b47003d00de147841d080e00b400385a9183241cc56e803700863fdc0928201229500de1db8037000e16a460c907315ba00cc1a7841d00760e1465483790b82272201dcb8f1f7622cc1568347028205441c84037883a103c20c85a908be46d400383b7006e00ec8488add006600f4028841d0b52117c1484051828226ba01ec419080e16a48da802d083a103c22f8007006e00ec8488add019e05241a7803d0026) (ReplayFast.packedGroup 5 0xc4216805301f2002a006c5ff0f8228c2004c009001a0202004c0090be217dc006801100f20014018805b0126004c04b8015044a41dc0318f6700ce015438d803f141e1724887885d0ff100560028011006217c42fb800d00f2015c032805b0026024c7b380670e36283c0ed873107c500360088717002a00c42fb85f100e6003402c401580220014037807f012601f2008c005033d002e0188087221500160028011001617e438b85f300da029403b400b800a00dc01d802b002200cc00a800b0036089410d80a51faa16fc00f401b800a00dc01d802b00360092019c005006e00ec015801b004a046a00dc0110a72006c2038033023610e473e8670805700ec01b8005002232a458e88b3025200d4003841d0832006c091802b0a26045a01ac03d004b0014008806b007600dc01c92110086164401880250b4e2b6c3108bd50aa2171425e80350091010e034806b0b9a02942df80410bae452c908846f009500f601d80050022467c112821b0b9a41dc0218b2e807700dc0028011195209bc132801900c2046c00d8533014a08244eb87c904522c742fe8044806f00140088ca908a6104c20b840f0bfa048c01d826f04ca00647d18b1d0252045c3c68513006e3b8c1eb8ed2807717d40028011007a1644018804d0b8a00ea026c005007a004401885fd0b2215449089076807b00142fd85f50022105c2098123081e00f4027811b009a032c908832d08de03ea027c005002202943e485f50b9a105c20981230bfa17ec207840108a610ec654806b00d22094525805118da23b458e8129022e066c57185130fca1e24459813708ba01c4198890f119e18e425d8af2809b071c027401f802a41dc03180750095001600f804d0bb2196c014800518da114a026c5fb0106007c2fe80230e4617d4836907700c61714023804d07460102041c08100610136306917e803f01342fd801e800b08ac1db8007000a039408d401f8bea038c00f404d8bf6020c0e5887f0bea17f4011809d0e460132043c03103d241da041d14703961762021c04312950116654819b0fda046c7da80e12216086c13782650696043408b83ad0251010e2fa88ce8063087400c82228053068486a89b70052067c0d08385070e0de445a80310086225c14b88a28087004422786350342011414b8907118e240448383af0cea24e4021892e808b18d446e88c711b60ebc33a88e511c6010e26d8ae8806300442278635064a0abc14a81b7150a231c53e8191052a0abc008844f0e0a068433a83af153e2a8428980948053067c01881a100f60e1401440318022067c0d0838706f20b4c45a801102de18d4458807b0342)) (q (ReplayFast.packedGroup 4 0x99400640078012000c7998001000a0074007800d005100060048003000e0064002800b1e66000401789d7001f0ebc1348b3111fa0b9a005c007000a0ebc4eb91d9055a08d4018827d0059001e0058007001216440018005044a3e5c1d7816f00f6030c15684c5002e08345e240078012000c003840f0249002e042826513ad002600486cd05ce0012004c5a70012194c0058321000a11441998a070789002e002800912420c82004cb010009000e00280030032026400180850bfa000c00c85ab16a60024137800b0b0a003c1668fb5064d003e00c80d10235002e00180190caa046a004c93f1575000e004800b05a2189c2bf85890b0a473473e8005075e43448a3800f006207fc136816f00f6000c26e8047004d003e002800900160b442c28627239a43448a382cd034a00441128165001e01ac11e881b0dd246ba008cfe51f6a017a005c0d101aa123c0024009800a002c490800b076246c4008856300120262008d0730017114445440098206042c08c40058012001400588370bce008c4eb919880170014004800b033e00c42c8906d0b4e117c0118fa32331003602e80308017002c0028009238227fc21780b704b6016c009827f02a6172478d80211645002e0028009002200c483680230e46002c00685a700b6283c0a987de8017) (ReplayFast.packedGroup 2 0xa0ebc000859f0012002c00190d10cca199c33589c70ef6091c182400380160ebc00380010012000c2f58f3323b1002e00080810012434433286670081001e0028009000e4344332866700820212003d0170003000400380231165001e0008003000e00141d791990052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26313 : (runProg 6 (evenMask 217) (s26313,get4 s26313 0) p26313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h88 h90 h92 h99 h100 h102 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z978,(R Z5304 u120 120),Z978,Z978⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z6186 u92 92),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2806,(R Z7176 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z4634,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),Z5443,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2139,Z6531,Z2139,Z2139⟩,⟨Z3094,(R Z7575 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4835 u72 72) u120 120),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,Z5662,Z1343,Z1343⟩,⟨Z2348,Z6760,Z2348,Z2348⟩,⟨(R u127 Z3262 127),(R Z7762 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5113 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1535,Z5959,Z1535,Z1535⟩,⟨(R u113 Z2529 113),(R Z6987 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4006 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1020 u92 92),(R Z5328 u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u102 Z1972 102),Z6242,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2946 113),(R Z7227 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4764 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1194 24),(R Z5503 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2155,(R Z6610 u108 108),Z2155,Z2155⟩,⟨(R u127 Z3154 127),(R Z7640 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4884 u72 72),Z618,Z618⟩,⟨Z1405,(R Z5747 u120 120),Z1405,Z1405⟩,⟨(R u102 Z2376 102),Z6835,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3300 127),Z7841,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z788 79),Z5185,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6034,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z7052,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4198 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,Z5369,Z1070,Z1070⟩,⟨(R u36 Z2037 36),Z6310,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2990,Z7275,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z372 24),(R Z4783 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1257,(R Z5538 u90 90),Z1257,Z1257⟩,⟨(R Z2186 u108 108),Z6664,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u118 Z3211 118),(R Z7674 u92 92),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z690,(R (R Z4902 u72 72) u120 120),Z690,Z690⟩,⟨Z1490,Z5831,Z1490,Z1490⟩,⟨(R u102 Z2394 102),Z6882,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3412⟩,⟨⟨Z887,(R Z5219 u120 120),Z887,Z887⟩,⟨(R u99 Z1808 99),Z6075,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z7112 u92 92),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4354,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1107,(R Z5415 u120 120),Z1107,Z1107⟩,⟨Z2109,(R Z6450 u92 92),Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z7412,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4806 u72 72),Z459,Z459⟩,⟨Z1294,(R Z5583 u90 90),Z1294,Z1294⟩,⟨Z2254,Z6716,Z2254,Z2254⟩,⟨(R u63 Z3239 63),Z7717,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R Z5085 u120 120),Z719,Z719⟩,⟨Z1511,(R Z5857 u120 120),Z1511,Z1511⟩,⟨Z2479,(R Z6934 u92 92),Z2479,Z2479⟩,Z3500⟩,⟨⟨Z948,Z5254,Z948,Z948⟩,⟨(R u36 Z1838 36),Z6130,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7134,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z984,(R Z5310 u120 120),Z984,Z984⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6202,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u127 Z2849 127),Z7185,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z4678,Z244,Z244⟩,⟨Z1181,Z5457,Z1181,Z1181⟩,⟨Z2143,Z6543,Z2143,Z2143⟩,⟨(R Z3118 u108 108),Z7590,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4848 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,Z5694,Z1366,Z1366⟩,⟨Z2354,Z6776,Z2354,Z2354⟩,⟨(R u63 Z3267 63),Z7802,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5137,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1542,Z5990,Z1542,Z1542⟩,⟨(R u113 Z2534 113),(R Z7017 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4030 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5337 u90 90) u120 120),Z1025,Z1025⟩,⟨(R Z2002 u35 35),Z6262,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2955 113),(R Z7235 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R Z4768 u72 72),Z300,Z300⟩,⟨(R u24 Z1198 24),(R Z5507 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2168,Z6620,Z2168,Z2168⟩,⟨(R u127 Z3165 127),(R (R Z7647 u92 92) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4888 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1415 u12 12),(R Z5751 u120 120),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u102 Z2382 102),Z6842,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1629,Z6042,Z1629,Z1629⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7070 u92 92),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4250,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,Z5392,Z1075,Z1075⟩,⟨(R u36 Z2047 36),(R Z6330 u108 108),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3002,Z7287,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),(R Z4788 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R (R Z5563 u90 90) u120 120),Z1277,Z1277⟩,⟨Z2212,(R Z6679 u108 108),Z2212,Z2212⟩,⟨(R u118 Z3217 118),(R (R Z7681 u92 92) u108 108),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z697,(R Z5059 u90 90),Z697,Z697⟩,⟨Z1496,Z5839,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6896 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452⟩,⟨⟨Z903,(R Z5223 u90 90),Z903,Z903⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6086,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨(R u36 Z2664 36),(R Z7117 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4374 u90 90),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u118 Z1111 118),(R Z5419 u90 90),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2115,(R Z6467 u92 92),Z2115,Z2115⟩,⟨(R u127 Z3050 127),(R (R Z7429 u92 92) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z484,(R Z4811 u72 72),Z484,Z484⟩,⟨Z1298,Z5591,Z1298,Z1298⟩,⟨Z2295,Z6732,Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z7727,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,Z5090,Z723,Z723⟩,⟨Z1515,Z5864,Z1515,Z1515⟩,⟨(R Z2503 u108 108),(R Z6941 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3524⟩,⟨⟨Z952,Z5262,Z952,Z952⟩,⟨(R Z1893 u38 38),Z6146,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z7154,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z989 24),Z5315,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1963 102),(R Z6214 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u24 Z2878 24),Z7199,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4726 u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1186 24),Z5462,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2147,Z6554,Z2147,Z2147⟩,⟨(R (R Z3122 u92 92) u108 108),Z7615,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4855 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1390 u92 92),Z5734,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2361,(R Z6818 u92 92),Z2361,Z2361⟩,⟨(R u63 Z3271 63),(R Z7823 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),Z5172,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1549 u90 90),(R Z6010 u108 108),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2541,(R Z7027 u108 108),Z2541,Z2541⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,Z5345,Z1048,Z1048⟩,⟨(R u99 Z2015 99),(R Z6274 u108 108),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2965,(R Z7243 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),(R Z4772 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),(R (R Z5518 u90 90) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2172,(R Z6635 u108 108),Z2172,Z2172⟩,⟨Z3196,(R Z7660 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R Z4894 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1464,Z5819,Z1464,Z1464⟩,⟨Z2386,(R Z6864 u108 108),Z2386,Z2386⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5197,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6054 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),Z7096,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4314 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1079 24),Z5399,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2058 102),Z6410,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3012,Z7331,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R Z4795 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),(R (R Z5569 u90 90) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),Z6691,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3222,(R Z7692 u108 108),Z3222,Z3222⟩⟩,⟨⟨Z705,Z5071,Z705,Z705⟩,⟨Z1501,(R Z5844 u120 120),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6905 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3465⟩,⟨⟨(R Z914 u90 90),(R Z5231 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1830 36),Z6098,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7123 u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4458 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u118 Z1121 118),(R Z5427 u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R Z2130 u97 97),(R Z6484 u92 92),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3061 127),(R Z7439 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R (R Z4815 u72 72) u90 90),Z492,Z492⟩,⟨Z1302,Z5606,Z1302,Z1302⟩,⟨Z2326,Z6742,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z7749 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5101,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1519,Z5868,Z1519,Z1519⟩,⟨(R u49 Z2510 49),(R Z6971 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3553⟩,⟨⟨Z969,Z5288,Z969,Z969⟩,⟨(R u102 Z1899 102),Z6158,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z7159,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3990 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1012,(R Z5324 u120 120),Z1012,Z1012⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6224,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u49 Z2921 49),Z7220,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z281,(R (R Z4754 u72 72) u90 90),Z281,Z281⟩,⟨(R u24 Z1190 24),Z5490,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2151,Z6560,Z2151,Z2151⟩,⟨(R u63 Z3140 63),Z7631,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z4876 u72 72),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1396,Z5738,Z1396,Z1396⟩,⟨(R Z2370 u38 38),(R Z6826 u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3293 127),Z7829,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5181,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6020,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7041 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1057,Z5356,Z1057,Z1057⟩,⟨Z2027,Z6290,Z2027,Z2027⟩,⟨Z2984,(R Z7252 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R Z349 u72 72),(R Z4778 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1235,(R Z5530 u90 90),Z1235,Z1235⟩,⟨Z2182,Z6651,Z2182,Z2182⟩,⟨(R Z3202 u54 54),(R Z7669 u92 92),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4898 u72 72) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,(R Z5825 u120 120),Z1471,Z1471⟩,⟨Z2390,Z6873,Z2390,Z2390⟩,Z3376⟩,⟨⟨Z864,Z5209,Z864,Z864⟩,⟨(R Z1737 u38 38),Z6062,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 (R u99 Z2623 99) 113),(R Z7107 u92 92),(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4338,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1087 24),(R Z5409 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2104,(R Z6431 u108 108),Z2104,Z2104⟩,⟨(R Z3016 u90 90),(R Z7340 u92 92),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4799 u72 72) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1290,(R Z5576 u90 90),Z1290,Z1290⟩,⟨(R u36 Z2247 36),Z6706,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3234 63),Z7712,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,Z5075,Z715,Z715⟩,⟨Z1506,Z5853,Z1506,Z1506⟩,⟨Z2465,(R Z6912 u108 108),Z2465,Z2465⟩,Z3493⟩,⟨⟨Z934,Z5243,Z934,Z934⟩,⟨(R u36 Z1834 36),Z6106,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7130,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4510,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),Z5432,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2135 u97 97),Z6503,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3085,(R Z7567 u92 92),Z3085,Z3085⟩⟩,⟨⟨Z503,(R (R (R Z4823 u72 72) u90 90) u120 120),Z503,Z503⟩,⟨Z1306,Z5639,Z1306,Z1306⟩,⟨Z2343,Z6753,Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R Z7754 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5109 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1528,Z5883,Z1528,Z1528⟩,⟨(R u49 Z2518 49),(R Z6978 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3578⟩,⟨⟨Z974,Z5297,Z974,Z974⟩,⟨(R u102 Z1906 102),Z6167,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u118 Z2797 118),(R Z7166 u108 108),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z981 24),(R Z5307 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1954 102),Z6190,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2814 63),Z7177,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4638 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),Z5447,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2140,Z6538,Z2140,Z2140⟩,⟨Z3096,(R Z7577 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4836 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1355,Z5681,Z1355,Z1355⟩,⟨Z2349,Z6761,Z2349,Z2349⟩,⟨(R u127 Z3263 127),Z7765,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5114 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1536,Z5966,Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6988,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4018 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5329 u90 90),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1977,(R Z6246 u92 92),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z7231 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4765 u72 72) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1195 24),Z5504,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2156,(R Z6611 u108 108),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z7642 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4885 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1407,Z5748,Z1407,Z1407⟩,⟨Z2377,Z6836,Z2377,Z2377⟩,⟨(R Z3316 u120 120),(R Z7845 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5187 u120 120),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6035,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),(R Z7056 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1071,(R Z5370 u120 120),Z1071,Z1071⟩,⟨Z2038,Z6311,Z2038,Z2038⟩,⟨Z2992,Z7277,Z2992,Z2992⟩⟩,⟨⟨Z375,(R Z4784 u72 72),Z375,Z375⟩,⟨Z1259,(R (R Z5539 u90 90) u120 120),Z1259,Z1259⟩,⟨Z2187,Z6670,Z2187,Z2187⟩,⟨(R u118 Z3212 118),(R Z7677 u92 92),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z691,(R Z4903 u72 72),Z691,Z691⟩,⟨Z1492,(R Z5832 u120 120),Z1492,Z1492⟩,⟨Z2397,(R Z6889 u92 92),Z2397,Z2397⟩,Z3417⟩,⟨⟨Z888,Z5220,Z888,Z888⟩,⟨(R u99 Z1809 99),Z6078,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u113 Z2635 113),(R (R Z7113 u92 92) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4358 u120 120),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1108,(R Z5416 u120 120),Z1108,Z1108⟩,⟨Z2110,(R Z6454 u92 92),Z2110,Z2110⟩,⟨(R u63 Z3037 63),Z7422,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z478,(R Z4807 u72 72),Z478,Z478⟩,⟨Z1295,(R (R Z5584 u90 90) u120 120),Z1295,Z1295⟩,⟨(R u36 Z2256 36),(R Z6719 u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3247 63),(R Z7723 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,Z5086,Z720,Z720⟩,⟨Z1512,Z5858,Z1512,Z1512⟩,⟨Z2496,Z6935,Z2496,Z2496⟩,Z3501⟩,⟨⟨Z949,(R Z5255 u120 120),Z949,Z949⟩,⟨(R u36 (R Z1843 u35 35) 36),Z6131,(R u36 (R Z1843 u35 35) 36),(R u36 (R Z1843 u35 35) 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7136,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,(R Z5311 u120 120),Z985,Z985⟩,⟨(R u102 Z1959 102),Z6203,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2850 127),(R Z7190 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z4694,Z247,Z247⟩,⟨(R u24 Z1183 24),Z5458,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2144,Z6546,Z2144,Z2144⟩,⟨(R Z3119 u92 92),Z7596,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4852 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R Z5706 u120 120),Z1382,Z1382⟩,⟨Z2355,Z6782,Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z7818 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5145 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1546,Z5991,Z1546,Z1546⟩,⟨(R u113 Z2536 113),Z7018,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4034 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,(R Z5338 u90 90),Z1037,Z1037⟩,⟨(R u99 Z2004 99),Z6266,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u113 Z2956 113),(R Z7237 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4769 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1199 24),(R Z5510 u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2169,Z6627,Z2169,Z2169⟩,⟨(R u127 Z3166 127),(R Z7648 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4889 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1420 u12 12),Z5752,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u102 Z2383 102),(R Z6843 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5192,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6043,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7071,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4254,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5393,Z1076,Z1076⟩,⟨(R u36 Z2048 36),Z6334,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3003,Z7289,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),(R Z4791 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,(R Z5565 u90 90),Z1280,Z1280⟩,⟨(R Z2214 u35 35),(R Z6680 u108 108),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u118 Z3218 118),(R Z7684 u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z702,Z5061,Z702,Z702⟩,⟨Z1497,(R Z5840 u120 120),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6898,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨(R Z911 u90 90),(R Z5224 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6087,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u36 Z2666 36),Z7118,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4378 u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u118 Z1112 118),(R Z5420 u90 90),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2116,(R (R Z6474 u92 92) u108 108),Z2116,Z2116⟩,⟨(R u127 Z3051 127),(R Z7433 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4812 u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1299,Z5601,Z1299,Z1299⟩,⟨Z2300,(R Z6736 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z7731,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5091,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1516,Z5865,Z1516,Z1516⟩,⟨Z2504,Z6943,Z2504,Z2504⟩,Z3525⟩,⟨⟨Z961,(R Z5265 u120 120),Z961,Z961⟩,⟨(R Z1894 u38 38),(R Z6150 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z7155,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5316,Z999,Z999⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6218,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R Z2880 u54 54),Z7201,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4751 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1187 24),Z5463,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2148,Z6555,Z2148,Z2148⟩,⟨(R (R Z3123 u92 92) u108 108),Z7617,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4856 u72 72) u120 120),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1392 u92 92),(R Z5735 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2364,(R Z6822 u92 92),Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7824 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),Z5173,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1551 u90 90),(R Z6011 u108 108),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2543 49),Z7031,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4130,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z5349 u120 120),Z1051,Z1051⟩,⟨(R u99 Z2016 99),(R Z6276 u108 108),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2977,Z7245,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z343 79),(R Z4773 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1203 24),(R Z5520 u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2179,Z6639,Z2179,Z2179⟩,⟨(R Z3199 u54 54),(R (R Z7662 u92 92) u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4895 u72 72) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1465,(R Z5820 u120 120),Z1465,Z1465⟩,⟨Z2387,Z6865,Z2387,Z2387⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5205 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6055 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z7100,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1081,(R Z5400 u120 120),Z1081,Z1081⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6411,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R Z3013 u90 90),(R Z7332 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4796 u72 72) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),(R Z5571 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,Z6692,Z2243,Z2243⟩,⟨(R u118 Z3223 118),Z7693,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z708,Z5072,Z708,Z708⟩,⟨Z1502,Z5848,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6906,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3488⟩,⟨⟨(R Z915 u90 90),(R (R Z5232 u90 90) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1831 36),Z6099,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2695 u120 120),Z7124,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4466,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 Z1122 118),(R (R Z5428 u90 90) u120 120),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R Z2131 u97 97),(R Z6490 u92 92),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3062 127),Z7441,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4818 u72 72) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1303,Z5607,Z1303,Z1303⟩,⟨Z2327,Z6747,Z2327,Z2327⟩,⟨(R u127 Z3255 127),Z7750,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5103 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R Z5870 u120 120),Z1520,Z1520⟩,⟨(R u49 Z2511 49),(R Z6972 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩,⟨⟨Z970,(R Z5289 u120 120),Z970,Z970⟩,⟨(R u102 Z1900 102),Z6159,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 Z2788 118),Z7162,(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3994 u72 72) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5325,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u102 Z1968 102),Z6230,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),Z7223,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4756 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1191 24),(R Z5491 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2152,Z6566,Z2152,Z2152⟩,⟨(R u127 Z3151 127),(R Z7636 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4877 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1398,Z5739,Z1398,Z1398⟩,⟨(R Z2372 u38 38),Z6829,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3294 127),Z7831,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z768 15),Z5182,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6027,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z7042,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4178 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R Z5360 u120 120),Z1058,Z1058⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,⟨Z2986,Z7256,Z2986,Z2986⟩⟩,⟨⟨(R u24 Z365 24),(R Z4780 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1236,(R Z5531 u90 90),Z1236,Z1236⟩,⟨(R Z2183 u108 108),(R Z6654 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3203 u54 54),(R Z7670 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z671,(R Z4899 u72 72),Z671,Z671⟩,⟨Z1478,Z5827,Z1478,Z1478⟩,⟨(R u102 Z2391 102),(R Z6875 u108 108),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3378⟩,⟨⟨Z875,Z5210,Z875,Z875⟩,⟨(R u102 Z1755 102),Z6063,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2624 113),(R Z7108 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4342,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1088 24),Z5410,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2105,Z6434,Z2105,Z2105⟩,⟨(R Z3017 u90 90),Z7346,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4800 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1291,(R Z5577 u90 90),Z1291,Z1291⟩,⟨Z2248,Z6707,Z2248,Z2248⟩,⟨(R u63 Z3235 63),(R Z7713 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,Z5077,Z716,Z716⟩,⟨Z1507,(R Z5854 u120 120),Z1507,Z1507⟩,⟨Z2475,Z6913,Z2475,Z2475⟩,Z3495⟩,⟨⟨Z939,(R Z5244 u120 120),Z939,Z939⟩,⟨(R u36 Z1835 36),Z6110,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7131,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4538,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1133 24),Z5436,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2136,Z6507,Z2136,Z2136⟩,⟨Z3086,(R Z7571 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4824 u72 72) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1307,Z5648,Z1307,Z1307⟩,⟨Z2344,Z6754,Z2344,Z2344⟩,⟨(R u127 Z3259 127),Z7756,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5110 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1529,Z5911,Z1529,Z1529⟩,⟨(R u113 Z2525 113),(R Z6979 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3579⟩,⟨⟨(R u24 Z975 24),Z5299,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1911,Z6170,Z1911,Z1911⟩,⟨(R u118 (R u102 Z2798 102) 118),Z7167,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z982 24),Z5308,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1955 102),Z6194,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2846 127),Z7181,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4654,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R Z5451 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2141,Z6539,Z2141,Z2141⟩,⟨Z3099,Z7581,Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4838 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1356,Z5688,Z1356,Z1356⟩,⟨Z2351,(R Z6767 u92 92),Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7767,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5127,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1540,Z5968,Z1540,Z1540⟩,⟨(R u113 Z2531 113),Z6989,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3602⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4022 u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5335 u90 90),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z1980,Z6250,Z1980,Z1980⟩,⟨(R u113 Z2952 113),(R (R Z7233 u92 92) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4766 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1196 24),Z5505,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2159,Z6615,Z2159,Z2159⟩,⟨(R u127 Z3163 127),(R Z7645 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4886 u72 72) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1409,Z5749,Z1409,Z1409⟩,⟨(R u102 Z2379 102),Z6838,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3317,(R Z7847 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5188,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨(R u113 Z2571 113),Z7057,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4210,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,Z5371,Z1072,Z1072⟩,⟨Z2039,Z6319,Z2039,Z2039⟩,⟨Z2994,(R Z7284 u108 108),Z2994,Z2994⟩⟩,⟨⟨Z406,(R (R Z4785 u72 72) u90 90),Z406,Z406⟩,⟨Z1260,(R Z5540 u90 90),Z1260,Z1260⟩,⟨(R Z2188 u108 108),(R Z6674 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u118 Z3214 118),(R (R Z7678 u92 92) u108 108),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z694,Z5057,Z694,Z694⟩,⟨Z1494,Z5833,Z1494,Z1494⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3418⟩,⟨⟨Z889,Z5221,Z889,Z889⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),(R Z6082 u108 108),(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z7114 u92 92),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,Z3726⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R u118 Z1109 118),Z5417,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2112,(R Z6455 u92 92),Z2112,Z2112⟩,⟨(R u127 Z3045 127),(R Z7423 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4809 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1296,(R (R Z5585 u90 90) u120 120),Z1296,Z1296⟩,⟨(R u36 Z2259 36),Z6720,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3248 127),(R Z7724 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z5087,Z721,Z721⟩,⟨Z1513,Z5859,Z1513,Z1513⟩,⟨(R Z2501 u108 108),Z6936,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3517⟩,⟨⟨Z950,Z5256,Z950,Z950⟩,⟨Z1871,Z6139,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7151,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z987 24),Z5312,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6207,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u127 Z2852 127),Z7191,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,(R Z4710 u120 120),Z261,Z261⟩,⟨(R u24 Z1184 24),Z5460,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2145,Z6547,Z2145,Z2145⟩,⟨(R (R Z3120 u92 92) u108 108),Z7611,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4853 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1388 u92 92),(R Z5729 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2358,Z6807,Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z7819,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5147,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1547 u90 90),Z5999,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2538 113),Z7019,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4038 u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5339 u90 90),Z1044,Z1044⟩,⟨(R u99 Z2009 99),Z6267,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u113 Z2958 113),Z7238,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4770 u72 72) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1200 24),(R Z5514 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2170,Z6631,Z2170,Z2170⟩,⟨Z3175,(R Z7649 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R Z4890 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,Z5817,Z1447,Z1447⟩,⟨Z2384,Z6845,Z2384,Z2384⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5193,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1656 u88 88),Z6050,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2575 113),Z7081,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4270,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1077 24),(R Z5394 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z2049 36),Z6406,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3005,Z7291,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z434 65),(R Z4792 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),(R Z5567 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u99 Z2229 99),(R Z6686 u108 108),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u118 Z3220 118),(R Z7686 u92 92),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z703,Z5062,Z703,Z703⟩,⟨Z1499,Z5841,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6900,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨(R Z912 u90 90),(R Z5228 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6091,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2682,Z7120,Z2682,Z2682⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4410 u90 90) u120 120),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1119,(R Z5423 u90 90),Z1119,Z1119⟩,⟨Z2121,(R (R Z6476 u92 92) u108 108),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7434,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4813 u72 72) u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1300,Z5604,Z1300,Z1300⟩,⟨Z2318,Z6737,Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z7741,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5095,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1517,(R Z5866 u120 120),Z1517,Z1517⟩,⟨(R Z2505 u108 108),Z6945,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3546⟩,⟨⟨Z966,Z5266,Z966,Z966⟩,⟨(R Z1896 u38 38),(R Z6151 u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z7157,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3982 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z5320,Z1000,Z1000⟩,⟨(R u102 Z1965 102),Z6219,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2912,(R Z7215 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R Z272 u38 38),(R Z4752 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1188 24),Z5488,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2149,Z6558,Z2149,Z2149⟩,⟨(R u63 Z3127 63),(R Z7626 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4857 u72 72),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨Z2367,(R (R Z6824 u92 92) u108 108),Z2367,Z2367⟩,⟨(R u63 Z3274 63),(R Z7826 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z762 15),Z5178,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1552 u90 90),Z6015,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2544 49),Z7033,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4134 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1052,Z5350,Z1052,Z1052⟩,⟨Z2019,Z6278,Z2019,Z2019⟩,⟨Z2978,Z7247,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R Z4776 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1204 24),(R Z5521 u90 90),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2180,Z6643,Z2180,Z2180⟩,⟨Z3200,(R Z7667 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4896 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1469,Z5823,Z1469,Z1469⟩,⟨(R u102 Z2388 102),Z6866,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5206,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6058,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z7104,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1082,Z5401,Z1082,Z1082⟩,⟨Z2083,Z6423,Z2083,Z2083⟩,⟨(R Z3014 u90 90),(R Z7336 u92 92),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4797 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,(R Z5572 u90 90),Z1287,Z1287⟩,⟨(R u36 Z2244 36),Z6698,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3226,Z7694,Z3226,Z3226⟩⟩,⟨⟨Z710,Z5073,Z710,Z710⟩,⟨Z1503,(R Z5850 u120 120),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6907,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3489⟩,⟨⟨Z917,(R Z5234 u90 90),Z917,Z917⟩,⟨(R u36 Z1832 36),Z6102,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2696 u100 100) u120 120),Z7125,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4470,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1123 u88 88),(R Z5430 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2133 u97 97),Z6494,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3063 127),Z7446,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4819 u72 72) u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1304,Z5636,Z1304,Z1304⟩,⟨Z2328,Z6748,Z2328,Z2328⟩,⟨(R u127 Z3256 127),Z7751,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5104 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1525,Z5871,Z1525,Z1525⟩,⟨(R u49 Z2514 49),(R Z6975 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3572⟩,⟨⟨(R u24 Z971 24),(R Z5295 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1901 102),Z6160,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z7163 u108 108),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3998 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5326,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6231,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2940 113),Z7224,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4757 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1192 24),Z5493,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2153,Z6567,Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R (R Z7638 u92 92) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z4879 u72 72),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1401,(R Z5740 u120 120),Z1401,Z1401⟩,⟨(R Z2373 u38 38),Z6832,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3296 127),(R Z7836 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5183,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6030,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),Z7046,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4186,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,Z5365,Z1063,Z1063⟩,⟨(R u36 Z2035 36),(R Z6302 u92 92),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2987,(R Z7273 u108 108),Z2987,Z2987⟩⟩,⟨⟨Z366,(R (R Z4781 u72 72) u120 120),Z366,Z366⟩,⟨Z1247,(R Z5535 u90 90),Z1247,Z1247⟩,⟨(R Z2184 u108 108),(R Z6655 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u118 Z3208 118),(R Z7672 u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z688,(R Z4900 u72 72),Z688,Z688⟩,⟨Z1479,Z5828,Z1479,Z1479⟩,⟨(R u102 Z2392 102),(R Z6877 u108 108),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3380⟩,⟨⟨Z885,Z5211,Z885,Z885⟩,⟨(R u102 Z1756 102),Z6070,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z7110 u92 92),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4346,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1090 24),(R Z5412 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2107,Z6438,Z2107,Z2107⟩,⟨Z3018,Z7355,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4801 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1292,(R (R Z5581 u90 90) u120 120),Z1292,Z1292⟩,⟨(R u36 Z2250 36),Z6708,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3237 63),Z7714,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,Z5081,Z717,Z717⟩,⟨Z1508,Z5855,Z1508,Z1508⟩,⟨Z2477,Z6914,Z2477,Z2477⟩,Z3496⟩,⟨⟨Z940,Z5245,Z940,Z940⟩,⟨(R u36 Z1836 36),Z6126,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2700,(R Z7132 u108 108),Z2700,Z2700⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4542 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z5440 u120 120),Z1167,Z1167⟩,⟨Z2137,(R Z6514 u108 108),Z2137,Z2137⟩,⟨Z3087,(R (R Z7573 u92 92) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4825 u72 72) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1308,(R Z5650 u120 120),Z1308,Z1308⟩,⟨Z2345,Z6757,Z2345,Z2345⟩,⟨(R u127 Z3260 127),Z7758,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5111 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1530,Z5954,Z1530,Z1530⟩,⟨(R u113 Z2526 113),Z6982,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3582⟩,⟨⟨(R u24 Z976 24),(R Z5300 u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1912,Z6174,Z1912,Z1912⟩,⟨(R u118 (R u102 Z2799 102) 118),Z7169,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z983 24),Z5309,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6195,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u127 Z2847 127),(R Z7183 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4658,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),Z5453,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,Z6542,Z2142,Z2142⟩,⟨Z3108,Z7587,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4846 u72 72) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,Z5693,Z1364,Z1364⟩,⟨Z2352,Z6768,Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7798 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5135 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1541,Z5987,Z1541,Z1541⟩,⟨(R u113 Z2533 113),Z6994,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3604⟩⟩,⟨⟨⟨Z35,(R Z4026 u72 72),Z35,Z35⟩,⟨Z1023,(R Z5336 u90 90),Z1023,Z1023⟩,⟨Z2001,Z6254,Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R Z7234 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4767 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1197 24),(R Z5506 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2167,Z6619,Z2167,Z2167⟩,⟨(R u127 Z3164 127),(R Z7646 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4887 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1412,(R Z5750 u120 120),Z1412,Z1412⟩,⟨Z2380,Z6841,Z2380,Z2380⟩,Z3318⟩,⟨⟨(R u79 Z794 79),(R Z5190 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u24 Z1617 24),Z6039,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7067,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4242 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,Z5372,Z1074,Z1074⟩,⟨Z2040,Z6323,Z2040,Z2040⟩,⟨Z2997,(R Z7286 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z414 1),(R Z4786 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R Z5541 u90 90),Z1274,Z1274⟩,⟨Z2189,(R Z6675 u108 108),Z2189,Z2189⟩,⟨Z3215,(R (R Z7679 u92 92) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z696,Z5058,Z696,Z696⟩,⟨Z1495,Z5838,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6894,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3420⟩,⟨⟨Z902,(R Z5222 u90 90),Z902,Z902⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z6083 u108 108),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨Z2647,(R Z7115 u92 92),Z2647,Z2647⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4366,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1110,(R Z5418 u90 90),Z1110,Z1110⟩,⟨Z2113,(R Z6463 u92 92),Z2113,Z2113⟩,⟨(R u127 Z3049 127),(R Z7427 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4810 u72 72) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1297,(R Z5586 u90 90),Z1297,Z1297⟩,⟨(R Z2265 u12 12),Z6727,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3249 127),(R Z7726 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z5088 u90 90),Z722,Z722⟩,⟨Z1514,(R Z5863 u120 120),Z1514,Z1514⟩,⟨(R Z2502 u108 108),Z6939,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3519⟩,⟨⟨Z951,Z5261,Z951,Z951⟩,⟨(R Z1892 u38 38),Z6143,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7153 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z988 24),(R Z5313 u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6210,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R Z2855 u120 120),Z7195,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z268,(R Z4722 u120 120),Z268,Z268⟩,⟨(R u24 Z1185 24),(R Z5461 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2146,(R Z6551 u108 108),Z2146,Z2146⟩,⟨(R (R Z3121 u92 92) u108 108),Z7614,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4854 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1389 u92 92),Z5732,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2360,Z6817,Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z7822,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),Z5166,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1548 u90 90),Z6003,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7021,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4046 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5341,Z1046,Z1046⟩,⟨(R u99 Z2010 99),Z6270,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2961,Z7241,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R Z4771 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),(R Z5517 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2171,(R Z6634 u108 108),Z2171,Z2171⟩,⟨Z3177,(R Z7651 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4891 u72 72) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1452,Z5818,Z1452,Z1452⟩,⟨(R u102 Z2385 102),Z6847,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5194 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6051,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2576 113),(R Z7095 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3683⟩⟩,⟨⟨⟨Z87,(R Z4302 u120 120),Z87,Z87⟩,⟨(R u24 Z1078 24),Z5398,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2050,Z6407,Z2050,Z2050⟩,⟨Z3008,Z7321,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),(R Z4793 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),(R Z5568 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u99 Z2230 99),(R Z6687 u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u118 Z3221 118),Z7690,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z704,(R Z5070 u120 120),Z704,Z704⟩,⟨Z1500,Z5843,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6902,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3460⟩,⟨⟨Z913,(R Z5230 u90 90),Z913,Z913⟩,⟨(R u36 Z1829 36),Z6092,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2688,Z7121,Z2688,Z2688⟩,Z3745⟩⟩,⟨⟨⟨Z194,(R Z4418 u90 90),Z194,Z194⟩,⟨(R u118 Z1120 118),(R Z5424 u90 90),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2125,(R Z6482 u92 92),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z7437,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4814 u72 72) u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1301,(R Z5605 u120 120),Z1301,Z1301⟩,⟨Z2319,Z6738,Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z7748,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5099 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1518,(R Z5867 u120 120),Z1518,Z1518⟩,⟨(R u49 Z2509 49),Z6970,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3547⟩,⟨⟨Z967,Z5267,Z967,Z967⟩,⟨Z1897,Z6155,Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R Z7158 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z5323,Z1006,Z1006⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6222,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u49 Z2920 49),Z7216,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4753 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1189 24),Z5489,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2150,Z6559,Z2150,Z2150⟩,⟨(R u63 Z3128 63),Z7629,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4858 u72 72),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1395,Z5737,Z1395,Z1395⟩,⟨(R Z2369 u38 38),(R Z6825 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3291 127),Z7827,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5179,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6019,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z7040,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,Z5352,Z1053,Z1053⟩,⟨(R u99 Z2022 99),Z6282,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2981,Z7250,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z346 79),(R Z4777 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1208 24),(R Z5527 u90 90),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2181,Z6644,Z2181,Z2181⟩,⟨(R Z3201 u54 54),(R (R Z7668 u92 92) u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4897 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1470,Z5824,Z1470,Z1470⟩,⟨(R u102 Z2389 102),Z6868,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5208 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,Z6059,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z7106,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4326,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1084,(R Z5405 u120 120),Z1084,Z1084⟩,⟨Z2084,(R Z6430 u108 108),Z2084,Z2084⟩,⟨(R Z3015 u90 90),(R (R Z7338 u92 92) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4798 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1289,(R Z5573 u90 90),Z1289,Z1289⟩,⟨Z2245,Z6699,Z2245,Z2245⟩,⟨(R u63 Z3232 63),Z7705,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,(R Z5074 u90 90),Z714,Z714⟩,⟨Z1504,(R Z5851 u120 120),Z1504,Z1504⟩,⟨Z2454,Z6910,Z2454,Z2454⟩,Z3491⟩,⟨⟨Z922,Z5236,Z922,Z922⟩,⟨(R u36 Z1833 36),Z6103,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2697 u100 100),Z7127,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4502 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R Z2134 u97 97),Z6495,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3071,Z7473,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4822 u72 72) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1305,Z5638,Z1305,Z1305⟩,⟨Z2342,(R Z6752 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3257 127),Z7753,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5108 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1526,(R Z5872 u120 120),Z1526,Z1526⟩,⟨(R u49 Z2515 49),(R (R Z6977 u92 92) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3575⟩,⟨⟨Z972,Z5296,Z972,Z972⟩,⟨(R u102 Z1905 102),Z6166,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7164 u108 108),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4002 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1019 u88 88),(R Z5327 u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6234,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2943 113),Z7226,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z290,(R Z4763 u72 72),Z290,Z290⟩,⟨(R u24 Z1193 24),(R Z5496 u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2154,Z6603,Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R Z7639 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R Z4880 u72 72) u120 120),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1403,Z5741,Z1403,Z1403⟩,⟨Z2375,(R Z6834 u108 108),Z2375,Z2375⟩,⟨(R u127 Z3297 127),Z7839,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5184 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6031,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7050,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1069,Z5366,Z1069,Z1069⟩,⟨(R u36 Z2036 36),Z6306,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2989,Z7274,Z2989,Z2989⟩⟩,⟨⟨(R u24 Z369 24),(R Z4782 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1256,(R Z5537 u90 90),Z1256,Z1256⟩,⟨(R Z2185 u108 108),Z6663,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3209,(R (R Z7673 u92 92) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z689,(R (R Z4901 u72 72) u120 120),Z689,Z689⟩,⟨Z1481,Z5830,Z1481,Z1481⟩,⟨Z2393,Z6878,Z2393,Z2393⟩,Z3395⟩,⟨⟨Z886,Z5218,Z886,Z886⟩,⟨(R (R Z1762 u97 97) u100 100),Z6071,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2633 113),(R Z7111 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,Z5413,Z1093,Z1093⟩,⟨Z2108,Z6440,Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z7380,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4802 u72 72),Z455,Z455⟩,⟨Z1293,(R Z5582 u90 90),Z1293,Z1293⟩,⟨(R u36 Z2253 36),Z6714,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3238 63),Z7715,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,Z5084,Z718,Z718⟩,⟨Z1510,Z5856,Z1510,Z1510⟩,⟨Z2478,Z6916,Z2478,Z2478⟩,Z3498⟩,⟨⟨Z941,Z5247,Z941,Z941⟩,⟨(R u36 Z1837 36),Z6127,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2719 49),Z7133,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4550,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z5441,Z1168,Z1168⟩,⟨Z2138,Z6524,Z2138,Z2138⟩,⟨Z3091,(R Z7574 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4827 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,(R Z5660 u120 120),Z1341,Z1341⟩,⟨Z2347,(R Z6759 u108 108),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R Z7760 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5112 u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1534,Z5955,Z1534,Z1534⟩,⟨(R u113 Z2527 113),Z6985,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3585⟩,⟨⟨(R u24 Z977 24),Z5301,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1923 u97 97),Z6182,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R u118 Z2801 118) u120 120),Z7171,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26313 ok26313)
