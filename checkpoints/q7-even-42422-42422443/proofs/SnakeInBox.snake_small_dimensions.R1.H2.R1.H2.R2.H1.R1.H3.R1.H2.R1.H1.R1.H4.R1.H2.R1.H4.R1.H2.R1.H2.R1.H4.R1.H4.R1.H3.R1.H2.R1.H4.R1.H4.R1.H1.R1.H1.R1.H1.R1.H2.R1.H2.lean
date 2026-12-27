import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s18785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927825091357048856) (lf 57349) (lf 57349)) (node (lf 32439150206995) (lf 127553281785876) (lf 32439150206995) (lf 32439150206995)) (lf 16443580645) (lf 3162443)) (node (node (lf 11476885643) (lf 100059853537332) (lf 11476885643) (lf 11476885643)) (node (lf 7010609527555859234970) (lf 6936804527508742930474) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 131407344877774) (lf 13423108112)) (node (node (lf 12282159239) (lf 138552156323904) (lf 12282159239) (lf 12282159239)) (lf 127007486173319) (lf 1153058410315284664) (lf 13691805760)) (node (node (lf 1564833) (lf 15839256684) (lf 1564833) (lf 1564833)) (lf 16376283284) (lf 17249042680) (lf 7516618768))) (node (node (node (lf 1597587) (lf 9150512885654113337368) (lf 1597587) (lf 1597587)) (node (lf 64325524299827) (lf 103365502009386) (lf 64325524299827) (lf 64325524299827)) (lf 16577781959) (lf 3490145)) (node (node (lf 3154255887) (lf 13422690356) (lf 3154255887) (lf 3154255887)) (node (lf 12685107357) (lf 909830484996472892) (lf 12685107357) (lf 12685107357)) (lf 16577880243) (lf 927848735823216664)) (node (node (lf 101715631349897) (lf 119860190117978) (lf 101715631349897) (lf 101715631349897)) (lf 120410416455883) (lf 16846250171) (lf 981902379597906006)) (node (node (lf 532513) (lf 81372987424776) (lf 532513) (lf 532513)) (lf 5973401625) (lf 3490065) (lf 13691846672))) (node (node (node (lf 4764803079) (lf 8043618171436002656284) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 108863999754296) (lf 65424633159703) (lf 65424633159703)) (lf 7315742763) (lf 3285391)) (node (node (lf 10403094675) (lf 1116992771199598646) (lf 10403094675) (lf 10403094675)) (lf 11806492703664705568800) (lf 2023543) (lf 10939662382)) (node (node (lf 12550627475) (lf 1135026961187209306) (lf 12550627475) (lf 12550627475)) (lf 112713499443340) (lf 139104664527037) (lf 112160386777104)) (node (node (lf 1368201) (lf 8560117987306438590472) (lf 1368201) (lf 1368201)) (lf 8389369885) (lf 3326247) (lf 1117010363385823248))) (node (node (node (lf 13490004103) (lf 1135019266753396764) (lf 13490004103) (lf 13490004103)) (node (lf 66524816023607) (lf 134153572876356) (lf 66524816023607) (lf 66524816023607)) (lf 1639378441600868458) (lf 3506557)) (node (node (lf 86321931657349) (lf 1135017069743407162) (lf 86321931657349) (lf 86321931657349)) (lf 15369576645) (lf 2039929) (lf 1116992774085738550)) (node (node (lf 103914654638229) (lf 12819005460) (lf 103914654638229) (lf 103914654638229)) (lf 1728595) (lf 2023663) (lf 4295344144)) (node (node (lf 1400973) (lf 9395994636) (lf 1400973) (lf 1400973)) (lf 1990887) (lf 3522875) (lf 963853888912785432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163609051160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 828743701471100948) (lf 133603213631667) (lf 133603213631667)) (lf 16443547845) (lf 3162451)) (node (node (lf 1155085) (lf 1116992771199516724) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 6936804531906789441586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584194665) (lf 119859854393360)) (node (node (lf 1253401) (lf 1135043453861691456) (lf 1253401) (lf 1253401)) (lf 8486466157489704943750) (lf 2056315) (lf 13087146048)) (node (node (lf 1237135) (lf 1098983324787834936) (lf 1237135) (lf 1237135)) (lf 48934106587207) (lf 3318163) (lf 109963377033232))) (node (node (node (lf 4630585349) (lf 1116976278525575192) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 127554758180906) (lf 64325255864341) (lf 64325255864341)) (lf 1908841) (lf 3195235)) (node (node (lf 113259295359110) (lf 13691125812) (lf 113259295359110) (lf 113259295359110)) (node (lf 138551150198940) (lf 9003056046445689634876) (lf 138551150198940) (lf 138551150198940)) (lf 9224480056519836713138) (lf 89620399128600)) (node (node (lf 828746454143238280) (lf 113263388786766) (lf 828746454143238280) (lf 828746454143238280)) (lf 129206375243915) (lf 68727329366109) (lf 1135024764781297750)) (node (node (lf 352291) (lf 93467615510536) (lf 352291) (lf 352291)) (lf 51133398278219) (lf 3424537) (lf 13422690320))) (node (node (node (lf 13355786375) (lf 109961632284700) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669491) (lf 127555697705016) (lf 135802102669491) (lf 135802102669491)) (lf 15906726091) (lf 3309941)) (node (node (lf 12013756563) (lf 112162400763958) (lf 12013756563) (lf 12013756563)) (lf 614467) (lf 7986896951) (lf 10939269172)) (node (node (lf 14698373275) (lf 12818907144) (lf 14698373275) (lf 14698373275)) (lf 129756131000460) (lf 1153060609606910140) (lf 83570400100368)) (node (node (lf 1515657) (lf 846751502910849032) (lf 1515657) (lf 1515657)) (lf 761945) (lf 3440943) (lf 702645109048705048))) (node (node (node (lf 13490135177) (lf 9298275991627431346204) (lf 13490135177) (lf 13490135177)) (node (lf 66524279119897) (lf 753752) (lf 66524279119897) (lf 66524279119897)) (lf 16980484331) (lf 3441023)) (node (node (lf 702645114753925252) (lf 927843785336537146) (lf 702645114753925252) (lf 702645114753925252)) (lf 8412634141899923931268) (lf 66527500640313) (lf 102265520652346)) (node (node (lf 846764701413228692) (lf 12819251250) (lf 846764701413228692) (lf 846764701413228692)) (lf 14430134419) (lf 9445859000902036996286) (lf 117653515911184)) (node (node (lf 1548429) (lf 6936804511016068513804) (lf 1548429) (lf 1548429)) (lf 1925315) (lf 3440961) (lf 900819991233216536)))) (node (node (node (node (lf 1335429) (lf 1117002668952191000) (lf 1335429) (lf 1335429)) (node (lf 1089973376620322978) (lf 107763280150566) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7986798631) (lf 3359067)) (node (node (lf 112710479093899) (lf 1135009369000722484) (lf 112710479093899) (lf 112710479093899)) (node (lf 68723839311931) (lf 846777891189915704) (lf 68723839311931) (lf 68723839311931)) (lf 7986896947) (lf 138551552344080)) (node (node (lf 48932092846101) (lf 136353133691000) (lf 48932092846101) (lf 48932092846101)) (lf 127556839325892) (lf 8255135803) (lf 13423108208)) (node (node (lf 2214830105) (lf 134153237332056) (lf 2214830105) (lf 2214830105)) (lf 135804116164807) (lf 3211529) (lf 112162668757008))) (node (node (node (lf 9463472261) (lf 837755296490618908) (lf 9463472261) (lf 9463472261)) (node (lf 11363716799950764785684) (lf 107764085456946) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 16712016103) (lf 3211625)) (node (node (lf 1140957193) (lf 119854284357684) (lf 1140957193) (lf 1140957193)) (lf 516151) (lf 13724918087124272316468) (lf 819744752848519196)) (node (node (lf 3959660571) (lf 119860458553434) (lf 3959660571) (lf 3959660571)) (lf 8634004080183119200394) (lf 114852675792889672658419772) (lf 136350381572208)) (node (node (lf 1466531) (lf 107761266884616) (lf 1466531) (lf 1466531)) (lf 1126021967331868874) (lf 3490077) (lf 117661435084816))) (node (node (node (lf 13356032135) (lf 1134992876326354972) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 12617187388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16846250187) (lf 3449251)) (node (node (lf 1220629) (lf 1116992771199991862) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 16712130775) (lf 138549404860468)) (node (node (lf 51129237020685) (lf 909832137216704520) (lf 51129237020685) (lf 51129237020685)) (lf 1071978770998051014) (lf 14093889000144529899582) (lf 85765396856848)) (node (node (lf 58827831894059) (lf 6789068428839538032652) (lf 58827831894059) (lf 58827831894059)) (lf 942187) (lf 3375413) (lf 702645112269930520))) (node (node (node (lf 2885902347) (lf 7516717102) (lf 2885902347) (lf 2885902347)) (node (lf 136901614297241) (lf 15570108508) (lf 136901614297241) (lf 136901614297241)) (lf 15906676941) (lf 89620398407696)) (node (node (lf 5838659591) (lf 117661166649408) (lf 5838659591) (lf 5838659591)) (lf 12027736550504384708614) (lf 113643749955258445145505848) (lf 981886984287633466)) (node (node (lf 270363) (lf 13289119814) (lf 270363) (lf 270363)) (lf 133605092909203) (lf 8658067521) (lf 138546786975760)) (node (node (lf 129754989936780) (lf 93468420816916) (lf 129754989936780) (lf 129754989936780)) (lf 8929278100447367282850) (lf 3178821) (lf 819738702581776408)))) (node (node (node (node (lf 1335431) (lf 112160387498008) (lf 1335431) (lf 1335431)) (node (lf 33538930286643) (lf 127554489745446) (lf 33538930286643) (lf 33538930286643)) (lf 15638257863) (lf 3318163)) (node (node (lf 13758472325) (lf 136347495432244) (lf 13758472325) (lf 13758472325)) (node (lf 35738221977629) (lf 1062950674377703480) (lf 35738221977629) (lf 35738221977629)) (lf 16846332147) (lf 878301993096364056)) (node (node (lf 84122774184073) (lf 1135020369217814606) (lf 84122774184073) (lf 84122774184073)) (lf 127556839309448) (lf 16980598971) (lf 13691543664)) (node (node (lf 4362346521) (lf 6789032397843495747592) (lf 4362346521) (lf 4362346521)) (lf 1108007568553951382) (lf 3178765) (lf 113254932676624))) (node (node (node (lf 13221601413) (lf 963856087936040988) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 129754318340146) (lf 31339772698647) (lf 31339772698647)) (lf 15638241481) (lf 3195245)) (node (node (lf 5570207763) (lf 109963377115190) (lf 5570207763) (lf 5570207763)) (lf 11806208975238779568160) (lf 16980582645) (lf 112161126055964)) (node (node (lf 10537361555) (lf 138552156323952) (lf 10537361555) (lf 10537361555)) (lf 112713566560397) (lf 139105067245805) (lf 83566373568528)) (node (node (lf 12282290311) (lf 129751499767816) (lf 12282290311) (lf 12282290311)) (lf 9224371956382669815962) (lf 3522847) (lf 963883575726948368))) (node (node (node (lf 1188963496369373188) (lf 1135017067730141212) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737953558581) (lf 13154058308) (lf 35737953558581) (lf 35737953558581)) (lf 1941613) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 102262098100282) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1459221259480481796) (lf 16577781975) (lf 112162401181750)) (node (node (lf 85837127663781805736280076) (lf 1044940126038065160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8781650092016033906830) (lf 2105535) (lf 112160655245328)) (node (node (lf 15771984011) (lf 101164465455116) (lf 15771984011) (lf 15771984011)) (lf 1990885) (lf 3506487) (lf 819738698689445912))) (node (node (node (lf 11476770955) (lf 119854284357678) (lf 11476770955) (lf 11476770955)) (node (lf 33539064487979) (lf 134155988795496) (lf 33539064487979) (lf 33539064487979)) (lf 7584210991) (lf 100066497314832)) (node (node (lf 12282175639) (lf 113263388508224) (lf 12282175639) (lf 12282175639)) (lf 127008023060679) (lf 141303956283577) (lf 1135014320964337722)) (node (node (lf 10551816850932691550222) (lf 1826904) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 16443400341) (lf 1056881) (lf 13690634256)) (node (node (lf 11142328850567594819598) (lf 107762072190996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7852630117) (lf 3293509) (lf 9150422813661565763608))))) (node (node (node (node (node (lf 155653) (lf 83570400428056) (lf 155653) (lf 155653)) (node (lf 92487031301390908245950482) (lf 129752305074196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15638241477) (lf 3195211)) (node (node (lf 13624369291) (lf 109963377033268) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029098) (lf 7453331375972059414570) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 62129856946281) (lf 13691543568)) (node (node (lf 14429642887) (lf 113257214492736) (lf 14429642887) (lf 14429642887)) (lf 8486466157489772093634) (lf 1121531563521933496) (lf 117658683621440)) (node (node (lf 1269911) (lf 16376127604) (lf 1269911) (lf 1269911)) (lf 134154513055892) (lf 3162371) (lf 136347495333904))) (node (node (node (lf 7158066364012550996100) (lf 963853890657894424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412501) (lf 107763548586026) (lf 64324987412501) (lf 64324987412501)) (lf 16577781927) (lf 3514795)) (node (node (lf 5301985295) (lf 138551887888436) (lf 5301985295) (lf 5301985295)) (node (lf 16980091067) (lf 1044938474623008828) (lf 16980091067) (lf 16980091067)) (lf 16846315731) (lf 963859940656201752)) (node (node (lf 6789122479188201341064) (lf 1135026966287581274) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 129206509478091) (lf 16846119099) (lf 117658683834454)) (node (node (lf 10805813401) (lf 6936642379230459625480) (lf 10805813401) (lf 10805813401)) (lf 66526426882073) (lf 3195157) (lf 113263120072720))) (node (node (node (lf 4765048839) (lf 837755300114546716) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 115461069619256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7181262891) (lf 3539313)) (node (node (lf 12013707411) (lf 1135007169977516086) (lf 12013707411) (lf 12013707411)) (lf 1597507) (lf 8121147479) (lf 136352529055790)) (node (node (lf 14698111123) (lf 1135043453861691504) (lf 14698111123) (lf 14698111123)) (lf 1062962225558880396) (lf 1153060609606975724) (lf 927825091356721168)) (node (node (lf 1908903) (lf 8707691939896383438856) (lf 1908903) (lf 1908903)) (lf 1827035) (lf 3162411) (lf 136347495825424))) (node (node (node (lf 10268778629) (lf 927827292662120476) (lf 10268778629) (lf 10268778629)) (node (lf 66524279136281) (lf 13288276038) (lf 66524279136281) (lf 66524279136281)) (lf 1639378441399517284) (lf 3539325)) (node (node (lf 10537345173) (lf 963882482926272570) (lf 10537345173) (lf 10537345173)) (lf 13490495621) (lf 66528306077785) (lf 1116999922186387510)) (node (node (lf 103914386137229) (lf 860285395295158292) (lf 103914386137229) (lf 103914386137229)) (lf 12470512451469747699730) (lf 2023615) (lf 13422149648)) (node (node (lf 1941675) (lf 127552744914956) (lf 1941675) (lf 1941675)) (lf 1892547) (lf 3350935) (lf 83570400329752)))) (node (node (node (node (lf 1106053) (lf 927851484602286104) (lf 1106053) (lf 1106053)) (node (lf 133602945163411) (lf 93469628776486) (lf 133602945163411) (lf 133602945163411)) (lf 1892455) (lf 3424599)) (node (node (lf 1206973497100812292) (lf 102258876825652) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1548349) (lf 8560136024794692288562) (lf 1548349) (lf 1548349)) (lf 13577380161132323242088) (lf 10939662352)) (node (node (lf 48929945346057) (lf 113263389507662) (lf 48929945346057) (lf 48929945346057)) (lf 128106595147973) (lf 8389615731) (lf 136350381572160)) (node (node (lf 1564823) (lf 105015977672764) (lf 1564823) (lf 1564823)) (lf 48934106587159) (lf 3326211) (lf 112162400288784))) (node (node (node (lf 1409392645) (lf 1134990677303492632) (lf 1409392645) (lf 1409392645)) (node (lf 64325524299797) (lf 134151828045866) (lf 64325524299797) (lf 64325524299797)) (lf 1621357445551800420) (lf 3309923)) (node (node (lf 1140973581) (lf 138552156323892) (lf 1140973581) (lf 1140973581)) (node (lf 1564735) (lf 129749620588632) (lf 1564735) (lf 1564735)) (lf 2007157) (lf 1116982327987077144)) (node (node (lf 828750302635278472) (lf 1117005970976735310) (lf 828750302635278472) (lf 828750302635278472)) (lf 129206509461643) (lf 68727329366077) (lf 1135024766928781398)) (node (node (lf 417827) (lf 97865662087176) (lf 417827) (lf 417827)) (lf 12765696388745191374922) (lf 3490073) (lf 136352864600080))) (node (node (node (lf 11208351879) (lf 112160655540252) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 129754720993336) (lf 135801968418983) (lf 135801968418983)) (lf 15906726059) (lf 3252619)) (node (node (lf 14161240211) (lf 1117004869988712502) (lf 14161240211) (lf 14161240211)) (lf 680003) (lf 7986667575) (lf 13691543604)) (node (node (lf 8043618171440365453450) (lf 860280996443275272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1695823) (lf 1139548161054703804) (lf 1116976278524854288)) (node (node (lf 1908921) (lf 1044909887320686600) (lf 1908921) (lf 1908921)) (lf 1585337443753328672) (lf 3162419) (lf 900805697581842456))) (node (node (node (lf 900803497552822404) (lf 102258474123310) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524816023577) (lf 15570108504) (lf 66524816023577) (lf 66524816023577)) (lf 15906726093) (lf 3506559)) (node (node (lf 1237015) (lf 9298140900131284402234) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 113643749955258445950943320) (lf 112162669617210)) (node (node (lf 846764701413228684) (lf 12819300408) (lf 846764701413228684) (lf 846764701413228684)) (lf 16309248211) (lf 8658067577) (lf 119852807602192)) (node (node (lf 1941693) (lf 828739303424589836) (lf 1941693) (lf 1941693)) (lf 1925283) (lf 3506497) (lf 918834389742698520)))) (node (node (node (node (lf 1597573) (lf 1135017067461705752) (lf 1597573) (lf 1597573)) (node (lf 1089971177395601554) (lf 108862791794726) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6912794663) (lf 3391835)) (node (node (lf 13758472331) (lf 13422297140) (lf 13758472331) (lf 13758472331)) (node (lf 33539064504349) (lf 8560136028093227171896) (lf 33539064504349) (lf 33539064504349)) (lf 8255332403) (lf 107212584632344)) (node (node (lf 48932092846089) (lf 138552156946556) (lf 48932092846089) (lf 48932092846089)) (lf 110514207752328) (lf 16980599027) (lf 136352865214584)) (node (node (lf 2214830097) (lf 1099005865245966440) (lf 2214830097) (lf 2214830097)) (lf 118211661586583) (lf 3227913) (lf 1135009369000722448))) (node (node (node (lf 10000343173) (lf 85766202359836) (lf 10000343173) (lf 10000343173)) (node (lf 11363716799950966136852) (lf 11946098738) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 15638257865) (lf 3228009)) (node (node (lf 10035172900632860393480) (lf 136347495825460) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 516143) (lf 13724936101522781798452) (lf 837759151358033948)) (node (node (lf 6107144219) (lf 1117012568046501978) (lf 6107144219) (lf 6107144219)) (lf 8634058123378647646346) (lf 114852675792889672658288700) (lf 138549404860528)) (node (node (lf 1368103) (lf 9127526408) (lf 1368103) (lf 1368103)) (lf 999919527894007962) (lf 3522845) (lf 13691125776))) (node (node (node (lf 7305658333200028598407) (lf 963880281889751068) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651826838) (lf 12617220156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16846250155) (lf 3506553)) (node (node (lf 29139004497941) (lf 109963645550650) (lf 29139004497941) (lf 29139004497941)) (lf 1728707) (lf 16712130743) (lf 138551552344116)) (node (node (lf 51131384569877) (lf 945860934235734024) (lf 51131384569877) (lf 51131384569877)) (lf 999912930287337614) (lf 2105595) (lf 837755296490422288)) (node (node (lf 10994736881380117200906) (lf 666609716570521612) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 106994141370981130044981282) (lf 3424565) (lf 9150287705672744402968))) (node (node (node (lf 5033517067) (lf 13691125806) (lf 5033517067) (lf 5033517067)) (node (lf 16711622809) (lf 15838576732) (lf 16711622809) (lf 16711622809)) (lf 16980484301) (lf 89620666875920)) (node (node (lf 5838921751) (lf 13422690368) (lf 5838921751) (lf 5838921751)) (lf 118211393167559) (lf 136905775554793) (lf 102265521045562)) (node (node (lf 516129) (lf 13557555274) (lf 516129) (lf 516129)) (lf 8929206034056095482002) (lf 8658034801) (lf 100059182432272)) (node (node (lf 25841409253391) (lf 97866467393556) (lf 25841409253391) (lf 25841409253391)) (lf 7315726437) (lf 3195205) (lf 9150404799263056248856)))) (node (node (node (node (lf 1204363) (lf 1117004867975446552) (lf 1204363) (lf 1204363)) (node (lf 31339638579221) (lf 129753513033766) (lf 31339638579221) (lf 31339638579221)) (lf 15638257831) (lf 3375457)) (node (node (lf 13758603405) (lf 138546787123252) (lf 13758603405) (lf 13758603405)) (node (lf 68723839311925) (lf 1098979471933538360) (lf 68723839311925) (lf 68723839311925)) (lf 16443662547) (lf 878304192119652376)) (node (node (lf 101715094462613) (lf 117661166862422) (lf 101715094462613) (lf 101715094462613)) (lf 1663051) (lf 16846315739) (lf 138552156643452)) (node (node (lf 270361) (lf 6936606350433440595976) (lf 270361) (lf 270361)) (lf 1108007568553853078) (lf 3244301) (lf 7516717072))) (node (node (node (lf 13221666949) (lf 85769423585308) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508519) (lf 134152364916786) (lf 65424767508519) (lf 65424767508519)) (lf 16712016073) (lf 3244397)) (node (node (lf 3422773267) (lf 112162400370742) (lf 3422773267) (lf 3422773267)) (lf 11806492703664705601592) (lf 16712114405) (lf 927831143905607708)) (node (node (lf 10537361547) (lf 1117005965339525198) (lf 10537361547) (lf 10537361547)) (lf 130305886871693) (lf 139105067245757) (lf 819738698689216528)) (node (node (lf 15503646887) (lf 134149546344456) (lf 15503646887) (lf 15503646887)) (lf 8389369947) (lf 3162407) (lf 1117005965339246608))) (node (node (node (lf 1188963496839159812) (lf 981896879422521372) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 31339772813337) (lf 13154091076) (lf 31339772813337) (lf 31339772813337)) (lf 68727060930667) (lf 3375485)) (node (node (lf 86321931657363) (lf 1116994970222854202) (lf 86321931657363) (lf 86321931657363)) (lf 1459221259480481796) (lf 16577781943) (lf 963870386754863158)) (node (node (lf 86322065875085) (lf 1062954524547579912) (lf 86322065875085) (lf 86322065875085)) (lf 925775) (lf 2056439) (lf 927827290380009488)) (node (node (lf 129205167022219) (lf 103363488743436) (lf 129205167022219) (lf 129205167022219)) (lf 1876163) (lf 3522871) (lf 83567179104280))) (node (node (node (lf 13624254603) (lf 136347495825454) (lf 13624254603) (lf 13624254603)) (node (lf 32439015923739) (lf 134156257230956) (lf 32439015923739) (lf 32439015923739)) (lf 7449731119) (lf 102265520603152)) (node (node (lf 14429659287) (lf 117661435084864) (lf 14429659287) (lf 14429659287)) (lf 118210990497927) (lf 136905641238713) (lf 13422297123)) (node (node (lf 1319067) (lf 1564764) (lf 1319067) (lf 1319067)) (lf 16443285653) (lf 8657969217) (lf 113254932578320)) (node (node (lf 1466419) (lf 111060607123476) (lf 1466419) (lf 1466419)) (lf 7315693637) (lf 3342661) (lf 9297996766251510611992))))) (node (node (node (node (node (lf 286725) (lf 1116976278525181976) (lf 286725) (lf 286725)) (node (lf 92487031319406406267060242) (lf 134150351650836) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 16443613413) (lf 3293515)) (node (node (lf 13624500363) (lf 112162400288820) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029082) (lf 846770194608521258) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7584211053) (lf 117658683621392)) (node (node (lf 14429905047) (lf 1117005965339246656) (lf 14429905047) (lf 14429905047)) (lf 8486430125394151096454) (lf 1153058410315186360) (lf 119857706909760)) (node (node (lf 1269903) (lf 105015709204536) (lf 1269903) (lf 1269903)) (lf 16376168596) (lf 3187075) (lf 138546787024912))) (node (node (node (lf 872488965) (lf 981868289167409176) (lf 872488965) (lf 872488965)) (node (lf 33538930286613) (lf 11409227818) (lf 33538930286613) (lf 33538930286613)) (lf 15503777959) (lf 3539297)) (node (node (lf 13892706443) (lf 117661435084852) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021021) (lf 1062952873400926268) (lf 139100906021021) (lf 139100906021021)) (lf 16846315699) (lf 963877532842246168)) (node (node (lf 720660063086346376) (lf 136352864600176) (lf 720660063086346376) (lf 720660063086346376)) (lf 113813212455051) (lf 2072701) (lf 1117010366271782998)) (node (node (lf 10805805208) (lf 666607517815701512) (lf 10805805208) (lf 10805805208)) (lf 8120901657) (lf 3293461) (lf 117661166649360))) (node (node (node (lf 9597689991) (lf 9150422815860589019164) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407757334) (lf 12348751928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040960235) (lf 3178869)) (node (node (lf 12013723795) (lf 1117002670965456950) (lf 12013723795) (lf 12013723795)) (lf 565315) (lf 8121147447) (lf 100066497314868)) (node (node (lf 12550627467) (lf 860264503768612872) (lf 12550627467) (lf 12550627467)) (lf 129756131049612) (lf 9445872513900345131196) (lf 963853888912556048)) (node (node (lf 12416508041) (lf 7453331357280361742344) (lf 12416508041) (lf 12416508041)) (lf 1827031) (lf 3309867) (lf 138546787516432))) (node (node (node (lf 110511187370117) (lf 981870488190664732) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737953542169) (lf 13556711498) (lf 35737953542169) (lf 35737953542169)) (lf 1639378441600868452) (lf 3359103)) (node (node (lf 10268876933) (lf 1117004870257147962) (lf 10268876933) (lf 10268876933)) (lf 15369609413) (lf 66528306077753) (lf 1135007172595253302)) (node (node (lf 6936696433977169445004) (lf 12819152934) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 14698602707) (lf 1958111) (lf 13690585104)) (node (node (lf 12684976269) (lf 134149814779916) (lf 12684976269) (lf 12684976269)) (lf 1892515) (lf 3375425) (lf 1116976278525083672)))) (node (node (node (node (lf 1138821) (lf 963880281621315608) (lf 1138821) (lf 1138821)) (node (lf 133603213598867) (lf 101166210285606) (lf 133603213598867) (lf 133603213598867)) (lf 7047274567) (lf 3490135)) (node (node (lf 1206980094170578948) (lf 109963645501492) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35738222026805) (lf 8707709977384637136946) (lf 35738222026805) (lf 35738222026805)) (lf 7852679251) (lf 136350381572112)) (node (node (lf 31337759285257) (lf 117661436018774) (lf 31337759285257) (lf 31337759285257)) (lf 110514274869385) (lf 8389615707) (lf 138549404860480)) (node (node (lf 1564815) (lf 108864469663814) (lf 1564815) (lf 1564815)) (lf 12618104419557713788950) (lf 3350935) (lf 1116992771199516688))) (node (node (node (lf 4630618117) (lf 9298275989428408090648) (lf 4630618117) (lf 4630618117)) (node (lf 11363464596172608782356) (lf 101167015591986) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1621361843598311524) (lf 3342691)) (node (node (lf 1140973577) (lf 113257214492724) (lf 1140973577) (lf 1140973577)) (lf 532543) (lf 68727597867061) (lf 1116999920173121560)) (node (node (lf 828750302635262088) (lf 981902380201885782) (lf 828750302635262088) (lf 828750302635262088)) (lf 8634058124478226456770) (lf 68727329235005) (lf 119859854573658)) (node (node (lf 1368227) (lf 101164197019656) (lf 1368227) (lf 1368227)) (lf 12765696388745191374874) (lf 3375389) (lf 138551887888400))) (node (node (node (lf 13355835527) (lf 85769423683612) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 134152767569976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040943819) (lf 3375481)) (node (node (lf 14161436819) (lf 1135019268498227254) (lf 14161436819) (lf 14161436819)) (lf 1614019) (lf 16712130803) (lf 117660831105076)) (node (node (lf 1286173) (lf 860288693024784392) (lf 1286173) (lf 1286173)) (lf 5302214727) (lf 1153060609204256956) (lf 1134990677302771728)) (node (node (lf 1908873) (lf 1044909887320719368) (lf 1908873) (lf 1908873)) (lf 876645) (lf 3195187) (lf 918820096091324440))) (node (node (node (lf 2885787659) (lf 13422198830) (lf 2885787659) (lf 2885787659)) (node (lf 12416639129) (lf 15838576728) (lf 12416639129) (lf 12416639129)) (lf 139104127590605) (lf 3539327)) (node (node (lf 3691192343) (lf 9298276008120105762874) (lf 3691192343) (lf 3691192343)) (lf 47834057990151) (lf 113643749955258445950943288) (lf 927843788759089210)) (node (node (lf 846763051944411276) (lf 12819333180) (lf 846763051944411276) (lf 846763051944411276)) (lf 14698569875) (lf 8658067569) (lf 7516569616)) (node (node (lf 1941645) (lf 846753701934104588) (lf 1941645) (lf 1941645)) (lf 1990851) (lf 3522881) (lf 7600878297068635340824)))) (node (node (node (node (lf 1138823) (lf 963882480644571160) (lf 1138823) (lf 1138823)) (node (lf 1089973376418857106) (lf 11140792358) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16040927463) (lf 3490139)) (node (node (lf 10537246853) (lf 13690732596) (lf 10537246853) (lf 10537246853)) (node (lf 68723570860085) (lf 8707709980683172020280) (lf 68723570860085) (lf 68723570860085)) (lf 7718199347) (lf 107212584681496)) (node (node (lf 84628054252200188107210772) (lf 981897981886939214) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1044945627757707400) (lf 16980599019) (lf 138551888470140)) (node (node (lf 4362346525) (lf 5460866824533992112136) (lf 4362346525) (lf 4362346525)) (lf 1108007568553951430) (lf 3293449) (lf 13422297104))) (node (node (node (lf 13221568645) (lf 109961632186396) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 11946131506) (lf 1499191) (lf 1499191)) (lf 136904835899593) (lf 3309929)) (node (node (lf 1204243) (lf 138546787516468) (lf 1204243) (lf 1204243)) (lf 1564859) (lf 16712114419) (lf 89620667170844)) (node (node (lf 3959644179) (lf 1135026966556016730) (lf 3959644179) (lf 3959644179)) (lf 8634058124478159274122) (lf 114852675792889672121417788) (lf 138551552344176)) (node (node (lf 56628540203047) (lf 9127559176) (lf 56628540203047) (lf 56628540203047)) (lf 1126021967331868826) (lf 3359007) (lf 136353133035536))) (node (node (node (lf 1122313) (lf 981894680399265820) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 127555966140476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772246187) (lf 3539321)) (node (node (lf 10182728842672787832836) (lf 112162668806202) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 178127595151426) (lf 16577880279) (lf 837769597188259894)) (node (node (lf 51131384569869) (lf 105012487979016) (lf 51131384569869) (lf 51131384569869)) (lf 1071978770998050958) (lf 2105591) (lf 85766202163216)) (node (node (lf 12550758539) (lf 91268860657676) (lf 12550758539) (lf 12550758539)) (lf 1892581) (lf 3359031) (lf 9297861658262689251352))) (node (node (node (lf 9597722763) (lf 113257214492718) (lf 9597722763) (lf 9597722763)) (node (lf 136351858475160) (lf 16375513180) (lf 136351858475160) (lf 136351858475160)) (lf 1135037413930598604) (lf 10939121680)) (node (node (lf 10268893331) (lf 136352864600128) (lf 10268893331) (lf 10268893331)) (lf 127007486189767) (lf 136905775554745) (lf 1116999922454822970)) (node (node (lf 221207) (lf 14094426194) (lf 221207) (lf 221207)) (lf 16443400389) (lf 1056889) (lf 4295393296)) (node (node (lf 61026049810471) (lf 101165002326036) (lf 61026049810471) (lf 61026049810471)) (lf 7852597349) (lf 3227973) (lf 837753097870065688)))) (node (node (node (node (lf 1335435) (lf 1135019266484961304) (lf 1335435) (lf 1335435)) (node (lf 64325255864371) (lf 97867943788586) (lf 64325255864371) (lf 64325255864371)) (lf 16040911047) (lf 3408225)) (node (node (lf 918820095354028164) (lf 13691846708) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 68723839311901) (lf 9003074058645175894072) (lf 68723839311901) (lf 68723839311901)) (lf 16443662515) (lf 89620398735384)) (node (node (lf 88520954912905) (lf 1117010368754810966) (lf 88520954912905) (lf 88520954912905)) (lf 12175328513094792527882) (lf 16846315707) (lf 963883583041880142)) (node (node (lf 4362346513) (lf 630578720796672008) (lf 4362346513) (lf 4362346513)) (lf 9076798001593970114710) (lf 3293453) (lf 136347495432208))) (node (node (node (lf 1006706695) (lf 1134992876326256668) (lf 1006706695) (lf 1006706695)) (node (lf 30239992635415) (lf 103366441533496) (lf 30239992635415) (lf 30239992635415)) (lf 1117020816129425608) (lf 3309933)) (node (node (lf 5570453523) (lf 927841584031465526) (lf 5570453523) (lf 5570453523)) (lf 96718788228421268288241696) (lf 16980549861) (lf 981874339434151964)) (node (node (lf 12550643867) (lf 1135020364117442638) (lf 12550643867) (lf 12550643867)) (lf 130305886822541) (lf 141304224719085) (lf 83567178874896)) (node (node (lf 1035927981061849222) (lf 6936777487219280986120) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6241869853) (lf 3211559) (lf 1135020364117164048))) (node (node (node (lf 10268778631) (lf 112160655933468) (lf 10268778631) (lf 10268778631)) (node (lf 66524279136309) (lf 127556503011396) (lf 66524279136309) (lf 66524279136309)) (lf 68727060930661) (lf 3391869)) (node (node (lf 10268876947) (lf 1135009369000771642) (lf 10268876947) (lf 10268876947)) (lf 1459221259480481796) (lf 16577650871) (lf 981884785264377910)) (node (node (lf 103914386186389) (lf 1098983321566609416) (lf 103914386186389) (lf 103914386186389)) (lf 647185) (lf 2056431) (lf 85769423388688)) (node (node (lf 1053944578863022218) (lf 107761535320076) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1876131) (lf 3359035) (lf 109961363750936))) (node (node (node (lf 11476787339) (lf 138546787516462) (lf 11476787339) (lf 11476787339)) (node (lf 67623924949035) (lf 6936804525309719674918) (lf 67623924949035) (lf 67623924949035)) (lf 16040943823) (lf 10939269136)) (node (node (lf 12282159251) (lf 13691125824) (lf 12282159251) (lf 12282159251)) (lf 127008023109831) (lf 1153058410315284712) (lf 13422321728)) (node (node (lf 1319063) (lf 1826908) (lf 1319063) (lf 1319063)) (lf 16376283332) (lf 1056833) (lf 117653515960336)) (node (node (lf 32439284441139) (lf 9932832788) (lf 32439284441139) (lf 32439284441139)) (lf 7852564549) (lf 3162439) (lf 109961363849240))))) (node (node (node (node (node (lf 155659) (lf 1134990677303099416) (lf 155659) (lf 155659)) (node (lf 102816619585683) (lf 6936804515414115024916) (lf 102816619585683) (lf 102816619585683)) (lf 15906676933) (lf 3342667)) (node (node (lf 7453250302387237781643) (lf 100063074762804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150619963546) (lf 9002857878166480322602) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 70926084186217) (lf 119857706909712)) (node (node (lf 7896026202252887867526) (lf 136347495825472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8486466154191170060422) (lf 1153058410180968632) (lf 10939662400)) (node (node (lf 1564827) (lf 1044940129259290680) (lf 1564827) (lf 1564827)) (lf 1761367) (lf 3219847) (lf 100059853537296))) (node (node (node (lf 1409359877) (lf 9150566928849641881624) (lf 1409359877) (lf 1409359877)) (node (lf 64325524332597) (lf 11409260586) (lf 64325524332597) (lf 64325524332597)) (lf 9076870068535266164902) (lf 3162467)) (node (node (lf 13892706439) (lf 119860458373172) (lf 13892706439) (lf 13892706439)) (node (lf 16980091037) (lf 1098981670956761148) (lf 16980091037) (lf 16980091037)) (lf 16309182643) (lf 981891931351760920)) (node (node (lf 828750302635278484) (lf 138551887888496) (lf 828750302635278484) (lf 828750302635278484)) (lf 129207314784459) (lf 68727732084845) (lf 1117010368419266646)) (node (node (lf 319523) (lf 8559955857719852957704) (lf 319523) (lf 319523)) (lf 1794139) (lf 3326229) (lf 119860189937680))) (node (node (node (lf 10134560903) (lf 9297996768450533867548) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957911) (lf 12348784696) (lf 101717107957911) (lf 101717107957911)) (lf 16846266603) (lf 3277173)) (node (node (lf 14161207443) (lf 963882482657837110) (lf 14161207443) (lf 14161207443)) (lf 581699) (lf 7986896983) (lf 102265520603188)) (node (node (lf 14698111115) (lf 860268901815189512) (lf 14698111115) (lf 14698111115)) (lf 1062962225558880396) (lf 1153060609606975676) (lf 981868287690473488)) (node (node (lf 15637880999) (lf 846751502642413576) (lf 15637880999) (lf 15637880999)) (lf 1827023) (lf 3359023) (lf 6862891440528599253016))) (node (node (node (lf 13490004101) (lf 1134992876326748188) (lf 13490004101) (lf 13490004101)) (node (lf 66524816023605) (lf 14093582418) (lf 66524816023605) (lf 66524816023605)) (lf 139104127639757) (lf 3383707)) (node (node (lf 10537312389) (lf 1135019268766662714) (lf 10537312389) (lf 10537312389)) (lf 13758931077) (lf 66528305946681) (lf 1135014320695902262)) (node (node (lf 720662262378037388) (lf 12819185706) (lf 720662262378037388) (lf 720662262378037388)) (lf 16309215443) (lf 1958079) (lf 113254932529168)) (node (node (lf 15906349227) (lf 6936777489418304241676) (lf 15906349227) (lf 15906349227)) (lf 1990891) (lf 3408193) (lf 819738699360550936)))) (node (node (node (node (lf 1204357) (lf 109961364242456) (lf 1204357) (lf 1204357)) (node (lf 837769598262853778) (lf 103365233573926) (lf 837769598262853778) (lf 837769598262853778)) (lf 7047274535) (lf 3539287)) (node (node (lf 10537246859) (lf 102262098051124) (lf 10537246859) (lf 10537246859)) (node (lf 35738222026781) (lf 846777890921480248) (lf 35738222026781) (lf 35738222026781)) (lf 7852679219) (lf 138549404860432)) (node (node (lf 48929945329673) (lf 13691846768) (lf 48929945329673) (lf 48929945329673)) (lf 128106595131529) (lf 8389615675) (lf 117661167542358)) (node (node (lf 8191210140627507527822) (lf 127556167467096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 12618104419557713690646) (lf 3178761) (lf 102258876825616))) (node (node (node (lf 4630683653) (lf 85769423536156) (lf 4630683653) (lf 4630683653)) (node (lf 11363716799950966136882) (lf 103366038880306) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 136904835915977) (lf 3178857)) (node (node (lf 18143082815497) (lf 117655261069364) (lf 18143082815497) (lf 18143082815497)) (lf 516155) (lf 13724936103172250681444) (lf 89620667072540)) (node (node (lf 1269787) (lf 1117010369023246422) (lf 1269787) (lf 1269787)) (lf 8043708269824413548682) (lf 68726792364093) (lf 1117012567442522202)) (node (node (lf 1400995) (lf 103363220307976) (lf 1400995) (lf 1400995)) (lf 12765696388745191309338) (lf 3391773) (lf 113263388508176))) (node (node (node (lf 13355901063) (lf 1116978477548437532) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 107764756545596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040943787) (lf 3424633)) (node (node (lf 7748434236364146507923) (lf 9150512902146787754038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630403) (lf 16712130791) (lf 10939662388)) (node (node (lf 33537050976269) (lf 891817738707189768) (lf 33537050976269) (lf 33537050976269)) (lf 131405532717255) (lf 974959) (lf 85764994203664)) (node (node (lf 127555698213000) (lf 81373255860236) (lf 127555698213000) (lf 127555698213000)) (lf 876647) (lf 3309875) (lf 7895909108658213191704))) (node (node (node (lf 5033271307) (lf 7516618798) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 16375513176) (lf 16711622839) (lf 16711622839)) (lf 16980484325) (lf 100066497421366)) (node (node (lf 5838675991) (lf 13691846720) (lf 5838675991) (lf 5838675991)) (lf 12027736546106338197510) (lf 113643749955258445950812216) (lf 963872585778118714)) (node (node (lf 846764701413179532) (lf 13154902084) (lf 846764701413179532) (lf 846764701413179532)) (lf 16309182611) (lf 1056893) (lf 136347495284752)) (node (node (lf 15906349197) (lf 91269397528596) (lf 15906349197) (lf 15906349197)) (lf 1990819) (lf 3547567) (lf 7896026202248525037592)))) (node (node (node (node (lf 1204359) (lf 981896879154085912) (lf 1204359) (lf 1204359)) (node (lf 8929061901273685835922) (lf 11140825126) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16577798375) (lf 3539291)) (node (node (lf 112710479093893) (lf 7516717108) (lf 112710479093893) (lf 112710479093893)) (node (lf 68723570860061) (lf 9002857885863061717048) (lf 68723570860061) (lf 68723570860061)) (lf 16577896691) (lf 819744752580083736)) (node (node (lf 84628054252200188107210760) (lf 113263120351310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 127556839325832) (lf 16980599003) (lf 117661435715670)) (node (node (lf 270365) (lf 76974940848136) (lf 270365) (lf 270365)) (lf 999917328870719638) (lf 3326217) (lf 13690732560))) (node (node (node (lf 10000375941) (lf 112160655441948) (lf 10000375941) (lf 10000375941)) (node (lf 31339772796967) (lf 127555295051826) (lf 31339772796967) (lf 31339772796967)) (lf 16712016101) (lf 3342697)) (node (node (lf 3422724115) (lf 837769590544482358) (lf 3422724115) (lf 3422724115)) (lf 1564855) (lf 16980549875) (lf 109964250284060)) (node (node (lf 6107389979) (lf 136353133035632) (lf 6107389979) (lf 6107389979)) (lf 130305886871749) (lf 114852675792886373586534460) (lf 702645106632753168)) (node (node (lf 10847144912192639614982) (lf 127552476479496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1126021967331803290) (lf 3490079) (lf 138552156323856))) (node (node (node (lf 1188959098322862084) (lf 109961632677916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515577) (lf 134153036005436) (lf 1515577) (lf 1515577)) (lf 9224444023324234301610) (lf 3187075)) (node (node (lf 10182836929063844724740) (lf 981886979388473402) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 178125514752004) (lf 16577880247) (lf 100066497396790)) (node (node (lf 85837127663781805736280084) (lf 105012488011784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1071978770998018190) (lf 2105583) (lf 109961631989776)) (node (node (lf 15772115115) (lf 97865930522636) (lf 15772115115) (lf 15772115115)) (lf 1925349) (lf 3424567) (lf 83570400280600))) (node (node (node (lf 10403029131) (lf 117655261069358) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 129757942218856) (lf 1531963) (lf 1531963)) (lf 7584211023) (lf 10939170832)) (node (node (lf 10268893319) (lf 138551887888448) (lf 10268893319) (lf 10268893319)) (lf 113812943986823) (lf 141303956283625) (lf 1135009371618508858)) (node (node (lf 221199) (lf 1564760) (lf 221199) (lf 221199)) (lf 14161584277) (lf 8658034753) (lf 13422198800)) (node (node (lf 11142328850567594852366) (lf 103364025614356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7047258181) (lf 3260741) (lf 918836588765986840)))) (node (node (node (node (lf 1335443) (lf 927825093638864920) (lf 1335443) (lf 1335443)) (node (lf 33538661834773) (lf 101166478721066) (lf 33538661834773) (lf 33538661834773)) (lf 16040911015) (lf 3440993)) (node (node (lf 1171471) (lf 117661166649396) (lf 1171471) (lf 1171471)) (node (lf 68723570810909) (lf 909830484728037436) (lf 68723570810909) (lf 68723570810909)) (lf 16577880275) (lf 109964250251288)) (node (node (lf 101715631349909) (lf 1135024767264325718) (lf 101715631349909) (lf 101715631349909)) (lf 12175328519691862294538) (lf 16846250203) (lf 1117005970372755534)) (node (node (lf 270353) (lf 8559919828922833928200) (lf 270353) (lf 270353)) (lf 8120901719) (lf 3326221) (lf 138546787123216))) (node (node (node (lf 2617319431) (lf 837755296893321244) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258023) (lf 107764488110136) (lf 65424633258023) (lf 65424633258023)) (lf 7315742795) (lf 3342701)) (node (node (lf 10134659219) (lf 100063074844726) (lf 10134659219) (lf 10134659219)) (lf 11806492703664705601568) (lf 1135043461982863588) (lf 89620667564060)) (node (node (lf 14698127515) (lf 1117010363386036310) (lf 14698127515) (lf 14698127515)) (lf 129756131049668) (lf 141304224719037) (lf 109961363521552)) (node (node (lf 1515687) (lf 828737104401334280) (lf 1515687) (lf 1515687)) (lf 68725718605853) (lf 3309863) (lf 117655261069328))) (node (node (node (lf 110511187370119) (lf 1117004868243882012) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737953558553) (lf 129755526299716) (lf 35737953558553) (lf 35737953558553)) (lf 1639371844329750628) (lf 3416479)) (node (node (lf 10537312403) (lf 109963645943866) (lf 10537312403) (lf 10537312403)) (lf 13758963909) (lf 9150697582724241866934) (lf 100066497790006)) (node (node (lf 88521223348365) (lf 12818939916) (lf 88521223348365) (lf 88521223348365)) (lf 925713) (lf 2056383) (lf 1134992876326060048)) (node (node (lf 1548459) (lf 9395961868) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 3506491) (lf 112160387006488))) (node (node (node (lf 13624270987) (lf 837769590141796404) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665754) (lf 9002857875967457067046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911055) (lf 13086752784)) (node (node (lf 14429642899) (lf 136353133035584) (lf 14429642899) (lf 14429642899)) (lf 118211393151111) (lf 9445854497302812360888) (lf 13691543616)) (node (node (lf 1319055) (lf 15570821224) (lf 1319055) (lf 1319055)) (lf 14094467220) (lf 17249050873) (lf 119852807651344)) (node (node (lf 63225610018867) (lf 9932865556) (lf 63225610018867) (lf 63225610018867)) (lf 15906709733) (lf 3211591) (lf 112160387104792))))))
set_option maxRecDepth 524288 in
private def p18785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129c10a46238b52045a105c2b7041516361628adc834f069c2c6461987f218c230ac0290fc9181603986048bdf0acc3164363855a2bea18ec2c515e10bbe16382ee85830ab416041f7856607da0e9c1a903a50bc616382f0848b0ac412241b7834e06da0fcc2b303f10b26164831c840b06ac10242bd855a0af215dc2ad05750ae615682b885970b2c1b145b58bde16d22f6c5ef0bd917862f785e08bb717bc2ed41798c4605e22d8c6230b61178e31186148b43188c2d040098bc600222cfc5e30b3d165e2f185968b3b18642ce45d38ca2174a305c6510c15191e32f865c8c27197c30946278cce189a2c5c6670b15184633386108bbb199c2ee45d58cce1752320c6410c8d166e325859a8b73195c2dc45838cae160a304c6570c11154633685508c5719ac2a846298cd21542313c6650aa10f4e31483d28b73189c1e945b78c560f4a0bcc5b702f116d62dc81788b1716d40bc40098b1600222c1c58300112cbe1a4833284ff0abc13f431f85920c7a592c3c316492c660d08b18933b0ad44ce446587861192586c3c516192c5e0d78b1696230ad45884b058afa2b9257ac44316090cbe168832e95db129c57a4aeb85a22bb256bc2c515ad2b560d88ad495c70abc5714591858e164232cc2cd0cb12b3e1668ace8b830f0c57543c7856a17021acc3c706b10ba616682e887630f0c1d8433585a20cd2196c2d106591fce0d887f286a70f1c1a94351878e0d421abc3c706ad093e15b824e84a70adc1294255856e0952144c2b505110a0e15a828285030ad414041bd835a06f2107c1b1041d084e0d8821286e70b4c1b94307859e0c1a1cec3c507390e6e1e2839a87330f141cc424d856e0932128c2b704a1085e0d88216842306c41084215836208520eec1af03b90c261678308860b0b3c1824303859e0c0a198c2d106610cce1688332872b0f141ca4397878a0e5a1dcc3c307710ed61e183b487670f0c1d943b787860eda591c27116452b4e1e28ad282df06c40b74adb856e2b6a596c401097d16a632885a89657038c0924aff95fe0b72594c3e1097d1836311860c8baf19442eb4b27816e0b6a592c14708c92c8e15b84d301f2094258cc57d07952ae60a28ab8934b03ec58d45b38bde16ca4d1c1a11631267628c828293370adc07c824c8c9f19443274995933626740a98155132926764d2814f1339266e4d1899b02a22722590c5cb0be12c7e2aa855b0a850b6e162802f01ae2bfc16d4b1d8276023c0b24b1b878a136417c839a963315f41e58ae7057d2c5e168845507e10a1615a8284962b05ec0c1812288472c4c0d1818302d1107e211841f0ad1080e0d582029627068c0914b118a320a12472c8ff10be0a3c47245958c6a18642ca462d814207e22c6c411092208fc1e981b70b1a18b2143c2b5050d226615a8519050d22261fb842c910306a403681d28fcb0fdc16d47db888206a40368ae103a62b242cc47d98fce1f643ed888104d622223edc25f04c622623ecc7e70fca1f6413087da961f156c2a98504926324c41dd8938961b03ec1cc4b0b856a126424e82888c0b0b24221860516090b6601682d8961305ec0c18124960f0ad424c849d05052c160d4807303a52c0e24d837e8b0b0fec22082c5035201b401685848bf318642fc4b0182f6060c09545a58c32169257fc5fb0b4f178c2d34afd88f20acc05081f695f715c415e4af9858a0b661fd82d895c301b45704af78a2615fc2b445cb8cae172a096ca5f07f22982094c12902fa04b257ac0cd06e5090e158824295e7141c2f94ae5855a2b92578c02905b1082e0118ac104160942197c07b065d171e1af835b0f5d16be33385c68a2b197c2d745138a2a144c1f84aef889a1202576c07b06652bae28d836b07692ba6153854a95cf17ac310c6230c412b960d082c095c7144409b827e8cb300ec174416f894e0334109416d82da05ec0b745918826010c17845078cb21642281c5070aaa140a570c0250162022a16ac2c505a90b7616282dc95bf110422f4add85b2118c31dc5f50b87192c31d44b38a5612ca2c2c1d30b8616142f882dc95b71374082825095b3047408c818e95af0ff401782dc95ab1294291821495a7137408283988c37065c0bc83cb0b6a199c30d4ad189e613dc2b44acf80720ba22d5c5ab0c46194a232c5170769118623283cd08c12b36566811f01d12b362dd818f023603a2317c43f08c517062908282800b0fc424084990ad1000e00280030b8116ee06080bf031d1536216862f0b75152e2a585530a992af60d88abc8b83123c1014355878e0d522c6c58d0b81180632b86008bfb16142fe4acb8bfa18be32b862e9593195c2e146318a52118a2ffc5cd0c050bbe20682ee8b0f161c31845cd8b0e17fa2dec5bd0cb21732302c31d0b8a16262c48604958f195c2dd4ac5881e10b2561c0ff0206008a560c10101fa008a55fc0f701ea008a460c517027e0ed215fc2ad057d1fce06182128fcf1fcc460826904ba1f9a460c7f31182096c40247f384ce096413287f2957b030c24e8212957705f40c1816a956f206c1d0892e956b05fc0c2816a95672acc55a8ab714ad2ae62ac855303aa0a1a559cab3044e086451d4ab7843a28ba55aca3d156729341108a2c95630d7c3d04aaf84da03e409442d7858a0b5a556caad155e00944e74aaf93422ab6013802b132d) (ReplayFast.packedGroup 6 0x6ac1c68972835700a42068041058e06ac21f82dd0be217ec2f985fd0b72165c1c3438d8052103402082c703560aac3d7896708821f3c31a85b7085610b424a8493092215cc241862b0c1a0b742f885fb0bfa165c178838d00b11f3e2fc831c8f5f0ad423bc455010a07721c3c58705de0bc424a849309220164215842d08ee0e342b9860d0c55071e0e382e112ca071c2018409070e25da1e9c3d308590e1e4c785590ac613f40c5839b121a0e7c48841c792ca263c0c58563038e1ebc1cd8955070e196456782e9006a253c4a387cf12890e1e4aa8965070e01a44ae438792ca25542b1898f03161ebc1cd81c7118e1384065c38701962052463c563131e062c1cd8559118e07142828ab6918f06fc4ac8559056e158c282894d09d2231a4aac1c312c91ebe0e387af12c9254e2d280d89197110c16447af838225520e3c9650f5e071a463c81b118e232a497c02712c11ebe02a898f0316159c0c6855903020adc2b18357125e196456782e9024a002c00681bd07be106c198895f12e606fc28283870f5e2632497c05512a50e1e1c3839f156d231e12f826311fd1ebe058834d0f5d071e02a8965131e062c0c082b70ac60e6c47d88c712ae106c0e381bd0256002c40a82e904be10ec4c283a5125d255e2b18965131e062c1cd82b7118e23ec02a895d102a255c12f81bf1309255e4b2805512ba255c2b18965131e062c1cd8815056a156415b83a5125e13f425a821092bb263c0c58181024a0c5c32c49578ac625944c7818b07362054087856312ca263c0c5839b102a0adc46382b511c615641d2892f09fa0dec45281fd12c5254e4c781c3062d1f063e083a10e951f3e3e78111037e25323e7c08912ae25644aa8181031604942ac81870ac61f3c4a9837502ce257427e89908f9f06040c3838902ce1f3a051c0a302f1264627187d292af05444ab498f856e262621280510379261e4c38989132213944c7498989d2139c4c94987930a261c271898895d711245754bd9802a02725ebc0b100ad2f560248306842f0ad415b80cd094e085a5e9c44908e92f4601a82e8979f0cf41744bcd893a0842440c28f112120f6036808c906711044404831906620c4148883c9797138413a4bc9881a01041784bc786f614025e2c40d11112f0e2fc82dc9783106418342cb892a02f41654bbf8ab2158c282488391061f7412f8892977b15642b18500871b0e8c1c64bbb85360d8a157c2af0a1e189a5cdc17f030a2e6a469c8d311260a4444648d3852a0a6c4694bb9852203cc26581fd04b2090c1b185d50bc9245e48b835f0f470d6c3d149178f520d7448b44a1894a12825dbc0fb02492ed601f802900b22bcc16b4bb38292148c1da4bb18afe12e42804b5d8262143c13f438d81de130c1c649d382a605544e9491d820a0e7208bc19b022d20365ae891d074a20325aec39f0742204249dc4c309dd032e1d28ab6818f032c063818e8f870d941ca465b83320a6c2b882650579185e15a813d031d184609e82868bc3025c1738348875f14342be8137075e185c30885ed0bc2196c15d8ae3043a14ca09ccb5d0272008a3ddc7bb0f860d7449d47bb86be0d6c3dd4b37814a2cda5c8c0f317212ebe0b085ba975b2e5c5594b85970a0b725bcc2a516f12bc60d08af0969f14445a74b47968e1ed25d5c13d16212d1e1af89368f1b09643c64add833a2bf42bd85af0bca0b0228bc2df0a2e0c843c18add07620cfc0c2836b08ce2d1c1a94ba981ba03940114ba786ca0e625d2c405097d2e8e01f81b69743034c0c881568bbf177c0ab4b9f806601aa5cec24d09ae085209cc13901be059a5cdc09b02c92e660fe827e8bb703cc2ed4b978186083a5cac1050735176e15784cb03fa154612185db0aa12e4e16982d107652e4626582428ccf199c095812901ca2afa333c05d00c62afc3334b8f802e03a25c6c3210aa6155c1db818506a9177e2d885de971706141db43d38b0e0f4a5c4c08b170f167c2fd4b85885a2db62c385f2967714840eb828691670ad45b646698cd20f2a3c1c51716750eb63c1835f11650e2e2f181330a1a05e41c583ac97070dec2a54b7d83aa2df25c0c2bf16ff05642d885ea96fb081c0114b7b827204ec0114b79827a22625bbc13901be05a25bac37b068d2dce2aa855b0a912dc62cf863e96df13542b44b6d8a3a0a14250c4a10ad12dae290828696d30d941da855b07312d9e098828f02b12d1614e8b448a6b0afc29a8b658c8e179a06dc0e101b6008a5b1c2df06312d86071812896bf04fc59d4b5d812e039c0b346398b0e18e2091c18902452d6e560825296b3148c1dc4b5781f209425aac03701392d4e28e8141041a0a222d9c5b30cc52d4616f837c969f04dc1d74b4d85be0d0a5a5c17f031204925a4c0f904a52d1e17a83f08b43168415f4b458ae20afa5a1c41906a12d062128306967f0b7c3f24b3d82660efc28683ae96770c841db4b398346038c0b34b37864a021a59ac3210292148c1db4b3385e60d5c598c56107352cae2bd82be95f70b7c1a445a18b4217aa578c57d057d2b7623684bd0a851f960f581e90691190e2f686428cdb001c046466b831204aa334c6470c39199e011866581ba049a32fc045008e063a32ec1790c55195e0d18b2a8ca30bcc1cd464b820a1374569836704aa033410a46318ade0f041e5462d819a)) (q (ReplayFast.packedGroup 6 0x243a4aec9fd043e28ca4abc4a104291a961de83ca8d471a8c35283f0928b0e7c4a2472587421c9241cc28d051e20e24aac47d07e1254e2ab855d0a8525362bf84fc8f7f04cc4a647b98f720d6c3df494f832e055a4a6c19702b1251e0ca8b66928b15d449d494189360dca2d1c49d097d141e28385a28fc30e7c1d287e0923b101c01c8bce918f01ec19a4867918e219a475c3c912f11d6e3ad835b0eb922265b6888891d30b141a6863b05b1235e00d80e8811717ec2cf808a918f0ef44a048c3818603a2448cb6d05b9210642082dc911b06842be82c115ce2c6242fc3bd10bd21fe061821490d7055404648418bf6167c04647cf806201aa3e0c4eb0c9e18a23d7c837077a229a22ac08508aa0cd2324c0c30c8b127410a463d84a608422cdc1c104a5164e2cd85928c5f06842be850d07760a6c5dd862b96ca14ca30cc2d315d91856224832c8a6f15bc29b46038a46052414345ff853a0a5c3fa45358ae2143429a45cf80a22d022e5c26d04a516de5b6842a89f70fdc0a644b1874a1f0224ac1eb135d123e4d582231341123613b883286631124198445f88aa0cca21fc43f0912117a1d3c40f17450b6e206842c83df137448e40d986060c24024831881af07540a28280816f06545c040b5821e016203cc5ed0ca9000e05a896912de257c001896b01ae01e44b0896d043e02dc4b782c500020ad415b80d912ce09e4435887f036a072c0e4849112fe252430a82db0be604242c3827509c210b206cc96d043e02dc06c4079816a25bc4af800301ae25b44b589690abe156415b83a703de0a5413c81fd051a259c46180790a9107be4b682211306157c15a8559030e0de44ba83b512f612340718495091e15240f788d70532210224ac2b505360a7c41f448f91d60ef4423448d92de000415b827509c213ec248897f081e06ae0d58888874f0ad406b896d016a25a44b7895f000625ac0f0896704f2072c0e4831911190cee32a85ed0581080e2bb82c081b301e44c083fb01b107be1d3833b12f60ea44b940d783d2257a001c969000208dc4af800307f62604101807912ce035c13c81ef12d9035e15a82b710fd000e4b480d712be000c101c2190919000e4b082570ab2158c00180bd12ea0de44c189770a02139c1d6400392c2000411b85cf000208dc2db82030006260a101c37912ea12541018b2105a9000e0008237091e000c2e58645096213940e6897e8b9f17fc4ba849504062f0c2e745ff800208dc1bc8983091e080c2e586450962139c4bb40d792d202dc017821b0bfe2bfc06b45ff822225da05ac603016a257a06cc02f05ba17ec2d380d8891b07a44b640b5842e25bc15a82b7041e2e5c10880b5003625841f3849d03ba260c4b3848d03de17fc4bd8529130117fe0f78981088217fc31e8462891b260c4ba896f12c225b430c848d03da260230cc55f0ab207b42a2448d805e0ad4115852b091a224444d8649051e254a301c60307fa25ba301c2b5056e2f344c140d981b2054c4bd45ff8bf22b5a2e6c3e107b210f2259c3ff0879123624684b28927003c00b806a8897003c00d809c86770cec5754079856a112c03c434d88821862178c06f07520c7a155c4890855079602b859508550536274842c800325940e0800109262524012895e80030bc41558493000225540a68965131e0ad42b3818d12fe25c42db896f0bfe0ce44b3835712e60794244834d013625b44748903051e218a155c493029a2594155862b038216da155c49312ca257c01282aa8927053424985cd0c0618ae4b7833d1301180e2e6849312aa05344b2898f12fe25c44b7833912e610fc301460d881a10aa2e6c5cd12be26044aa897f12ca263c4b8860d12ce1104301460d92aa25fc1f987af12e601bc4bd81df12da0554297808d16e218ba301c3f3081a1224215863908bd17362e681e312cd17362498955029a25944c7897f12e225bc4af833700da25cc1a684430592180c2e682ef00820aaa2ffc339067a25cc4c0843f069a01cc17785ff059116e62e2859d1079124e4aa897f07ee25944c782dd0be6161c0df897112d6124c5e2414d92ca070c0a645b78052252227fc8b904c623d205cc0b7017225a410b8974838f00a416e8af300ad05360e3814d092325fc1fb896e829b071c0a68964870f0f7c23a42f1838225920d5c6350bf20b520a6c1ab029a15642b18491070e13fc282896f031606040e282f1024913fe0d5814d12de12444c784ff038a0bc44a4896112ee0c5408787dc89ff06ac0a68491177e0e1e15b83870fb209d44b54387829a0eb44b7897f070e25a40848b2712c20bc44b5849389d225da248c97f130612441d684e312ed12462ac8563037e13fa1c6c3e7097d05364b78387131e0adc4b88969092225ac0e28949005201042498983091e088c110896112da053429282dd0bf617dc2cb864100b212bc0f3c1091795053615a82a9029a058c0f3895f071a259a249c38712d212444b582f112c2087c0f5896c85e325dc4c78971038a2524020802912fe103416e85f106f217f44ba838905e1124615a821d043608644c1896112da1504154814d02c6079c4af8967005a0e3616e8b87107906ae0d58969070f0ad415b82c78422083c1f08017037906ae0d5897e80f301e40ee408b80da022a0d5c1ab055707044a441ab931e25c4155896f1302) (ReplayFast.packedGroup 6 0x1e42764c6b88fe0bf41ab4c538aae15546294c698286008a193c32708ce0cfa633c397072a06242b083569897312c1f84c6585ea11fc1ab4b8b86a20d4c2ae8b8a96b305245ac4c638a36147c1f84c61882a10f420c83568893111c22483b098bf00e404e41d385e60c4a09ac07b004501c6564807103a604d42c1490b804a015a3d0c7a106ba242a22fc2b709a615a2042c08508bd317626c839a89ab27e41118a3089471284108449f8946127c2b4439d89aa15a4251839c8c3b126424b85688c1b146c30e42ef8bd2182c1c7835d0c1a2b2c1774c5b899e13341f84c2d88d230b2278c4c3074613c262cc2711691315e26884fc98ab1344629c2f30ca206241ab438f81de0e8c1c7442f885e314a19dc57504ce0cec4a24c53886a144a628c57f0a85313e1358b04989b273c11189d6970b2e1450e4c4b803a0cca624c4210ad12b9e573843c8b43234c2d04c479612059a4a0c38512820dfa470c19d057d168647b828d11c102ce0ce85a10165311662083509887106421e4c41860e01341aa465b853615c4315865a987f12e42a54c39837e09525fec4b912992f8622c8c3897b713545fe4bab84c62f8257fc02915fd2c3626a8b0c926713745ed42a5854a2eaa42fc921077a215a045c08b05b91c9642f89328d5730fc39286aa987f0e941cf86a2820b04145694c3d85e62baa592c7ff074223ea405c80b101d232e03988ca86632c941984a13807e01045094c3b85ee0c4a61bc3fb07ee29da619c28f186d244661989108fdb09843f6410d93fa04345224aef869e2bba02dc31d0052016a61cc3fb025930de09880b6917b098c45e4c0f8ac210741828c0e986b15ec160464387362032245c57b0916190c5954c33874a2022476c2cf059a0c52434c0cd070521164348291053a2112434c869051e23b25fbcb0d17ed1e7e3c7879e8acb060c0c48087157d02062b38565089e0774040807d031d30c655b817504fd235614a88d489df01e4277493b8f3e0a7c3ba4043808606da46cc29b11b11e3e49d8755052e1e3a08ac269074a0452428c293052a21423a9c299051a1d4a49dc291053a1d4a2b5c4ad0ad606741338bbb00f224ea617c44508e9236614a88d8985b11bc1f84c25984a1ff25e2cbc50f3b30b43ce82690e7930b613282670e952f161d6877504d61ce23c6c78d178a1e723c6c78d04ce09843b9478d8f1a0eb2615c35f11f930a6614829b053a1d42614c75f05321e1217fc2ff00a52fae2b08beb12a912c608484b0984f0bdc0294bd980162f62612c2691125308e220858c982f19143168382838b09440e282548103020460b493f927e0e941cf8822984310741844c1f958e0e9a51cca03044628e2426c49d0425210e421889711b20a4c4264c1d86d20e6260dc1a1032e066c3e44c19853e242260bc44f03b93056575880c9827100420a4c11880610525cacb95112d303e20e8302981b006400a800b03722b040294c0b8f920a7c403420b92ca082a5f6cbf517d9211e14682990536211a3eec26b04ce1f72389c713073e1c3a47cc8fd06b623e2604c3fb038d301e14c829b10d12dfe0ca829916fe0af2421c84310760a3c447484385320a3442140778ace15742b28557180d01d603b8075031d2e460fe8b90980f107c0de4c0585a60b341be4c0397e60df2082c10517e60952585cb0b097d1c160d781b10e0a2bcc37448a78776229a30dc3bd0266186a405c35b1015036606c8310857b065414c82bc89030f841f38480980309941d64bff897e2aca08ac56f01a60f0408a4bfd86ce0e625fdc4c3055d2f2e0c18464964f0b7c1c2461d86d60c841d84515806e03a20c8c1ad0362093a08ac1910796187c30e85a90a2a2f2c08a45df964e0a5c09885de882b105421e4beb85e62faa4aac47f12a92fe62ab8561087613f25fbcbf507e10c161cc839502060c125fac2d3059e0e525f9c1b105a6129c1f8403d807a015a5f8c22b14dd2fbe1118a3297db2b0c1cd4b0d86ce2c325f5c367072916ce0cb875482af143409985330b66055a334c10504a914de334853697d3155c2b084fc946f280451b8a7897cf191c29b4be580920d4a51bc223146d2f8e0c1825497c303b455b438f89860e3a5efc3a511e92f76262826309e12a6e297852b1535149e293862697b704141294bcf854a15221b1c29d06c5184e30985e6979705d40ab493f90520e8449f48ad915a0d743c04bc58f0e09743ba4bc397860eb444382630fc52f0e5e1826904ba1fc25e1c8d104b620a25cac80304d2241a5c2c22313e12e0601a806a95e70524144405b95e6016a247c48f1375240e1ae890295f30e9449244ef8ad612b4277463b8c762be25a2c00d16892db601389b096cf16ec0744b65807e071a5aecaf306392d1600a806a8b6f16dc16e4b4187ee2e121d7c29b075d082e1f6820a8b1b0fec2c642ab87e60aaa4c2c41513091a960cb86a48f7f0ef43df44fb881e13ea21fc3f3087d028e15980a292cb04044b245cb81f2172a593c29716b923060ca8b4485b30b1416c43c387862302590c3f706392bfe1fe82dc95db0c94052835295d713745ca4ae7882a105c2b44ad788062b3a55bc4c50485264e1b28992922b1e9c1ae8914932704fc1da4991845226ea4c7c18302fa059a4c6c44d0669261622283ff07e125e6026818e92cb06e4129496386be))) (q (q (ReplayFast.packedGroup 6 0x19dc36286cf014211e40bc81f9047a08e4544458d8cb6133c2b881b1035a19a4165858d156619dc36286cf0d5e238423c83ed0bca090415786c6899f0a6c267458d8cb606c40d6866905960acc2c686af0ce61ac431580a1033a09642f58179151208f453e458d895615c40d881ad0cd206bc1f68af10bca179c2ee86470cc214c422c81f10136163413f86cb03fa1b62330c5090a1a143c4c986f08cb719f41af8706848317942d785eb056602840ce85ef048205e2315c57111c2230433944438dca18ac22186b08c571ac436a82ed02921b72314c09b0dfd18260d881fd145d176612c8b6e8b8b0fbc0d883dd17fd133e26783ed05360a74357442f836206b421745ad8342066c34e458d8d66026c3754589836206b40d782830502156c5f1458381d609322b7c4b90a0514ce26082ae84fb09f411e823f0cb9144616f8310899f1b2436882910d8d110e33185ed11810bb61df82ec885f09bc16443ed836206bc15082c287d311cc04d8c8285971b041af86748293052416543e392560d6c49b43db802612e42ad842f12990f3603d8b548797133c213438b8ae218ac15d42d385362182168c1df05110b3e014858c859b0a5c44d42cb836206bc2918288854b007c00886cb0e021c5c375871b17721b62138c55d0a8d090e269825283df15bc1e5415780521c2209fc55b0a8d028e2ba86a480e70a9c010c1ed02d9004e0398021059a004c169813f19620dfc074813f196632dc09f8cb119660b3c16981ef07da008410982a50fb20b3c169813f072e2fd4658856105a206241ac85c50ab60ec407584c1196607bc0ab86ad0dc61cbc1d686f5033604dc0fe8243014617620abc2cf05a604fc1cb8bf519621584168818906b217142ad83b101d613040f783a50aea1a6435386950d360ac428881fd156e175c2218628827f04fc1c582cb027e055c2c186b682af055c138867f053232bc3694157879a0b4c166837d09560dfc0688157195e1cd41af869082af0ef40cb856f02ad0f3660283cd097204fc16682d306fe0f8c1ed83c10b110f8e396835f0d110f6e06884ab05a20b4c5ac8b930762192409785091646253c2d685b10bba198429986d30df22e64373438b87161c4a165c13f059a0b4c071837e827f0b34167865b027e182421d8310827f0b4c166837d09560fb41ed83e907c61a8c1d28727196a12e409f872b0d9a1c841dd82ca8cb71c3c1d0869e87170b34167838a8c130e7c1d086ac8b8b1c7435040b7853a02da2ccc183024d162638a858380d223b223dc27318bd110e23d8692879b15f433f42cb859619fa1c5c06906250c7e156838b05e317ac46040a381461b0a176c50d0ae214ca165c3ed07b60fa41f186a30e421cac286865a8593134c12742c3827a0a0213cc881108d09c614e867e817b09c4109407380e6289405e827914a20b4c53382d114ca0b3452c82c313be0b244358a68859316642cf86010bf60b741e682f114d10b0e03981e1144909e61668a59005a07844ef40bd80e6077c5124073859e298c1698a6705a229941668a5907da008416181a900e6110c18f85c515ea09dc10a8a3304f229442c480bd05ae17c430086090b060b2417682ca8b130b3452c802d03d2277a18fc2d114ca110c03982d314ce162418f83a914d11c265ae80588827156c2a985008087104c021467f8cfe0d7c384471d874a0e8438f8cb30e3923b621d88ec996f0fb41ed82cd05a612fc1be4cb580420b3400982d301d20dfa659c4d117e932c616782d301f60e5a657c4b9180932b60c1817d02d104fe09f8b929957191431680c908c9185e0d1861691030a7441848479062211c4404ca99952281411089f29953087c1158a3a97cf108426e8bd489ab1354530436387820d8c14e8be70bcd098e22284470ad1045e1d280ed04c6045a08ac29f0229041626e8104994f11c423583f0994b154c2544c9f8afe14121c6c3d707191fc63f88c9f04be096c44b4c1d89a23072651c5610aae141264ac0a5192930de61b8a5f07e62972650ca6b09ca29ba3fac807052a1fd264fc7e304b2200a46ec29f11b91fc644387f104ca22fa64ec30907be0cd264dc39f11f5326616782f901fe0e641b883f08b6f0fdc20785b6992f29242718a4c992b0cac1aa481f86ba207a649c62d15b5324607d8c8f89a20e6262bcc7918ad19a626e86689113222459045b98b7220ca0a6c40f0299316621281bf15b606f2581c4d318b120fe58184be906320c44238851107d21ae037886a991b0ffc23a4b6f83fa2a221e2c3c516dd322e1ec84748287050c1b683b2928f02244a34c898302062c09240b78ae204cc1df80b6845f0a5411747018e021bfc011481b9912300440d4c8984ce09ac3ef4c878ffe22ec12d8894990b10c421b83f0990706bc0f84c8187d60f7423a4c7f87be0f5c21e4c7d89a6094262fc069025116a6207842a89e30ad415b820e85df0e942f4864f0c1616a4135835f0aea0e3c07784f1128a045c1fa804105dd118e2208462970f2e1c16b4b8997120c725e4c389179114de2b785369863101c5e945d58672317a117c25d03fa143c25685d50ba208ba2eac5d50bba30c263dc4d1072931e625d84b507e10c0e20c830298d3051c6344135806204d263bc365076531d60e4831898e7101423a4c7185e6319a637c321067d1946268865098db) (ReplayFast.packedGroup 6 0x21841dd885a8bab0ef41e089348b8b229c45545bd89722c7a2d6c09b02d916362ff87c705221f22236c46708da0faa2c5c0a5014e09fa2c4c16f16b1122e23c848a8b0707a41a24579836206b4136899a8ad7068c59c80e30b3105c60b88019167e1c441af8680885b161c0db8235085a079c02c4565847604922a7c04f12f114ce1b5837c8a63068c58a81648a2f295c1118a2e8a27029c011427d971a09f21b2c36517962e9a284c40300720ce418582e889e30a9c0b640b5804e02d220ec41d189113be1b7849d019d133e13384ef1775004e0098ca68997004c61644c78026315a221c013190910be0098c78826b004c09a44118026312a1f8c01318c50fbe0098c6887db004c5bd43eb8026316a1f4c01316b50ebe009856485db004c5be42cb80262faa157c01318190a9600989548527004c4c240db8026036a13fc013175104e6009813884fb004c28b427b8026199a122c01315ed09060098512800b004c002423d80262b0211dc013157d08e60098ac28047004c011422f80260fc2105c7e10759081662689e483eb0fbc1ee83eb07ca1aaa0f9c2a101d1074614e82ec834f014462c413187de04c20ccc07b0ba905d619b8c30829311f464a4137818613c2098c4d7041504be1dd83ae81e30a3442840eb814e309a00cc0190d0600641af8718803303ac1f4801881d703c435a80eb036206bc00c899d0dd20a4c36440f181d606c40d78019133a03c4359828d0d5d03c60d881af00322674075828f05321b1a075c0eb01e21b7c1af867881e303c40ba8149026206c451782cb03e607d4159827b025e09f2098c1a1032e1ad2097c57d0af21c1a075c1b1035e00644ce80eb025e066409886b30ce604dc1ae86bd0f061aea098c12f036206bc00c899d026204cc33d86f106ba1e0c3764199836206bc00c899d0dd604c435c40eb8596052407581f302eb06b450740eb803203ac23981718e320d7c34140eb885e06c40d6866900320b2c1598b730a96095412785cb095603ac12b85ad0b1617943268af10e062514385414981e2196c0a4867306be1afa0a4c28f029103c60d881af003226740784149835e288205dc2df18dd006600c873306be1a3a00cc0190cb602ec0ca819d033219cc33883ed04da09cc33d86790cee08bc34640bb836206bc05d85090a1e0a0c078c6f306be19ea05dc65b0ae2006412b82c10bca072c16582b307de0f7405d826d04e6133c25f80f102ea05c40a4868c82eb0b2c0d681af08f21cc436784ad150e07d453f41718bca15c416582b306be1cc40a4c4c50c4d03c62f386470ae21b7c37086c5095a14c42448aa88177196c2b8801904ae0b042f280bb02920d7c35480f10dbd052616581b1035a1a2c33c84790cd2162421786850cf62fec34640bb8cb615c400c8257058202ec2f5817102ea19c42f585b10cb6133c33b86090cf605241f686870ce60efc5d041758582179416582b30482189a0b8c2cb056611e434586a9014203b40bc40bb8bd2175c32d801904ae0b2c0d881af02ea04bc14080bb0a9e11e4379868b0d520a4407886df048a07d451040f1836206b4334842f0e461cc436783a30ad502ee0bb85e50b5e196c2b880190396072416582b303f207dc313841101e205c426584c7099e06c44d78a2f174616f413d80bb040905c62f285af02ee0b2c0fb81b1035e04bc14086850dde05c439140f18bca16bc0bb82cb03ee06c40d7812f0502069c078867a834f06c40d686690bca16bc0bb82cb03f20acc2b88627035e04bc140835f0dbe1bcc11f8291145d05c6148827b137a2a2c058848913ce07b454640f1852209ec517401985960acc0d881ad047a176400c867d0e0e1b2438180a108f215b42e282c90dae132c07980f102e2067c32e41718a121434287870481e315b41658479036206bc09782810dd2143c09885db0d6a096c3148b390d3900662ec82cb036206b40d78571099e006433b86cf033a238423c85eb0bca16bc078812f04760a0412785330d8d03c6165867701420acc0d881ad0472160c0bc40198bb2133c11e81b1035a2acc2e284ab059200642c6857105960acc33c866f0dbe1b6c050819d11c211e42f585e50bce05e42d7864701e22bf42f7817108860fb436a41718bba11e4287827f055e0744298845d034d00660d681b10b8a0b2455984ab0bb2133c2b8823d003200740d78171025e0afc14085e70c8e163436a850f026214c4358845903e2026c15245d9847a0b2c15981b1035a06bc38686d10e661a3c39485c50142067416486e504b203cc61a85e90bd6175c0bc8b91025e0a0437b423d836206b40d786690cb608f409782810c561b4437286f7051a1762315c1b1035e06b4334865b047a04bc1408171059615c426782bf0bca16bc11d85c50b1a19e436a86df15fa09ec09b8a890dba09941b28c910d2d163612c8a3c847716bc0d881af025e0a0416582b30cee1b1436786c715fa11e4287827b0c4e17bc11d8a88847b196c0d881ad0cd20b2c15981af0b1a1b44399868f0dca11e42bd819d04b230d42f585e5048208f4313828d0a120a0c37b458d8cb606c40d6866905960acc267858d032a23042f585e50bce16bc32382391566171425584d105da08f433c86dd01422e9c0758178847b0b2c15981b1035a06bc12c8a8914fa2a0411e81f302f108e616582b30362)) (q (ReplayFast.packedGroup 6 0x168646985a111451ef6552848915451bae3e2835b06be1ef22e2c5c50dd50e8e47d87ff074623fa41bc9e10792277a169c2d3112a20dc14e88aa8823113420882f510c11d063a083a10f61211e23488468a2f32a428b42d385a6240414f884a85a70a6416946eb8fbe22941d086ea909f211442748818b02098a40fc2f5064608ba318c1830c611d0e3a1835f103d21a6281837518f51b562b086d490cf0f545944481842a120434047c58f8a0d7449e4721818a1c82297c52f14e921965c28a2a90c71f8c1d088ae90c311341964701909a127406480c50e020842228c4810c39113622684508d77113423f86ba8f670e3463945c78b8e1ecc1ae89288ef722b41af835b0ef5216e1358c0090ab030c43447438e920d6c3a147b987421ee2040c35306a205fc0c4808090a30d7c1ad8c290f3120663a0835f10311de6454835f0ef10e1e1ea83868e8b13e43a2439d96620e72364c2b70d91211e23787128e0f00b4383481b8ab6154c27e48138ac2157425482a486d70dac1d845338a66004a389c57f0e251d76431835d0eb9202615283568fdf135c1f447e187ce322a3e4c7410f6a0e8c3d847c7946227e410f8a4e8f0727f401589de8e8b13d4131842e8c6305f40b241db835e076a0cbc1970c6103fe07f8c1c8e77019c030841f82e2008a1dfc1b3083d0c7e1df831e80e306a40384363832e0d8a19dc1a106750bb60d18c46841b06c417641418282083239ac6030c311cce64d88fe8dd3088451a424d84a2064411e41ad8dd206b412647318ffa034c424472f9832213a396c24d04a606c426b43e983220fa2395c2a30c5a0dfa394c26510211c9e133825d11751c8e441825904ca1fa2106c019041a0a1a390c0c9031d1c7e4ae8a50841b075c1068284859b0b3444540f181e2237238ec23907311c6e5ef87fc8e33050c2ea401f803e3262063c37f018e250238bc83511260a7445146ef8dde20221e2c3c50ad11c561f58bfc8e270fac36c85390ad11a5e34b822e8583065416047118aba152215dc5770575107e000841e8e1f0fd40f2468d8d1a21641de89228e1b00640b5816d00660fb233ec1870cf91c2e0c1808704790fbe14381410d2a0a0a1dcc3ef07710c2600a8308873b0e7462e822e8e0f00bc4e7470589b2109a1cbc0ff072d197626c865c8e07101c5e84701856a063a37fc4b918a11be604183ef06691bde1a282e88deb0ce456b46f385be032a378c2fb00451bbe1d0890c8ddb0d1432c46eb911a225227fc58d0fa9098627f88110fd209843fe44ff89fe097c13588c48dd3135c12846e789ae2d5a372c4d704a914761918456872f0da41cb43fd87fa2f8453d44db880214ec33f42898512147426d46e38802187425f46e190ce0f041dd88648dbf15842ab85008a43147429084428dbb158c0c5839a86e30dc411746db8a3a0a2236ac55b0da91b661f584fc8daf158c0c5864312ed1b5622b84d68a47148c57946d38c3a2e92368c32506a91b3e6498ad28d9b153c18346cb821e270a364c4d70ad1088e5268a2d044627d2363c0cf00451b16223851d045d0f161e284d9045d045608a87768d8727f45f78a6e8d831dd439c825f0ee5197617c8426822b1d5c3d6873f022a1eaa0cdc19b0e79136e290822e89af136c26b822e896312c432e46bf87e20fbc1db46bd898a1fba35dc42f17d1114622885688d7313d427c85688cf729842718a5c820f19ec0b0815d020d139635c84e51552139c55144e589ca13a455346b9952e2a4c2718a8e894306cc00084a10496098c11746b784d623e22a2c57f0a891ad60c2817f02d1041e083818e8d6700fc02b420d841a08ba358c3eb0489079601f840f03c91abe1148a568d5b0fb40c746ab8186008a354c04517c903f6322821101fa1a62353c57f0482150a351c7890f5609843ca46a187da05a20edc20703b6008a34fc26107591a761f783b487630fc41d8469b920a097c46746998486094c20b843c8cfb157c1db44d184720e5a182c4d10609199e33383ac8ce710bc339407f810601fc33e46978b820cd234ac4a104251a4e3d6835d12311a461f883b68d1f15a42a182b505511a361e083bb10a905160a2868b8282008a1dcc0830665048e0bf8122828f006c0a38ad50771145e28b89f68bff00a42ff468987ea2b12341c15b031d16ae0198682822f0e942ba8bdd0b56045a334c2730251043608686690d0f044c342c10f13e919a64d681111341043608689b28a9f19a42a7441d8cd21072251c66909451a0e3348b6684c719a413146178cd2185a1cec66907391a0633489568cff19a457340758cd201d224fc669093d1876334861c88bf19a422f467d8cd22b62250c669094119ee3348bae818f19a406346798cd222ca32fc6690cbd107e334841e848b19a412246778cd22b4233ac6691599001633480048b7719a42dd45698cd215a20c7c669031d19ce1f585008ce319a40ad8b668cdf00ac4fa466991d625f2333c39f113d198e0e583168cc323c41d087fc8cbb1d141cf874a8cb7002c5c7464d8e76096439e462b806601a446146298c320df2313c1b3039d182620c83088b2300cc07442d185a20aa2283c5d910250fde02c850701a906ae1fb81aa87130e242c845ff81622e222edc1ed068117661d0891e899f06841cf84c3099d09a640d88ff0ffe09a444a45d58baa) (q (ReplayFast.packedGroup 6 0xcdc17382210a2d09c60c6856706a908860668380827f001405e81e303d605c4203803b0cb20cdc23989170e2e1f1c110834b0186230c494826d07c20dac5cb8277027e0f245508605150904fe3468a68817b07ac0f680bd02da0014203813f05be02f43f082e302ea05c433a40bd800a0b7c13881eb017a0e0436c826f02dd02f600281eb027e09c416f82e30fc2101c23a837708920b5c06180bd11850b5e12b827301d203fc2e2822185ae0f24110479186be2362237c0f10baa294a138c00505be09c21f7c2f508fe0d42043c13b010d09c609f858103c607ac0028407185e11d43f0846f07de09c436cc5170ef109c6138821088df04fc002840708ea30bc2c081e303d60fbc237467581be24a42e3446f8fc221fc2038c2f02ea05c42e388ff0ef2243417986f304410fbe22382b5078e0fbc138c2b70492098a09fc171000a101c23481cb027e15fc36c413f83960724234847303d6001420387790b8e0c5c17a813f1256145a09fc1eb0392072c18b84730b8e0bd4237855905ee0bcc3bc8b4704e204fc0b88005080e095c01d83770f32030c289802306aa020c55c867501c61bcc52887910fef30ac3cb4791851a2c1447187f705de1e42495cbf30701214e1aa835308fe0c1a066c4a7019a24a23e5c6a900d50db642983a10f950cce00d80cf06da0cca494c51312470a941aa404b86a20d4c0258076923f05bc1c049199572008a440c88108e924362c583549213162c1ab490584ea2b4c40648ff82e21f845e988fb9096171a47cc16102ba197a47bc97b02a225820d5c40f035523c628983568f370ad410746d18046144c36842cd859a1e6a046c53d011922b60af88ac9073102c4b6483190720a7c418449f893e0df22c4c589042123b655a8abb00a5020623b808090a321443bd48e7809a02a2472c39f115d236e29c853d0cfd2316462802290730d7c3e8483186be20aa3a8c75106be20ea1c9c39306cd016e058805a8ff700a401789a0825f0c6c09740db811e02540d180db0ac914ce3f083870a651fd62e78ad313111e66265824109510d9e58d836700251b961c686e504e91cce58680128e5f2394399839f1072238a383c62d0c920df230ccb07174914ce3a28ba488170ad4078438b91e6249c14e885684f3301c3974005839200140e5831904de1c1c0f181eb03da09e438b85a1058612940b64279839200140e5831903d606fc3e382790c290dce3fa828d05361fea13cc4e1003225b41b9840b0e8a004c299837d04f20d9c30c437394aa293c44489ae84f3088452a8a0f081e236a12ac0eb071503c612a883104f203c2166c35b06be1e6212ac279059a20c2082cabd02de0dfa002c1eb11e2210c002827511d61c1c0f6891706820c84473400583d60064478846b08e2135c15b88430e0e07240f181ed037e09b42c0837310ce168c0028255030605f40808b37027204121b9c70704da06fc4788843039207ac0f181ed003211ac23884d7020a2aec0b680df06fa0954253862d0c060dcc48b41058e2e04544ed80b1122e04144e34373802623b41b948f190861852476c2fd15d523ae07185ac91cf1c5c46ec68d14a51b861af86e090a31bac3dd8851095a295a289c0a50a25236e52a8a4f14ae26bc271888891ab038c2784705854a1c12469c4730c29210e0e58c748ea71de4421835f0ea61e5a383c1c908e61c1c30a4105901a305417e810484e3155c13848cf8e6a18b2435cc1f0be104fe2aa813e8c2b2ac4487433186621852382c2fd0e090efe1df84ca8f8f22841af87768e0f072c18c46e9810e08e21c5cb3700450a46148838a8a8f02c44a4446f803211bc1208546894b2e5c3f9841d894a184211ec23d04a90f162aa855b0ac20f1216bc6e914a5023625b8539083a132a037c7070f8e0b5c2fd859f011a276c44d806e811b1c1c3e382d70bf6167c435821f119e054c51a406f907a02340378a8290d727ec43589ce8e0f1c1c3e348cf843e1f1c4eb88cf143921ae43589fe919f2e1c41e46e98dd229d2110ca5114de088451948cd8ab615842b183c4917729444e98a689137294c4fb815113b52146375877b10a20a7c3ae4531917614c2384c029007e1c22275c57509d519e633c858d113516e60a885b8918b08ec029463b89ae2d22091c58b0245118631d846091770254047823b1625226e33c889a9167030c340464d8c9a1b02184c14906111c8600b80a90e41220e44187230ffa096c45c481d86aa212c05383068a5b2404466825f10390bfe54d8a9d0a5a2a62081c10305fd1f760cf81ee8e5322cc3ee872907590bfe05382fe8eab30a449d87548e2f1f1438b48b3984a23d2385c1890e1522b606f815b0a9e008a455c09b15f522a601489ac914f112c28a48a5896e12f41174817812a023c1f4481580ea02723e6c81d102a1f3418f8816908b28c410e8a60900f26ec10e89aa8b1b075c11744ff98820c0a14bc4ff074a0a5a27fc58d09fe201c14787fa852f211414b485990b22912451c181031604aa335c17f0cd51b3620c86cc913f135c129489b96d608ba44ac6ed0685137e2b4841d09bd222e26b824e88a70f244ff444f889e114c33b486181920a1a42cca51044e29ba427c7210429212e15283509093235448047ff851a0a6c4734297909e236c14b89088f8b1f1447b829f10911f1614d829910b1) (ReplayFast.packedGroup 6 0x61406742ad85620ab445c453d85fa1cea29bc555194914ce01d852d88060ba219ec33d0a85149e4db810f140102de4798857124202dc49341e5891207920dbc40f036d127e535848914d9125e28c854487fb28e453d412d87fa04b2241c32106a911d600c879288df096413388d088d323941d644518d3e221a1fac5bd17610f1e2de8bfc877f08ec13f81268773173c0e743b1876229dc1fc8a7887630fd41f98a7a86cb120c293419b8342066a067c189019e144a199c7ff10910cc626186bc865b006c1b4871c85f3215414a42cd859a0d7c481419b833e066a14ac79b0d290a060ae80e884ab0a2415442278fda2002064c0c90759081e0f5802080bf017c2b241b9873e1ec20aac3ed0d8d035e14080d70d1503261cf877c811b1824189406f948e294c1138a748043008400282df0042001405e837b080e07240e581ed02e205b403784690e2a0c5c04682b7191209d2037c8390a65008603782df00de05541868407006a01840e081ed03c605c40dc80210f660dec1ba8469096e14f406488fb06620ee415288f11012062419941b980de055418684070eb612e447f415582e2055401087b308d222941df8433039d0556037843b177e05c4651884702ea101c3ad8375070e0ec40f6837b05c6078c23a816d161e328c0b884d308be259409e846f010f081c48c406f82aa06e420281e302e201bc239846b174a168c24d8499010e0c640e1888b04aa04a458080e3076a1a6c51e8a530dc21e3212ac171037210140aa806f08e6168c23580870632070c4458ba5092e126c0f181ed0fb2291451e869b15760e64258835f127d021e23984050b462e9423581ed03c60704030888b010e01a43ec869b1479021e55a85ad0e1a175c0c08581010e0c94228406f82aa06e40b887b308d201bc105c433114901be0dc81550f6611a420281ed03c605c41df81cf00d2019c1348a450ef2229425b820b0d5e041403780cb06f20be2105c46901960384382836506590556105806700d201840e0843b177e05c46518847037207b40f1825508d610bc1e5865d05ea0d040b88b0f0df20a1c14a837902da03c444d8154852b0dfc32482c90ef61bac14a83c707ff0f2452943c78dd60dcc3c887b8852b291414a8a5084ab082c033806900c2070421d8bbf02e2328c4238b0f037210140f681e3070e1f845e98255028231cc1e38171080a2f4c3f083870956116435f83ff06f201bc3bc43ff82e2095465183ff0c2e323a1ffc17101b20d54494809f156a306c0788a3d0ef214b464387190a6e09943e642558e16090a105c43b063106e63ad802108e607b43ad820b00d22c04010846b114604a40f181710372073c21983ff0626039459c80dd0b020954577849e84ab00840b883af04aa21423adc43b0a0506e60e181b88a7b1abc26e8330877f12dc29c853d077d1a6e30c80f0852b0dcc14a829b04b622da315c62b0d3519c60c386708e7703845fb44d9975a04ea17cc4d905f11aae0d886aa81fb127407e44db8a7e136a397c43b122d12860d884a08ce305ec338431f832a0c7a314c6f3101916ae02f86a0826304c40dd8012894f1cec189420b80420b7c1054475839e262418b43ff87fe0e4e219822e86cf18a4368420b83c607b4010884302e22c9c1be8367041611d21b3c367072605f40c4818b157616ac189420b84162acc253873510fd1ba609d88c315651b1609d87f315651abe385889e88eb216423a8a448cf31b14308462b84d622f2314c2f711e1185e0c181890dd105563ae835f0eb5054e265815502a62742301c00d11ad175e07380df004514c610988610421132e5038a9102a227a223ac3ad178a0d7c23a413d8e160942064c2130422032444c407390fe1fcc07c8616804302f43bc80730fc20084559887f070e05c426581e30c221b14203813d16d632342ad81ed0fe62aec12981b983820c62010c021099504ee09d81b90d5e27da0dcc227044a281209dca3d149a08ac4fa4073817a01ca032c06500be008a070c555119901ce265877902e22acc03980690a62078c0f68b7901c101ce2658779156601cc42c81e316f218b45d68ad30195038607081a310fe2e5c098813b02d501ce03984ca820301840dc810101d5137626b822f054a10cc0dd82f5084d132e3bc80bd0ebe2acc26585c7187a078c467838089971de405e8ab30996230c315803b09ba10e418c44dd8ebe02f43bc8ab30c56175c26588c300760adc33c87e1110221fc0f184dd0c0618a233cc469180516ce0cf85b289972d1c03484cb0872101c18c44cb8ebe01a45578779017a2acc42c85d703c62c040b8867908d22264265863b03861cbc27246798fc21604617867910fd1e4e36282868ebf02f43bc81e30ebe247c559475f95661d7c0b788c300760df23c7c0cb14891d7e034812916021d7a265c9a5161a132a3afc7f3172e22643f046bf870e2f4c35f46d981e228f20a0c2130282084233ac1c3126519660dd82528baf10cc2e2c1bb039d11d644b826b0fc511265288bf113f90be617c8394851f1e7c3c78793051e1d7a13cc27907590dae61c827485af27b405889c8827f175c5d540bd83c607ac0f68005017a04fc11081750c2a245c47585ad156a0ddc1aa81cb0aba2fa430889050b422942110c40708e61964278413f800a02f40f58171080e04fc30a89170f8e))))) (q (q (q (ReplayFast.packedGroup 6 0xf96070871c804f009c08783f6816b00fc05a84e30b2a1a2206ac66d01a90f8e0ca820283f311e40fc4045826e0112124c56104910ece01a859284a3095c128439d82be04dc3414393834216ca1c7c5a30dc90646152881c81fb100407e413d832204f21a5c03711590bf636e839c819b06c406642eb883213fa14fc2590f1109ee139850282a710e41c9414f82a6132c4f5814f141106760ce848a84e31adc1f14165897610d4281413988fe0d54175827b04ae01ac052835105fa1084180841907de09c41f283e10696059430a87c7027209bc2c18b9b0e3e112410885890d72146438b868d0f7a197209cc7c702fe062409283b70c2a2ff42ec813906da034c14f89f713f6077c15482770c0a27c209cc17f030a026c09c4165871e09ec002834b08fe0d4413883ef06020bf41aa818502fe02940358189024a09ec17583d508320f941ef87130766125448e81eb02ca07ac38b8a9f138a150c4fb43b383c6061430a81eb017a00145cd83750e2e0ecc3468a84892b18040f689b307ca1bbc09c8717092918062128601004e150c0f688cb0c0e165c4ef8a1501621aca300c8cb0c0e18042cb85f1164227bc01f860b123a27e2305caad17ae273a1c7c47f06a21064035835502fe062409283ef071e280420c8a6b0a87043c1dbc73f06be203a1c7c47f06aa05fc13d806b03120494052818506a20bf4180841907de0f944e589a7000a24744cf86ef027227340a8836c85d70fbc17585750afa23d2175c06b08fe0d540bf8189024a09ec12b83ef06a20bac17e83b7071e176c57285e90c16150a2edc35f11e5150e1af8542871f095c3d5873f071e15d430785ed15ca1e522a1c80f071e24921dbc7a506be246a13dc06b08fe0d4420c8425039d01ae23f8355014a06240bf835106020fbc1f2827b006a008c03581c90cc909ee13d83b7000a150c2ed83868a8711fc1a884210832327a1dbc47f06aa02940c4817f06a20c041f781c9076e150c3e743b788fe0d44180835502fe07240c480a5076e150e09383e504fd0ede1f7847f06a20c041aa81c90a8609ec17e8b9f09260f545e88419161e06141db89408b4f169c2bd85711271169e47e856d1201150e1ea8543068509ee23f8355014a06240bf835105fa0fbc0e4842507be0f541f2889f04f6153640686948a8700d437b44fd86422d7c19f83450a3600e40a18928800f00ac16e85fb0b4e185c00380d480e3110403844a198c2245a100cb7115bd0026100800888ab02c45b2442d81621c3a205c18502fe059a197cadb094224ca0fac5f10bf617cc5638597085904de09b8089000504de09b81c9065e07d409b82df0816159c0c6819906aa171a205c18b056e195c13a432f923a07d42a689770316157c2b38559030e158c1bb83990a860ed440680e308161a3c346898a83eb04dc2a685590ac6072c27e41378a9a2ef409b854d0316157c15a85670ab20adc2b1837712ee0e640fa806901c624745cb868f1566199a0fac62912ed04de00081b3039e100c0c58181025625dc2a6855f0ace06340c3856306ee0e641da880d03ea10cc16f830b06ae0cbc09b84a9045e157c2b381ed08a9198639186608a9b02241bd800285ff0bfc54b8a910a522a521d3c54d074d1a6e1178671837618ea32fc40511b5036e0b880da8c73244c477829b11390a0606082808bbb1224524429582760eb20f9c0c303e62e5a124c55504920a521e2c35f0eb10e561e283948b5705fc0c48126834f069c2e7459380920c34035454983d62aca1b3c0b115c2164c48541e581620792022c65b008a002c338815f0cbd0ce619c8ace85f70fcc215863915bd00861288a4500420d9c0478095013608ec153801916e62fb438e836900460bec30a402184760a9c5b9802088ab078422b402186ce026c0108c9f01950d9e2a4823b00420a9c00c8b730b7a2aec0b68c9f01ce037c1bc83c30732032c4068b4d06ce11540f8454984762ba2128c2510fb213c6153833b847630fa128c23b054e00642a584bd16e612e44b28253037609042a48251013609a2128c2a704762dcc042801909e22aec0738251010e1c1a129c8171576094a146c4d3102e2aec121423b88e608861038614810b02141038220810b0a9c00c8ae90812021411d809b012a2b3c656828d034616ac32b428d84760a9c57484ab013612e41ba8085195a2dcc1cc83c303c22de43148779168e09a43fb871f0aea0cec57281fb0bca1774471892d051a2b8a274c1e116f108ee278808586f62ba2010c2a70042152c01082a709d208ec0f885bd09e22ad41bc83c30d36021422a834906160d5a34dc2a7003213a4219802104762aec2788b7303e210ec0e581c304a6235445280e70fb2076434d8b750f1d08ee0e5823a8d370de438e423b854e00845b981c3102e08ec00c84e9011e025404d843b0fb21e3c321cbed065b0cb4378423b854e0064274808f012a01a411d865689d312e4200843d0832106c20b8c7f054e13a455d88d50c8600640e5889f0d2b1f6452244e981361852010c2a708e6008430a4221923a0882157c57709d905de28c8bce82b30abc13a40ab82ee02ac0ac44e7992e13a42738a788d170c6c5a642ef85de313a32ec88d11e5023604683188c2f00b4420425f84be099444245bd8aae1c421dccbc10771131e21a84c68a8b15a412484a2819f) (ReplayFast.packedGroup 6 0xa5225ecca3079512c6191884a894727dc51e821b145d12562c585aa892321ac590427f82da26540f3407f80fe09fa1b1c7ad0eae1ddc3ca87ab095a0d8a175c35f12490a3e2aa855b0ac21844147415185d605420f2c02507e60792245c15d02c2055a017c02f16d912060ef845688bf068c0718bb6889b15dc2b88942883b083c20e8212884f0d7c49c44238456280a208c06916010bae1a8835505d603fc2894151880630445a1843c81ab16742d2815101a9000600084b70fc10f160b883d507be19c21e1c1eb02750b6e5e48acb05b50966279833d04b100a60168029132d0e6e4d6899113410cbe49981bb065d0d1e04d8ad6860308ec5b9424b87aa0f5c26342118a422c3a0f3c3c510b9076e0bd859883af0d5c0c4839a83632424226412181c61202088c4ef097d021e08886ca80eb00dc03a88a6801f150400782a30c921caa007c3f7093a0a8c10881210916092c204853f0a76117c0d884110c5a2b4c0eb8215002e006c00781cf03b620240bf83bf0c520fdc24e82a30422048424584090a7e14ec22f81b10d92104410a800f0c5a19240ef86d50646021c62f817683b70c345f3412183d2102424e82a3042a003c0d882a51956006c4c686f70a7e079c108862d15a6005c610856103ae031403983170b3604840d241d7893a0a8c1088649081214fc03981b103ae0a940e681e7155e06920ebc49d0546084429d853f0c92117c208833705be317c3168ad30c5205de1348a4481cf1dec3dd8267059901ce1538072810f06c426b832305d20dfa039c4bd097212742118ab502da2af4324807306f20dec1e1802102da039c5bc8177010e005455a80730b7a2dcc0d881bf0392072c0ed81d7045e2cbc18083470b8d021e0d8808683b706c40ac842703b608ba211c4e90c9218b4042837e8303108c65686b50301122e29f853b031d0936355824c8903263c0d1812502ce06140c041f5807e103c0fa4447808e2e7a161c5a105861c5a1c3c08f069509662008259045d0c1620c830506050a4e0b8827e80030e1c2a0800100320a4a1c3cc81070e111a000c0010a720862223c293080212cc1178447043101d604e811b023e01d223bc0e10f8507fe0ff850b0aa1113e10381d703e111365a5835680bf002c00a805e887f068c0b88b1d0ac906060b8806300ba0602176c0e305d910d62218b0e87c715dc63683e28003000432f407f800201fa215c00111f10e560008394882300042a243a9800220521a5c00106950e9e00084de87330004427438980021b321b6c001089d0d360008410867b000422640c78002031a19cc0010e890cde00084da861f000437142fb80021b4a083c001020d0ade00086b0856b00042a742ab8002128a131c00104c50a3e000868084bf000433f4075800201d212cc0010c39091600082448433000433b4217800216ea0c7c0010ad1055e000818e808301040ab41e78002120400d8720814b02942eb4195832606543cb418d8fbe09643f5418b84be321a0c3c505086e19ca0c0c00103461ab20b5c81f1245001e0a88006826f00042aa855b0ac20a1c45940b9896a110a02bc03b1185010e10c822513e5009e2738ca11489000e20783a68003000405c802700ae000c0c5855f056a159c2ac8181056e158c093837b01c6261c1d684d903d61a3a000c0b900ae009c0218003000206cc36b83b3039d02e60138057177d009e09b81c900060dec4b080b9129205ac4af88f7000200fc013897682d72524001804306f62584204818b0ace06340c0833912ee04941aa810f101504de0e4894902d604dc4b0805712fe00044c180b512ed05ae4af898300ae25fc000816b1292079c4c08025030d079e4af8949004a015c4bf8043000600042b3818d080e0ba42a38337085a0d543d14187891210b20b5c00300860b9c30a405783ce073402b8043056a06040c3895f1302151c0f5896d11a605aa0f3c1cd031a159c245835500ae0ad423b895f1292259c570859f0c7e257c0218003031606040c3856312f60d344c1837b06ea059c47b8977024a0e641b640578006010c2af8567031a156448e8ad70dea19f41aa898112f625cc48a83a912ea0dd44c1833d0a521a4a021c0430396000c02b81370302061c4bf82ab130207a421a81690331010e02b81370006062c2ac81810ac6010c186830f0a0a25dc093839b0de5010e02b813700060004147830b12ee04344a48971007e24bc02c858f0bfa2b1c1c4804312ea085c0f342278c56089c41042ab83da015e4af82fb000200fc01282070856072c05880570b2e18dc4bf8001081e0aac4c0442b85f60154001818b0ac610ac185843b073625dc4518547096110ae17d8055051d0bee0018001056a1244185830d12b2103c103895b07e6122421582fb0c66252c2e18477087e2542248c18d0ace0d5c245c3f7000510d6000840f055618cc2e1843f12e508de01f836683cf00044b4823712d5000e21a897f000607240f389488007000c4b541e792de10d4248897f00aa122c000840f007e0adc44481e702ad000e21a849112de000c000802d12ee224427d448b886a0a3e313800082d705ac1474435886a00040e68949007e072c4b5800312de0adc2a38c090d46081c4c04435839625ac15b843b110607340e588a28843026c1a442c18af60b021fbc91705be171a1f7c51306a5)) (q (ReplayFast.packedGroup 6 0xdc05988f115da304c0e680870625005601b80b30396100420c8391087a000400a82f3035e29140658093812611420d7c0370802106400a80b3039600740a481c3045e065624e8362802b00dc00a860902c602cc0e580b9032329143dd83a50e8502e6113835b178500de0d78171087602e401b8614817310ec0e68245030e02cc05c888309ee13cc19e83e702e210c421d840102c6064448b40b982e202e20c3c1cb032900de27b81cb09e610c40c384b9038610ec00080b308ee07a4049809b006e090432d86ab099906be21884f309ee072c0d7836d030d091621d80b3076d09061b681cb08021a64164818316d603f210cc47d06a906564d68685148902ce0e584e3039a02cc20081c304822c0c55e84f301c606540f0817103962c04218828904aa086412283df03d2137a12ac2550166090412c8379181d09662ae81710802132a12ac255048202cc2ae81710802132c48b4255848202cc21881cb02e219ac27b825906b2245a120c0b30802072c21e85cd039a106433581711012245a0cac1cb080206540598419087a073409484f309ee05c421784b506f20cf464881910605065605981cd03961004094866b0c2a245c6308401086200040b88195064610ba0cac89506a61e82059c2af06f605c42008255086609040e581cd0cd6070c000843b055e02cc0718b73096e22942de8b49032a115c23781f1079a0c8c07383c9148d065658b8355057d02ce0e58411039610ec200846d0386266c059818d148d02ce21d840108da0abc07181cb0386266c12a837908ca12ac21487e50f5e1c940f38727032a02cc3fb8079898a01e212ac43b055e038c0b881cb080210cc20885a3061e077c12a430f83961004157843b0b46104421981cd0002038c0b88499097e0e342e085810baa0c3c1898349067e0d3c03d869689330abc21d8a53039610440718401050b12fc0788499050911de217833d16e90abe0e58c5e80f30abc03c820287c7130c1f1442d901a244423b833f118e0d221bfc16d195a1ad41bf830b00a6006401c86a086c7222c3ec402f805e27e20e2c4d30389063e36f85010826063c58f43398bd6238209cc0fb0ca1029e17983211715029605380a50815048650a89b314d610b45374005840e001205ec1c90cc5001646981c9027202f4002837b04e62c2448e8121080a05c412b845902ea168c25f88670d2212640f5828501e21a3416b8362827302f4002837b02e213fc25c833902ea04e448b44ff817a00141ba890506f6101430a87c708e6168c0f5871e89f703c41ff40cf806a1014381837b02e21aa4035832d019e1ccc18344e9828a0a1a207c40f1681139e0a1868c8723100c1858c4286131734184884a865b00d43e542eb85d61eaa10dc21b07220cb2271c1cd025100060f5800084c7038c334418181c60602000c2070002131c27b84f304c6006421881cb080219ca266c88309670b0c51e400188e60002254c16f0c5a24cc39a44a78aee099c5bf446787761f72178c2f106d316c42f183690f7d059e1038166887f13342544435887e1eb20eec3e704120772215c11f03490f7e28d851f08690e1e2498b9f08561642184c41909650a462338b728297052c15a42238a060eb210ec50f052105ae0b5880884370e5c16f84a682c7072c33a415f8446087410d415b9182184c59e415987be0c22048c1c902c6072c00c8091070e0c5a048c03702be056c0b181cb16ee006407181590bae024430a415980320ad448b88f10a26135c0ac449b922e0fdc189443f86be249a02fc17100bd049607181a3024a10fc04a8630890f2e745a4446f831a2912228c325068506360c6878c87bb0f64228424b87ba092a0c9c579032511b600785a280e708ec03943c584da0f121b2c48706c9064e136869a8157064c0554229803219e206bc01901ad087610e822913e5086e5028a3b0436088a228c3e7093a1b9a0a1c171122e0c840a182e508e20cfa0c2c321090631140c28c7682870c840a1860d12520b9c04c8340889b1774525444782fa06241cc43db93b2111c4f2436981121a2c59e41698476152a0b3c3db0dfd027e18b817100a200d430a85c7061a01a40bb808781960b841b44051889a18541108503161e0dec028830d02e221a437f85c70ef2126c04f818502fe16ac40c8451010d02ce3c5835f1191021e02a837b13ea2914069874103ce05a40b3828b0112169c0598b2480a31134281837b025220640b8844d0a06185418b8375039e014404384518ef209943fb40878442140c1bd8b0f0c2a29144fa8087021e270424482e30ade1a7449889be889b10ec30a432f865e26220dcc1b90f690afe2e383f7067d0a7e14f8794831b0d7c0c6425d972a216c3f18267105106360c688bf112e0974483418d88de11420c5c2bf16561132008cc8703160632005c011001a002c2eb4447843a275a182c30b060900a601489b1004a27720c7c57f08da063a08cc119088d137e07888dc8107144c011808306a9136e33789d889b31e0c229802b106d135e5f4847d08fe10ba206c30d17a9055e2068b408107020c0ab43e989a60fa2265c4b5054a0862263c5cd1659126e1a986bb06ad0da663382cb06d223c21a8c35107de030c409449582761f1a1ffc3ff14a10ebe24a83af06aa214c5ed82a4819f212c1a9849b093a033a14ac4e50a06) (q (ReplayFast.packedGroup 6 0x48c063412b91e615f409180890136031e42b885f025630cc49288df097211cc063412b91e6048c490885710be04cc25388a0824f0a6c45041238f52050c4b1411d891216da07ac75706be215a067c2df103103362728222806305c401881e109d102e640b863081171024236406b85d6099c3e3401d82e220345a2823905f9000611d822108d60b9c103891702ea05c420380050002033c19686a900d6007404580cd081a214c1a885aa8097005c07f83068003101c0ba820701ea088408e82e7122e05c400281eb0096000442583ef096a0dbc1a884948003101c0ba820701ea0884173811d009605c405c822102ea00140e780010dbe03da05cc005084a26242e781a700260824367404b83d6245c1108171000a0c240e785810096173c0d3832f122e05c4152849d0dd21f1a025caed0172012a08ec22108d6245c0b8800502460d541a9855708fe0a9429e85cf0ce617340e740f5840e24740ba8171080e0014110891708d6029409383530aae11fc07a80e306ee0cb433987f50612073a07ac171080e081c48b8175123a049c15280f5093a0472093c0a506a904760ba83f702e2101c00280a506aa0d4c2ab855d088a30bc23f82df05ce007406687c707860b7c1fb817101c60cb433987f504be073a07bc17105be0b9c0a883f6803b00743e340f5840e07ac00e891d02da20d438b889a80871e141dd877e803b0074002804303d6128a00ec37b0039011e2518043808627d410f8a2c803b00142a4401b8036047c023837b082605ec2818377076a05c401d852d003a1b7c0d1817f122e139c48483550a120c6c08e81a313c226d405880538eae1e543d6815b0f4d011e1bd801b023e1d6a00dc273003611ec00d80358876014a00dc01b007600d4094401b808e14b400d80f50ac2155c5e381cd0cd103d607b84e2803705c400d8017077d011e0b88503194610241bd82e9024e04a402380f50da2245a07bc03b02e207341fb812b01ee1b42045c2e50e7500b6016808a829f0f8420d863c826309bc32c4111848e1c02065c7311125031e15184968173001409840b385b20c744cc4097880610f2046c3f10d39021e2ea82df0d19014e1bd8502809b07742c68214806f0aa427d401d8afe063a00cc91f0a2d00564d0822b1375003600a800d016607340008019003a0cfc0298313010e0c8c193803704a201340d2808d11ce196c06340378032000400e833f010e0c8c01b80b303960642043c0530866005403cc1711149014e0b881cd003a00dc200843d083231fc00080b303961ca4522880d032a10b200ec0b30032066c0b881cd001a100401b81c303960b7c1bd82e718fe1fbc3ec80528033073401b80b3003209a400e404d82e2073401b81c30166072c49981950171007601b8c7f0166072c2008a45135a007418980cb02d6171a00ec1cb010d006600a81710396006452280370166082c4884019806e02cc1344015839a05c40a78037009a100400a801908da12fc0ef82a917b6060c36d4015839626b45228019006e02cc0f48015021e27d41bd87e513b202c43e440158032077c0268037080211b405984ab002a20a43e9882d100a0b042f3864703a2209c29187f90782087200ac01903d2072c522801d009a00dc200846d0516070c05984ab085201e42b9809709da19542f682bb002a0e8a04bc4c1049e0cc203cc7d110460f8c4014053806e02cc2558429030e20443fe80790fd1013601b84c7039a00dc200801908da00340e1804d012e0e441ba82e306f6263c205805301fb05c40aa409783d20062026c01903d205c41898019001a013404b809d8916013c2eb4097806e100441f404d809a175c2054019813a04440e680fd001a00dc0e58097098e0064189834b0219025e00c809d02a605dc08880fd001a02cc200835f0e7e206418982f70696025a0cac037080205ac1898c7f082a03840eb416b88320bcc21e40978032025c5cd83ed004632b4277816a82ef027400081530222006401b80b3080212ac214882910561d240bb893f1046130c27588190ca613f43108467104905de05981d3101d054e04e8111000210842e34111822200640a7c0370166072c20081c30293168c1c68362822303f40f080370166072c51e8111160e2cb2088c2971489027607e800d006e10041ba8391003200e40a7809d068e0dec65686b5039a070c1bf805302f60444011409d8072006400680370166072c200809d05be31fc0e18148829f072c5228037072200341ba801901fa00e426880b30c5103f607e815306f6073405981cb02da206413f81e7029e044c45d415382a603f401b80b30396032c0bb4153806e03f443381cd006e100421e831305e6171a0a4c7ef04c103f607e82df003903f60008348803b00dc2634015840e2bea006c0fd001a007401b80b30396100400a81c3032a054a00ac0150166073407e831305be003401b814904e2206207ec037098e006c00e8401006e17340e18c7f001a02cc0e580fd04be146410a836281fb02cc0068037066e10040e18c7f003a072c3ec888b157203f2006c00d0396291400a801d006e02cc0d782270c520b7c2008c7f06ea0e52113c0b3039a005400e803708020c4c63f8001085906be00a81cd035e0c4c30a41af839607344d68087948a02cc1bd89f5021e2062006c1cb148a005400e801b001a) (ReplayFast.packedGroup 6 0x1dc3a840438002010c1af877d0986138406481270912051430f864f09d612ac2a5828b0269051658c80d6824f0004555404386be1384064812700021de43e3877b0176010c555412786be00043bc87c70ef602ec3bf87850a1a010c3be84c309c20324093852b026b268c06b41278ae6122424284eb0f82194c0b9862103dd04462488a1a806726a45058a290922288a00fc18902210046019850301ca081c25a816506f60c4400f804905ea0bcc095806902b2107c35580bf038a00440bb833e81ff073452440e580aa048c07283fb040e0b542f98587038207345068a49089a16a2072c20714950316121820d018a21fc60b40d98ef61d0c13282cc807b07e42f7803c815f1ce41af87e280430dac010402d85b217d42e185fb0b3e17c456483f911d200b4419883d08c602bc2ef40cd8296107a05bc145016d030606783b6816f2d4c5b580b6810704d4072808280f70804570401f803e003448b83f70631007e00f891706f6210a00fc033001a245c2e3800106f60de418880cd0692018403d8127017e03040a4801f01b232741f08465031e088c25f401f922e00341bd80cd0002171c1a4807b00c2049c05f80c102920c44019837901fe2f6c00f8155097e1f94148414987aa0f5c06c8b69066904c61c98b610335048e51f809f935a027c0e6800102331134011409f85be0c340e6809e820f0b7c5a340f9887609cc10b40e183d20bb206bc89706be1dd205ac9e313ca273c4cb80b513a9035607c8486819b000415f407f81c6041a00fc0e1003d01de10388aa803b0f5c00e4075812201d2035c4c903fd00ae01580d480c7109c3db405d900e26b200ec3e70439005e00d80968027035c07840018026005c1038001000a07ac55981e308521164011889310da1ddc00e819c802f081c0f5801703c600040098005019a007611d82c2802f001400980010a91004e11d801303c6081c0f58001000a0b0c3e3806b1479004e1108001000a2b6c202820708d606440d681530b9e06240098729040e000400281e303d612ca009c207000a0034651807e8003004c000821307c20f640f1820f109a07ac114801702de017200bc0130002084c107820707b20f84002801d160207ac0f184748003001400980630442005c0de82c700ee0f840f1847303d614c42a981e705f6000417c406381860014103801d002605bc11783808027081c009405d86fa015c1c0401380ba088400284710026070c34c8933030605f40c4838900c61b7c03fc357122d018e11084710941004e110847303d60174002850300c606ec00982090b4213941754063800a00740e7405d803a0884002800d093a1714009401d803a00140f5822100fe04640068b0f030211cc0f1805d03b60a1c27d405d803a00140f5806303c6017408c8123157a035c110818108e613ea091c07f003a0704581407f922e000400e806300ba001408c822108e611c40f681e3042a01fc41f401d83820464006822108e611c4235800502462e7c02481310b020072098c4bd0255048e08c84930442078c0f581ed08e211cc0e08149001a001458781230c8a0902091c47108d6048c5838283050e004c1098183026105260028619029205b436c4119844211cc238846b03d6001412281cd0382140c2c0801d0b5a1c5c14a401d823200cc5cf872d00921f6400e8a44848b00140f6856b044211cc0f58001122e0d04190868d00de1f1a120c005008e1f1a11ec5db0f2908e6360864d04ca096c3c3422f801a073a10bc12900360c52035c06b053d05c615980a10b6903ee07d8b4b1665020e10b8082805f1fec017406582e20192052c171014902760b8809c811b05c4046404d82e201320a4c171029108ae0b88642843705c410d416782e2059a113c17107b9088e0b883de843f05c4462421d82e212c2041c171010508560b883ae842305c426b420b82e209f20f3c171042101fe0b8807e836305c40d841dd82e20f920a2c1710289075e0b8823c83a705c41ca41d182e2204a0d7c1710d4d06560b884dc832305c4445418f82e21a720c3c17111e105fe0b8851282f705c41c740e182e203820bbc171103d05d60b8863a82d705c4404415b82e21fba0aac1710e39054e0b886e682a305c4339414382e20ada09ac1710b15004e0b88012825f05c4221412b82e210ba093c1710269048e0b883ea820705c416540c782e20a9205bc171045d01ae1af8023804602dc035890f054e23ac0e4802080d7243c479857d0f52048c490885710be02dc23980c71142022414c88e10bd6178c1a2806b07fd02de0918103016e02240a1890e820723cc4938103121e048c49083bb0516068429a84590542026c45088df025e0d12081c8f3024e0ffa011c90f02a204ac0a887a911e615f409189210046215c42f847311420a6447085eb05ae178c1a2806b85460c6c5a788de8047054446a817102a213c40a9891711e601ac3d48925101e0bbc48d80a518d6291400281bf0bc20d241a2810305ca0c8c192802306e20f920a9caf905da203a0a8c7a911e615f40d08123124205c4493850d077605440a1812711c214d44d185eb08b2245c2f185e106920d1417682e506360c8c192880f07560e8457c836112360fac38e41518246022404d80b68287048c4908927077623cc0d088570716056c29a831b08b20d12063c8f30afa)))) (q (q (ReplayFast.packedGroup 6 0x156c40d836a8127001415383c7163e180c0eb827481070fdc075808281130b9416f803b0dda0fdc19280c1019902061548bb3010d01f601d8187122d00f623c803c80932e7c02280490002140c65184bb096a0f2c58b8b750c29019622d845d036a0f4a01ac0350631016e18c83170c520bcc1fb405380a621c41af876080a7016c029835f00c9016e02d805306be1d8a02dc05306be016a03bc4111676064a02dc07700fa0cec3b8874f00a61d94103805a80fb01f41af805280fb2cfc3b2405d80d20c62029c87300461db403e882f00a621f4021829915e217ac2d8800115f602243df805d041621e2029c0010eda01f4029882e80ef1d9403b876280fb01dc011406f80022e0a032c76f00861db42b9876104ce01bc3a782bd0bd61d94310876300ca0e7c03e876880cb1db43b182df0002028c0328c6f0ed501f616f876d0002019457d8c710126026410d406f8ede010c3b08267034201bc3b880010406008415387630bd2023c04a816916e6193c11584ab128a1da2037c06f0ede1d9402187610eda12b426782670c5e1da43b58065014e1d8a037c06f06be21ea037c06f06be1f5c438826b05de0e94446887700ba008c1dd8873014e21e2037c06f06be21c40218023099e01a422f887680df01bc1af882e80df00041af887310e2014e02e8053004501761af805c80cb0d6c1af876680bb0d7443a405b86be230414e835b0bd60da43b380bb0ed5014e460829d0bd60da405d8878809f007448b8615000219ac5b08017001a07a436f834306ae120c18d8323083210dc0a1804e803b007400685cd0002010c084801703d2070c02d800116c204a443f87f305460f142e589170c2a15841a181850636013e011835f00a5007621c81e900ba005c189804f05e600740e18175031a29144d689d9016206e202ec017009e0004094809300c9013e00b804e803b005c094866b003a013e3f285c6803b005c10c832b00c9005e0e68403002e0c2c0e5843b0386013c335801d01ce06340b583e702e9013e00b843b003a012e12e835f1789007600b801d0396070c0ef830b039a26b40258a1f14260d9a025c01d03d2072c4ec401b803604a200ec1cb002e081c18581cd003a00340e181f1015e03bc01d80c3009619ac03e817f00ba02a2025c1cd002e0c2c00e81c3040e07c40e5800d015e03bc02581d501020fda025c0c30076087c02e841e803b072c00b8207008600340e181e1156602bc25482df00de152c00e8b550332051c2ea401d8186049c2524017801a072c00b81cd025200740258687076d012e00b81cd0736010a00ec01d002e07340e58129026a291200ec1cd0396005c05780d70b9a025c00e82a300860e6c09484350e5229144fa810f102212b4526401d882e111c0a740178386100c1bb8017003a31fc0e981cb082a14cc01d81cd01ee126c19281b102b6153200ec1cb002e012c2998017039a007424d404b88620dec36f840306ee00ec0a8812f0a6e030c0c3872e802f0dec201837707220c1400b81d10a6600040e580ef082610fc09783230901005e20c80170722012c299804f01361452027c419002e072c1c8804f007607cc201837b000206bc1bb804300ae216455d8c8f0a0e198417f409d966e027209ac43b0086008c11e826506be02aa099c35f0f29013e21d81c3039a058c121804f0771049e14782528223297c0888a7681e707c420e828f102d0176476865a80b704b402e83db00b603ca08bc39d0201040e2d1828480cb0374149806518750406000834881e7211451f40ef9566010a023c0470085035e0af8042818318541908916815f04ec02140ab903202ac39b873d00860a640578747000203043a682f1076d03060608167076d030639e80d701561cdc057874702661d2c02184a701120004060834881af02bc3a380ab077a1cda057c0010e860edc05d88188157206403b873e8087010c0554021854e05a4039830111aa2aec01040ad961e003420940ab815a02bc44382b1015615d4270877b0f8e1de400080bb00ee0b7c458883b012603bc457846901e6035a077c2f3072e019418940d78f02186c050886e815b02bc44382b1015615d4270877b0f8e1de43c0819f00021f8c3ec83a501da02ec03b88b110761a9430d861f015a188a057c0ab0aea13843bd87c70ef21e040cf8001017601dc16f8c3d116220ec04988af08d204cc3528625015e1f8c1368c5f02020a4a057c78101de05c443740ab81ae02ac1d6833b116a1f1c3bc80af053a045a057c3ad01560cec45a877b0f8e1de4000812715e102ae3e380ab015e059c1d640af81ae15f41458781067202ac151888f054e20ec06b877b0f8e1de400086210b62040c1e4894715f502ae145877b0f8e1de43c0819f000222d405580af024f17ac05d807710760da445840af8316035a055c8b501ae0a2c3bd87c70ef21e04057813915e222bc2f586210b6201dc41d82a90782065c055831f166a22c2057c7c70ef202bc08bc077107502be06b828b0ef61f1c1e080af10c6268a081c5750d4a082c45840c981ca26b2021c35f00860eb43e382070ef21dec0b380bb0f0a1dfc06b80770ea21d5417840af98aa314c125810280870d7c3bc87c70ef60b7c02182f3187a2bb4288839706261dcc214805500ca045c057404386be00043bc87c70ef602ec3bf8043077a) (ReplayFast.packedGroup 6 0x19c0308503015a003c0238031006a140c24e8ca3061a10241e5828d028100c602182070006007c072800f003207041ff82251402280c1f989ef13fa053431a85f900c202b419d803301e227e401882d9139d00d624e8105048603140c1817d03120a1c1cc4033803e081c0018019038201846518503015a003c19d830d006e0f2c018844f0255007e00c8207000600d400f40159492292c1f98014803f010c103800f0006006419d801f015a04341ff803306e618440f0816c8067302c14d82990fa9007e00c801f040e000c281800f00d203e411789891646089c32484bb00ed007e103800318bd006610380430032000c00f80e5005709741af879c803f081c00c8003003e2d8c1344021935e044c528401f80b6291200dc99b026e172a00cc05d001e000c0c08c5f06f60ffc013806f04f1003e001800f01ca006403380690382140c00d801f05920fa4499849d0622056403480e502ca065406c401f84720d7c3f8401b80d20ecc28880508033003c00180e500d2012a007c31900060064281837b0036003a00cc31903be07a40018019009626b45248a4b143e27642ee83f300f50066001812906f6009c0834015935a29245228a4105b6290a007c10d019d001e4d68a41008228fa001c1c9002a003c003800300860ffc009c4f1086a004c01140158086001c0078003002a0ffc00c809100422ad455d81170c7100662d68614802b008c1ff8085086a004e14d8132800f077c0f480150006003c003801302ba0dec30a8be9012d001e0f481df001e008c0038019037e12240534019937229b42a18a02802b001c0df82750006003c150801e800f001c0928002800f0384001c01500320f1c00380030032010c068828b1836003c12b81bf005600e411681fb006500e62e985e9057208f2019c1df05521384291868d015100ae02b8094800700641e3801909c2003c011828b000e010c12b84350ada06fc13782ad00a600ac57285e90bca174c01789a1140628044f78233045a0fcc001823f06c900be011835f0156034c3ab402b804611e4156856d01961ff437d88b90dfa280c50089ef01da01ac0324019800e06fc007827500320a8c00fc0230c96203424f401980460d7c08a4007800e0056007804307fe03d414c823c800f003c0f481df000e004e1a48614800f001c007837b0c2a0ddc0f480dd023e01e44a9807d05460222003c26d002a004c08281e9002a06fc08480430066077c0034013802a00bc1368043070605bc0f481df002500561368273002a022c48f401584da09cc007801503d2077c204837516962c2405f84b70a7e14ec30a82e705d20fdc59b816b018e14740ee83a6802b003c02180990045003e0e48319001e0b8402f8039062e0b7c0f483ff03c206fc048803b008632b400a833b00320dd427c808f04de171c17a82f70422107c07e80b70555006600c80a500c500560488087002a01cc0bd401580b61122003c029186e005404d80071362297452f801f1462284401581fd007e16fc0db405f8632003c02182df05c606fc02f816d00de037c55d83ff03e201d420f80eb0b8d01d60ea833280bf017c1bd800f02c2057401d81bf017a0ad405183f717f209bc62a807e80bf003c02f840b131e0dd401d81bf05c60b8416f808502f613d425a84f9017a0fdc10882f505ee0d54046834c80bf00ec0df82df0086028c137891f0d86123c04e88188077003c07181a300be036c176800e806730dc55689a113de280c50089cf13f207d416c4019884629ea009c20509aa0ff4432801905b214942f882a915921232007c013001e01d416f8842801f210c00783ff00260dec2a582df05a5003e00981bf010210ac01d8083001e030c124894d03be14940498275046a00ca049c26d05462e5a041c00f00ae254c08d8082806700a461b80b105ba17d42e1809308c600ca049c111137100ee4218081002606fc01d80b506f6024a05ac01306f6004c08d8081085606fc4a98082816326c452c8a5d142219ec00140a994e2296c0d58a16812b00ec1bd809481030204421409b932e27545da89dc8103077c009837700f1004e0098842803f02a44fc401989aa0ff46118864802b26d450b8bb514b5004e00c8015010207840f480130072010c25c81a5010e007c16f83a8810f016c38f401387fe10240788b07097e09bc16f8bd90896213400940818136005400c81bf01020ffc1ba875501e22ecc0438837016226d204dc015003206fc0ef837500f2020625c80a280f30aa40408277136a29cc03c89e0802b010c04d83ff002a0064224854b0eaa20c40878452813707a455681df003206fc02180bb0146026c1378167016a05bc154808104ee26d453980798fb6289a00cc01916122d2c3348aaf018210241ff8103019a2f3459d807918ca0fda066c3ff16220b7c3a940c1803210245848669155e077c05f853b0a7e02f420484b707ee03ec06383a6817f2c2c154409b8136277a00ccaaf008600640f481df123e02ee1d88a3707fa123c1028865091201ea009c03900260ffa054c9dd14b616e451140a793c626dc50c823714510296295852e813b027408789ce8147016c50a8a6b14da26cc0f289de813b149c0878a0303ca27ba04dc49f024102661fe8489146d01fe052807e812f00ec06f83f702fe02740c340958502072c07482d1017e)) (q (ReplayFast.packedGroup 5 0x1c40bc400b800a001c001800900160cec00680110085003651e8021076d002e00280070002000c00481e903be002c44183b7135a276450f810d004a01b40078017001a04b42ff8a3e801f13840e7850313120dec007400b83d2001400380010006002c00b800d038604d409689ad147e276422a8a0c801700140018009000e014c1458043076e043406884d312ca077c0f480ad09c2066c00081cf0ade140c0dd801903f6069c63e818306f20b4400a800b04ca093409e88ef065204aa008c0130f89003e4418a3f1492055c52040058002001c0018009039a0014021802b023100160028009000e07040e684930002000c19d85030086003c02383ff109a1f1426980b90485003e0048b9f009201140f840058086001c004838703d2000c02a81c1000a012c26d8001149607345248123023a2832002c00700120e1c0f481c10006138426c80050022003c44140118382015409180ff081e2832002c00700120e1c0f48003000a220c01789f4800b134c4b28b810009003e0f48003131e090a003c00f0012001c021826300360cec008401b8006001c00083f50516003c003866901a2000c0988b0104c602b4029804300120b440fd8019009e09ea00cc02308f212ac1178231036617442e985af0bd217bc5958794801f07340038043000600242b7800f030200463e283fe801f002402181e90006001c0e08b03000a0154011809f06be0a7a003c0070012008c0e680430002000c17580110899001e0038009038600342e680170006010c0078b01000200643628615003607841a440198012001c001804e800f002400181cf0086003c000810905d6009c1bd8c3706f21fd4003802300220d7c3d540118046099c099400f800604a2002c1010c29000e00281cb0005002600481cd001d002600c80090022003c103800d003a03bc0e180c3003e07840798514803f010c00c800f002210ec10380170012003400e81c300a6007c3f380ef018610e421981f1009a07645f98b5104d1007e07781fb025a03245258a3d147e2834526801f11522d942958aff0142118416785f10bee11e41e783d108822b1c32081f7095e2e8c09f85c8803b003c0068009002202ba00cc0110012003c5808129001a03bc06184390386006406a8b3b02e9006600880ef001e005c0184009801e003400c80d1001e004421d8017040e077c0f48043038600740258029025a03245258a3f149a276450f80b3141a0b140d48585005a01b42fd803f00110076007801108760072018c16f06f9007e0648a3f0e12283200cc00f001a003c00b83848023072c007c019040e000c00f8011003e081c00180190382) (q (ReplayFast.packedGroup 1 0x1c0048729000a26b40008a4b0046066c02982b3147e0b141fd88a9063a17c42fd8597148a1c6c61a85eb0bca16bc01e803f00b2071c08580a115ba) (ReplayFast.packedGroup 0 0xe000c00480010016008c3948005002e1132002c0030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18785 : (runProg 6 (evenMask 217) (s18785,get4 s18785 0) p18785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h48 h82 h84 h86 h88 h90 h106 h108 h110 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s18785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5004 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1241,(R (R Z7050 u18 18) u82 82),Z1241,Z1241⟩,(R u113 Z2569 113),Z3661⟩,⟨⟨(R u65 Z237 65),(R (R Z5510 u90 90) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1494,Z7423,Z1494,Z1494⟩,(R (R Z2855 u87 87) u120 120),(R (R Z4010 u36 36) u72 72)⟩,⟨⟨(R u79 Z555 79),(R (R Z5724 u38 38) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1810,(R Z3120 u108 108),(R (R Z4520 u38 38) u96 96)⟩,⟨⟨(R u79 Z745 79),(R (R Z6226 u18 18) u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z4823 u72 72) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5034,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1295,(R (R Z7191 u18 18) u82 82),Z1295,Z1295⟩,(R u113 Z2634 113),Z3762⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u86 Z1534 86),(R Z7708 u110 110),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2953 113),Z4092⟩,⟨⟨Z608,(R (R Z5780 u36 36) u120 120),Z608,Z608⟩,Z1899,(R u127 Z3165 127),Z4676⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z6731 u18 18) u82 82),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R u48 Z2249 48),Z3397,(R (R (R Z4859 u36 36) u38 38) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5133,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1361,(R (R Z7229 u18 18) u82 82),Z1361,Z1361⟩,(R u49 Z2707 49),Z3823⟩,⟨⟨(R u65 Z437 65),(R Z5606 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1631 u24 24),Z3018,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u79 Z656 79),(R Z5867 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1972 u104 104) u110 110),Z3221,(R (R Z4742 u38 38) u72 72)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6826,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u48 Z2364 48),Z3506,(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5164 u38 38),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1401,(R (R Z7256 u18 18) u82 82),Z1401,Z1401⟩,(R (R Z2777 u22 22) u38 38),Z3878⟩,⟨⟨Z496,(R Z5671 u36 36),Z496,Z496⟩,(R u106 Z1752 106),Z3071,Z4462⟩,⟨⟨Z709,(R (R Z6102 u18 18) u82 82),Z709,Z709⟩,Z2083,(R u127 Z3257 127),(R (R (R Z4802 u72 72) u87 87) u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R u113 Z2531 113),Z3596,(R Z4973 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5012 u36 36) u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1274,(R Z7114 u110 110),Z1274,Z1274⟩,(R u113 Z2575 113),Z3697⟩,⟨⟨Z247,(R Z5519 u90 90),Z247,Z247⟩,⟨Z1499,Z7567,Z1499,Z1499⟩,(R u40 Z2871 40),(R Z4032 u72 72)⟩,⟨⟨Z565,(R Z5752 u96 96),Z565,Z565⟩,Z1817,Z3124,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u79 Z751 79),Z6490,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2191,Z3326,(R (R Z4828 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5054 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1304,(R (R Z7199 u18 18) u82 82),Z1304,Z1304⟩,Z2647,Z3767⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5556 u38 38) u90 90) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1549 u90 90) u96 96),Z7731,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2961,(R Z4110 u120 120)⟩,⟨⟨(R Z615 u108 108),(R (R Z5793 u38 38) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1907,Z3194,Z4690⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6749 u18 18) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2300,Z3434,(R (R (R Z4865 u36 36) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5138 u36 36) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,(R (R Z7235 u18 18) u82 82),Z1371,Z1371⟩,(R u113 Z2732 113),Z3848⟩,⟨⟨(R u65 Z449 65),(R (R Z5622 u38 38) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3031 63),(R (R Z4378 u90 90) u96 96)⟩,⟨⟨(R u79 Z660 79),(R (R Z5962 u18 18) u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1976 u104 104) u110 110),(R Z3227 u110 110),(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z6835 u110 110),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R u48 (R u40 Z2465 40) 48),Z3539,(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5192,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1410,(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),Z1410,Z1410⟩,(R u86 Z2788 86),Z3883⟩,⟨⟨(R Z506 u90 90),(R Z5684 u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,Z1761,Z3091,(R Z4470 u96 96)⟩,⟨⟨(R Z720 u110 110),(R (R Z6182 u18 18) u82 82),(R Z720 u110 110),(R Z720 u110 110)⟩,(R u106 Z2113 106),(R u127 Z3263 127),(R (R Z4807 u72 72) u87 87)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z6971,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,(R u113 Z2535 113),Z3616,(R Z4981 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5019 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1283 u90 90),(R (R Z7178 u18 18) u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2609 49),Z3733⟩,⟨⟨Z282,(R Z5531 u90 90),Z282,Z282⟩,⟨Z1504,(R Z7639 u110 110),Z1504,Z1504⟩,(R u49 Z2927 49),(R Z4048 u72 72)⟩,⟨⟨Z581,(R (R Z5759 u36 36) u38 38),Z581,Z581⟩,(R (R Z1865 u104 104) u108 108),(R u63 Z3140 63),(R (R Z4578 u36 36) u120 120)⟩,⟨⟨(R u15 Z759 15),(R Z6686 u108 108),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2229,Z3352,(R (R Z4840 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5103 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1313 u18 18),(R (R Z7217 u18 18) u82 82),(R Z1313 u18 18),(R Z1313 u18 18)⟩,(R u84 Z2682 84),Z3794⟩,⟨⟨(R u40 Z366 40),(R (R Z5578 u90 90) u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u63 (R u15 Z1572 15) 63),(R Z2989 u42 42),Z4138⟩,⟨⟨(R u15 Z621 15),(R (R Z5808 u38 38) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1920,Z3199,(R Z4722 u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6754 u18 18) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2342 u110 110),Z3456,(R (R Z4870 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5147 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R (R (R Z7243 u18 18) u82 82) u108 108),Z1390,Z1390⟩,(R u113 Z2743 113),Z3861⟩,⟨⟨Z459,(R Z5650 u120 120),Z459,Z459⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3050 127),(R Z4418 u90 90)⟩,⟨⟨Z689,Z5998,Z689,Z689⟩,(R Z2024 u104 104),(R u63 (R Z3247 u47 47) 63),(R (R Z4754 u72 72) u90 90)⟩,⟨⟨Z1038,Z6889,Z1038,Z1038⟩,(R u49 Z2518 49),Z3563,(R Z4918 u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1430,(R (R (R Z7287 u18 18) u82 82) u110 110),Z1430,Z1430⟩,(R u86 Z2798 86),(R Z3974 u72 72)⟩,⟨⟨(R u15 Z530 15),(R (R Z5711 u36 36) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1789 u36 36),Z3096,Z4494⟩,⟨⟨(R u15 Z726 15),(R (R Z6198 u18 18) u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2125,(R u63 Z3268 63),(R (R Z4812 u72 72) u87 87)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R Z7038 u18 18) u82 82),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,(R u113 Z2540 113),Z3632,(R Z4988 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5026 u38 38) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1289,(R (R Z7185 u18 18) u82 82),Z1289,Z1289⟩,(R u113 Z2623 113),Z3756⟩,⟨⟨(R u86 Z292 86),(R (R Z5540 u90 90) u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1512,(R Z7683 u110 110),Z1512,Z1512⟩,(R u113 Z2943 113),Z4072⟩,⟨⟨Z593,(R Z5767 u36 36),Z593,Z593⟩,(R (R Z1870 u104 104) u108 108),(R u127 Z3154 127),(R (R Z4610 u38 38) u120 120)⟩,⟨⟨(R u15 Z764 15),Z6719,(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2238 u108 108),Z3372,(R (R Z4851 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5109 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1349,(R (R Z7225 u18 18) u82 82),Z1349,Z1349⟩,(R u84 Z2689 84),Z3811⟩,⟨⟨(R u1 Z415 1),(R (R Z5598 u36 36) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1627 u24 24),(R u106 Z3003 106),(R Z4154 u38 38)⟩,⟨⟨(R u79 Z645 79),(R (R Z5815 u38 38) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1957,Z3208,(R (R Z4737 u72 72) u90 90)⟩,⟨⟨(R u84 Z951 84),(R (R Z6762 u18 18) u82 82),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2347,Z3467,(R Z4877 u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5156 u36 36),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1395,(R (R (R Z7252 u18 18) u82 82) u108 108),Z1395,Z1395⟩,Z2753,Z3868⟩,⟨⟨(R Z484 u42 42),(R (R Z5660 u96 96) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1735 u36 36) u38 38),(R u127 Z3061 127),(R Z4434 u38 38)⟩,⟨⟨Z695,Z6018,Z695,Z695⟩,Z2029,(R u127 Z3252 127),(R (R Z4759 u38 38) u72 72)⟩,⟨⟨(R u86 Z1059 86),(R (R Z6905 u18 18) u82 82),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u113 Z2527 113),Z3578,(R Z4966 u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5500 u87 87) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1452,(R (R Z7291 u18 18) u82 82),Z1452,Z1452⟩,(R u63 Z2815 63),(R Z3998 u72 72)⟩,⟨⟨(R u79 Z544 79),(R (R Z5717 u38 38) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1799,Z3110,Z4512⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R (R Z6216 u18 18) u82 82) u108 108),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R u106 Z2172 106),(R u63 (R u48 Z3272 48) 63),(R (R (R Z4817 u38 38) u72 72) u90 90)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7043 u18 18) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2546 49),Z3639,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5009 u96 96) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1259,(R (R Z7051 u18 18) u82 82),Z1259,Z1259⟩,(R u113 Z2570 113),Z3663⟩,⟨⟨(R u65 Z238 65),(R (R Z5511 u36 36) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1495,Z7436,Z1495,Z1495⟩,Z2860,(R (R Z4014 u38 38) u72 72)⟩,⟨⟨(R u79 Z556 79),(R (R Z5729 u96 96) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1812,(R Z3121 u108 108),(R Z4530 u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z6230 u18 18) u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R u106 Z2186 106) u108 108),Z3317,(R (R Z4824 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5044 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1298,(R (R Z7192 u18 18) u82 82),Z1298,Z1298⟩,(R u113 Z2635 113),Z3763⟩,⟨⟨(R u15 Z320 15),(R (R Z5550 u36 36) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1535 86),(R Z7724 u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2955 113),Z4098⟩,⟨⟨Z612,(R Z5782 u36 36),Z612,Z612⟩,Z1900,(R u127 Z3166 127),(R Z4682 u120 120)⟩,⟨⟨(R u79 Z785 79),Z6737,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2252,Z3413,(R (R Z4860 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5135 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,(R (R Z7232 u18 18) u82 82),Z1364,Z1364⟩,(R u49 Z2719 49),Z3832⟩,⟨⟨(R u65 Z440 65),(R Z5607 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1659,(R u63 Z3024 63),(R Z4364 u87 87)⟩,⟨⟨(R u79 Z657 79),(R Z5872 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1973 u104 104),(R Z3224 u110 110),(R Z4743 u72 72)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6827,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3517,(R (R Z4901 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5169 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1404,(R (R (R Z7260 u18 18) u82 82) u108 108),Z1404,Z1404⟩,(R (R Z2778 u22 22) u38 38),Z3879⟩,⟨⟨(R u106 Z498 106),(R Z5674 u38 38),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u106 Z1753 106),Z3085,Z4464⟩,⟨⟨Z714,Z6118,Z714,Z714⟩,(R Z2107 u42 42),(R u127 Z3259 127),(R (R (R Z4803 u36 36) u72 72) u87 87)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6914 u18 18) u82 82),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R u113 Z2532 113),Z3613,(R (R Z4976 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5013 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1277,(R (R Z7173 u18 18) u82 82),Z1277,Z1277⟩,Z2594,Z3719⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5521 u90 90) u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1500,Z7585,Z1500,Z1500⟩,(R Z2881 u24 24),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z574,(R (R Z5753 u36 36) u38 38),Z574,Z574⟩,Z1847,(R u63 Z3125 63),(R Z4546 u96 96)⟩,⟨⟨(R u79 Z752 79),(R Z6518 u110 110),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2193,Z3327,(R (R Z4829 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5055 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,(R (R Z7201 u18 18) u82 82),Z1307,Z1307⟩,(R (R Z2670 u20 20) u36 36),Z3773⟩,⟨⟨(R u40 Z357 40),(R (R Z5558 u38 38) u90 90),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1553,(R (R Z7844 u108 108) u110 110),Z1553,Z1553⟩,Z2965,Z4114⟩,⟨⟨(R Z616 u108 108),(R Z5794 u38 38),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1913,Z3195,Z4692⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6751 u18 18) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2316 u47 47),Z3437,(R (R Z4866 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5139 u38 38) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R (R Z7236 u18 18) u82 82),Z1382,Z1382⟩,(R u113 Z2733 113),Z3854⟩,⟨⟨(R u65 Z450 65),(R Z5623 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3037 63),(R (R Z4386 u38 38) u90 90)⟩,⟨⟨Z669,Z5970,Z669,Z669⟩,Z1977,(R Z3228 u110 110),(R Z4749 u72 72)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z6875 u108 108),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,(R u48 (R Z2477 u47 47) 48),Z3553,(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5419 u87 87) u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1413,(R (R (R Z7284 u18 18) u82 82) u108 108),Z1413,Z1413⟩,(R u86 Z2789 86),Z3885⟩,⟨⟨Z512,Z5701,Z512,Z512⟩,Z1765,Z3092,(R Z4478 u38 38)⟩,⟨⟨(R Z721 u110 110),(R (R Z6186 u18 18) u82 82),(R Z721 u110 110),(R Z721 u110 110)⟩,(R u106 Z2115 106),(R u63 Z3265 63),(R (R Z4808 u72 72) u87 87)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z6978 u110 110),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,(R u113 Z2536 113),Z3618,(R Z4982 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5020 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1285 u90 90),(R (R Z7179 u18 18) u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2610 49),Z3735⟩,⟨⟨(R u86 Z283 86),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1506,Z7640,Z1506,Z1506⟩,(R u49 Z2930 49),(R Z4064 u87 87)⟩,⟨⟨Z585,(R (R Z5760 u36 36) u38 38),Z585,Z585⟩,(R (R Z1866 u104 104) u108 108),(R u127 Z3151 127),(R Z4584 u36 36)⟩,⟨⟨(R u15 Z760 15),Z6706,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2230,Z3353,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5104 u90 90) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1314 u18 18),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R u84 Z2683 84),Z3795⟩,⟨⟨(R Z374 u24 24),(R (R Z5584 u90 90) u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,(R u63 (R u15 Z1573 15) 63),(R Z2990 u42 42),Z4142⟩,⟨⟨(R u15 Z622 15),(R Z5809 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1922,Z3200,(R Z4726 u120 120)⟩,⟨⟨Z917,(R (R (R Z6759 u18 18) u82 82) u108 108),Z917,Z917⟩,(R Z2343 u110 110),Z3458,(R (R (R Z4873 u38 38) u72 72) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z5151 u36 36),Z139,Z139⟩,⟨Z1392,(R (R (R Z7244 u18 18) u82 82) u110 110),Z1392,Z1392⟩,(R u113 Z2744 113),Z3863⟩,⟨⟨Z471,(R (R Z5653 u36 36) u96 96),Z471,Z471⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3051 127),(R Z4420 u90 90)⟩,⟨⟨Z690,Z6006,Z690,Z690⟩,(R Z2025 u104 104),(R u127 Z3248 127),(R Z4756 u72 72)⟩,⟨⟨(R Z1048 u22 22),(R Z6896 u108 108),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2524 49),Z3566,Z4919⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5478 u38 38) u87 87) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1440 84),(R (R (R Z7288 u18 18) u82 82) u110 110),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u86 Z2799 86),(R Z3978 u72 72)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1796,Z3099,(R Z4502 u120 120)⟩,⟨⟨(R u15 Z729 15),(R (R Z6202 u18 18) u82 82),(R u15 Z729 15),(R u15 Z729 15)⟩,Z2135,(R u63 Z3269 63),(R (R Z4813 u72 72) u90 90)⟩,⟨⟨Z1141,(R (R Z7040 u18 18) u82 82),Z1141,Z1141⟩,(R u49 Z2542 49),Z3633,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5027 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1291,(R (R Z7186 u18 18) u82 82),Z1291,Z1291⟩,(R u113 Z2624 113),Z3758⟩,⟨⟨(R u86 Z293 86),(R (R Z5541 u90 90) u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1513,(R Z7684 u110 110),Z1513,Z1513⟩,(R u113 Z2946 113),Z4076⟩,⟨⟨Z594,(R (R Z5776 u36 36) u120 120),Z594,Z594⟩,Z1871,(R u127 Z3162 127),(R Z4618 u38 38)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z6720,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R Z2240 u108 108),Z3375,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5112 u90 90) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1350,(R (R Z7226 u18 18) u82 82),Z1350,Z1350⟩,(R u84 Z2693 84),Z3813⟩,⟨⟨(R u1 Z423 1),(R (R Z5599 u38 38) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1628 u24 24),(R u106 Z3005 106),Z4158⟩,⟨⟨(R u79 Z646 79),(R Z5835 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1960,Z3210,(R Z4738 u72 72)⟩,⟨⟨(R u84 Z952 84),(R (R Z6763 u18 18) u82 82),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u48 Z2351 48),Z3498,(R Z4881 u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5160 u38 38),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1397,(R (R (R Z7253 u18 18) u82 82) u110 110),Z1397,Z1397⟩,Z2755,Z3873⟩,⟨⟨Z486,(R Z5661 u96 96),Z486,Z486⟩,(R (R Z1736 u36 36) u42 42),(R u127 Z3062 127),Z4446⟩,⟨⟨Z702,Z6022,Z702,Z702⟩,(R u48 (R u40 Z2038 40) 48),(R u127 Z3253 127),(R Z4760 u72 72)⟩,⟨⟨Z1069,(R (R Z6906 u18 18) u82 82),Z1069,Z1069⟩,(R u113 Z2528 113),Z3579,(R (R Z4968 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5506 u87 87) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1464,(R (R Z7292 u18 18) u82 82),Z1464,Z1464⟩,(R u63 Z2826 63),(R Z4002 u72 72)⟩,⟨⟨(R u79 Z545 79),(R (R Z5719 u38 38) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1800,Z3112,(R (R Z4513 u36 36) u96 96)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2182 106),(R u63 Z3273 63),(R (R Z4818 u72 72) u90 90)⟩,⟨⟨Z1235,(R (R Z7045 u18 18) u82 82),Z1235,Z1235⟩,(R u49 Z2547 49),Z3641,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5010 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1261,(R (R Z7052 u18 18) u82 82),Z1261,Z1261⟩,(R u113 Z2572 113),Z3668⟩,⟨⟨(R u65 Z239 65),(R (R Z5512 u38 38) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1496,(R Z7440 u110 110),Z1496,Z1496⟩,(R u40 Z2862 40),(R Z4026 u72 72)⟩,⟨⟨(R u79 Z557 79),(R Z5730 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1814,(R Z3122 u108 108),(R Z4534 u96 96)⟩,⟨⟨(R u79 Z748 79),(R Z6474 u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R (R u106 Z2188 106) u108 108) u110 110),Z3318,(R (R Z4825 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5048 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1300,(R (R (R Z7197 u18 18) u82 82) u108 108),Z1300,Z1300⟩,(R u113 Z2636 113),Z3764⟩,⟨⟨(R u79 Z341 79),(R (R Z5553 u38 38) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1536,(R Z7725 u108 108),Z1536,Z1536⟩,(R u113 Z2956 113),Z4100⟩,⟨⟨(R Z613 u108 108),(R (R Z5786 u36 36) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1901,Z3177,Z4686⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z6744 u110 110),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,(R u48 Z2261 48),Z3418,(R (R Z4862 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5136,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1366,(R (R (R Z7233 u18 18) u82 82) u108 108),Z1366,Z1366⟩,(R u113 Z2727 113),Z3842⟩,⟨⟨(R u65 Z446 65),(R Z5615 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3025 63),(R Z4370 u90 90)⟩,⟨⟨(R u79 Z658 79),Z5954,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1974 u104 104) u110 110),Z3225,(R Z4745 u72 72)⟩,⟨⟨(R u84 Z1004 84),Z6831,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u127 (R u79 Z2446 79) 127),Z3524,(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨Z182,(R Z5184 u120 120),Z182,Z182⟩,⟨Z1406,(R (R (R Z7267 u18 18) u82 82) u108 108),Z1406,Z1406⟩,(R (R Z2779 u22 22) u38 38),Z3880⟩,⟨⟨(R u106 Z500 106),(R Z5678 u38 38),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u106 Z1755 106),Z3086,Z4466⟩,⟨⟨Z718,(R (R Z6170 u18 18) u82 82),Z718,Z718⟩,(R u106 Z2110 106),(R u127 Z3260 127),(R (R (R Z4804 u38 38) u72 72) u87 87)⟩,⟨⟨(R u86 Z1110 86),(R (R Z6916 u18 18) u82 82),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u113 Z2533 113),Z3614,(R Z4977 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5015 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1280,(R (R Z7176 u18 18) u82 82),Z1280,Z1280⟩,(R u49 Z2597 49),Z3722⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5522 u36 36) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1501,Z7586,Z1501,Z1501⟩,(R u49 Z2920 49),(R Z4042 u72 72)⟩,⟨⟨Z579,(R (R Z5755 u36 36) u38 38),Z579,Z579⟩,Z1848,(R u63 Z3127 63),(R Z4550 u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z6582 u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2212 u47 47),Z3328,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5056,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1309 u18 18),(R (R Z7215 u18 18) u82 82),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R (R Z2671 u20 20) u36 36),Z3774⟩,⟨⟨(R u40 Z360 40),(R (R Z5563 u90 90) u120 120),(R u40 Z360 40),(R u40 Z360 40)⟩,(R u63 (R u15 Z1563 15) 63),Z2978,Z4116⟩,⟨⟨(R Z617 u108 108),(R Z5802 u38 38),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1918,Z3196,(R Z4700 u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6752 u18 18) u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z2318 u47 47),Z3451,(R (R Z4867 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5145 u96 96) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,(R (R Z7237 u18 18) u82 82),Z1388,Z1388⟩,(R u113 Z2738 113),Z3858⟩,⟨⟨(R u65 Z452 65),(R Z5624 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3045 127),(R Z4400 u90 90)⟩,⟨⟨Z671,Z5982,Z671,Z671⟩,(R u40 Z1978 40),(R Z3229 u110 110),(R Z4750 u72 72)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z6878 u110 110),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R u49 Z2510 49),Z3555,(R Z4912 u38 38)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5421 u36 36) u87 87) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1428 84),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2796,Z3886⟩,⟨⟨(R u15 Z518 15),Z5707,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1783,Z3093,Z4482⟩,⟨⟨(R Z722 u110 110),(R (R Z6190 u18 18) u82 82),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u106 Z2116 106),(R u63 Z3266 63),(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6988 u110 110),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R u113 Z2537 113),Z3619,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5023 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z7183 u18 18) u82 82) u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2621 113),Z3739⟩,⟨⟨(R u86 Z290 86),(R (R (R Z5533 u38 38) u90 90) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1507,Z7641,Z1507,Z1507⟩,(R u49 Z2932 49),(R Z4068 u90 90)⟩,⟨⟨Z588,(R Z5763 u36 36),Z588,Z588⟩,(R Z1868 u108 108),(R u127 Z3152 127),(R Z4588 u36 36)⟩,⟨⟨(R u15 Z761 15),Z6713,(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2236 u108 108),Z3357,(R (R (R Z4849 u36 36) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5105 u36 36) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,(R (R (R Z7223 u18 18) u82 82) u110 110),Z1341,Z1341⟩,Z2687,Z3799⟩,⟨⟨Z406,(R (R Z5585 u90 90) u120 120),Z406,Z406⟩,(R u127 (R u79 Z1595 79) 127),(R u106 Z2994 106),(R Z4146 u96 96)⟩,⟨⟨(R u15 Z630 15),(R Z5810 u38 38),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1923,Z3201,(R Z4728 u120 120)⟩,⟨⟨Z935,(R (R (R Z6760 u18 18) u82 82) u110 110),Z935,Z935⟩,(R Z2344 u110 110),Z3460,(R (R Z4874 u38 38) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5152 u36 36),Z141,Z141⟩,⟨Z1393,(R (R Z7245 u18 18) u82 82),Z1393,Z1393⟩,(R u113 Z2745 113),Z3864⟩,⟨⟨(R Z481 u42 42),(R (R Z5654 u38 38) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),(R u127 Z3056 127),Z4422⟩,⟨⟨Z691,(R Z6010 u108 108),Z691,Z691⟩,(R Z2027 u104 104),(R u127 Z3249 127),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u86 Z1057 86),(R (R Z6901 u18 18) u82 82),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u113 Z2525 113),Z3572,Z4920⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5485 u87 87) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z7289 u18 18) u82 82) u110 110),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R Z2800 u120 120),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z539 79),(R (R Z5715 u36 36) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1797,Z3101,Z4508⟩,⟨⟨(R u15 Z731 15),(R (R Z6210 u18 18) u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u106 Z2170 106),(R u63 (R u48 Z3270 48) 63),(R (R (R Z4815 u72 72) u90 90) u96 96)⟩,⟨⟨Z1142,(R (R Z7041 u18 18) u82 82),Z1142,Z1142⟩,(R u49 Z2543 49),Z3635,(R Z4991 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5028 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1292,(R (R Z7189 u18 18) u82 82),Z1292,Z1292⟩,(R u113 Z2632 113),Z3759⟩,⟨⟨(R Z295 u72 72),(R (R (R Z5542 u36 36) u38 38) u90 90),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1516,Z7687,Z1516,Z1516⟩,(R u113 Z2947 113),(R Z4078 u96 96)⟩,⟨⟨Z602,(R Z5777 u36 36),Z602,Z602⟩,(R Z1894 u38 38),(R u127 Z3163 127),Z4628⟩,⟨⟨(R u15 Z766 15),(R Z6727 u110 110),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2241,Z3378,(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5114 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1355,(R (R Z7227 u18 18) u82 82),Z1355,Z1355⟩,(R Z2694 u120 120),Z3816⟩,⟨⟨(R u1 Z426 1),(R Z5600 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1629,(R u106 Z3008 106),Z4170⟩,⟨⟨(R u79 Z647 79),(R Z5836 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1969,Z3214,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R Z969 u87 87),Z6807,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u48 Z2352 48),Z3500,(R Z4882 u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5162 u38 38) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1398,(R (R Z7254 u18 18) u82 82),Z1398,Z1398⟩,Z2764,Z3874⟩,⟨⟨(R u106 Z489 106),(R Z5662 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1737 u38 38) u42 42),(R u127 Z3063 127),Z4450⟩,⟨⟨Z703,Z6026,Z703,Z703⟩,(R u48 (R u40 Z2039 40) 48),(R u127 Z3254 127),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R Z1075 u87 87),(R (R Z6907 u18 18) u82 82),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u113 Z2529 113),Z3589,(R (R Z4969 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5507 u87 87) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1465,Z7332,Z1465,Z1465⟩,(R u127 Z2846 127),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1808,(R Z3118 u108 108),(R (R Z4515 u36 36) u96 96)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R (R u106 Z2183 106) u108 108) u110 110),(R u63 (R u48 Z3274 48) 63),(R (R Z4820 u72 72) u90 90)⟩,⟨⟨Z1236,(R (R (R Z7048 u18 18) u82 82) u108 108),Z1236,Z1236⟩,(R u49 Z2549 49),Z3642,(R (R Z5002 u36 36) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5011 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1273,Z7107,Z1273,Z1273⟩,(R u113 Z2573 113),Z3670⟩,⟨⟨Z244,(R (R Z5518 u90 90) u120 120),Z244,Z244⟩,⟨Z1497,Z7443,Z1497,Z1497⟩,Z2870,(R Z4030 u72 72)⟩,⟨⟨Z562,(R (R Z5750 u96 96) u120 120),Z562,Z562⟩,Z1815,(R Z3123 u108 108),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u79 Z749 79),Z6482,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2189,Z3320,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5049,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1301,(R (R (R Z7198 u18 18) u82 82) u110 110),Z1301,Z1301⟩,Z2645,Z3765⟩,⟨⟨(R u79 Z344 79),(R (R Z5554 u38 38) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1546 86),(R Z7726 u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2958 113),Z4104⟩,⟨⟨(R Z614 u108 108),(R (R Z5787 u36 36) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1905,Z3182,Z4688⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6745,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2295,Z3420,(R (R Z4863 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5137,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1370,(R (R (R Z7234 u18 18) u82 82) u110 110),Z1370,Z1370⟩,(R u113 Z2731 113),Z3847⟩,⟨⟨(R u65 Z447 65),(R Z5619 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3030 63),(R Z4374 u90 90)⟩,⟨⟨(R u79 Z659 79),Z5958,(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z1975 u110 110),(R Z3226 u110 110),(R Z4746 u72 72)⟩,⟨⟨(R u84 Z1005 84),(R Z6834 u108 108),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u127 (R u79 Z2447 79) 127),Z3536,Z4909⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5191 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1407,(R (R (R Z7278 u18 18) u82 82) u108 108),Z1407,Z1407⟩,Z2787,Z3881⟩,⟨⟨(R u106 Z503 106),(R Z5679 u38 38),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u106 Z1756 106),Z3087,Z4468⟩,⟨⟨(R Z719 u110 110),(R (R Z6174 u18 18) u82 82),(R Z719 u110 110),(R Z719 u110 110)⟩,(R u106 Z2112 106),(R u127 Z3261 127),(R (R Z4805 u72 72) u87 87)⟩,⟨⟨(R u86 Z1111 86),Z6960,(R u86 Z1111 86),(R u86 Z1111 86)⟩,(R u113 Z2534 113),Z3615,(R Z4980 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5018 u36 36) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1282 u90 90),(R (R Z7177 u18 18) u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2598 49),Z3724⟩,⟨⟨(R u86 Z281 86),(R (R Z5529 u90 90) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1503,(R Z7638 u108 108),Z1503,Z1503⟩,(R u49 Z2921 49),(R Z4046 u72 72)⟩,⟨⟨Z580,(R (R (R Z5758 u36 36) u38 38) u120 120),Z580,Z580⟩,Z1860,(R u63 Z3128 63),(R Z4568 u36 36)⟩,⟨⟨(R u79 Z757 79),(R Z6678 u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2214 u47 47),Z3351,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5099 u87 87) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1310 u18 18),(R (R Z7216 u18 18) u82 82),(R Z1310 u18 18),(R Z1310 u18 18)⟩,Z2681,Z3793⟩,⟨⟨Z364,(R (R Z5574 u90 90) u120 120),Z364,Z364⟩,(R u63 (R u15 Z1569 15) 63),(R Z2986 u42 42),(R Z4134 u90 90)⟩,⟨⟨Z618,(R Z5805 u38 38),Z618,Z618⟩,Z1919,Z3197,Z4704⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6753 u18 18) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2319 u47 47),Z3452,(R (R Z4868 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5146 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,(R (R Z7238 u18 18) u82 82),Z1389,Z1389⟩,(R u113 Z2739 113),Z3860⟩,⟨⟨Z455,Z5630,Z455,Z455⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3049 127),(R (R Z4410 u90 90) u120 120)⟩,⟨⟨Z688,Z5994,Z688,Z688⟩,Z2015,(R u63 Z3241 63),(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R Z6884 u18 18) u82 82),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,(R u49 Z2514 49),Z3560,Z4915⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1429 84),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u86 Z2797 86),Z3923⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1788 u36 36),Z3094,Z4490⟩,⟨⟨(R Z723 u110 110),(R (R Z6194 u18 18) u82 82),(R Z723 u110 110),(R Z723 u110 110)⟩,(R u106 Z2119 106),(R u63 (R u48 Z3267 48) 63),(R (R Z4811 u72 72) u87 87)⟩,⟨⟨(R u86 Z1122 86),(R (R Z7037 u18 18) u82 82),(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R u113 Z2538 113),Z3620,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5024 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1287,(R (R (R Z7184 u18 18) u82 82) u110 110),Z1287,Z1287⟩,(R u113 Z2622 113),Z3741⟩,⟨⟨Z291,(R (R (R Z5539 u90 90) u96 96) u120 120),Z291,Z291⟩,⟨Z1510,Z7642,Z1510,Z1510⟩,(R u113 Z2940 113),Z4070⟩,⟨⟨Z590,(R (R Z5765 u36 36) u120 120),Z590,Z590⟩,(R (R Z1869 u104 104) u108 108),(R u127 Z3153 127),(R Z4598 u38 38)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z6714 u18 18) u82 82),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R Z2237 u108 108),Z3359,(R (R (R Z4850 u38 38) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5106 u38 38) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1343,(R (R Z7224 u18 18) u82 82),Z1343,Z1343⟩,(R u84 Z2688 84),Z3800⟩,⟨⟨(R u1 Z414 1),(R Z5587 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u127 (R u79 Z1598 79) 127),(R u106 Z2997 106),(R Z4152 u36 36)⟩,⟨⟨(R u15 Z634 15),(R (R Z5814 u38 38) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1956,Z3203,(R Z4733 u72 72)⟩,⟨⟨(R Z941 u20 20),(R (R Z6761 u18 18) u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2345 u110 110),Z3465,(R (R Z4875 u38 38) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5154 u36 36) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1394,(R (R Z7247 u18 18) u82 82),Z1394,Z1394⟩,Z2750,Z3866⟩,⟨⟨(R Z483 u42 42),(R Z5658 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),(R u127 Z3057 127),(R Z4426 u96 96)⟩,⟨⟨Z694,(R Z6014 u110 110),Z694,Z694⟩,(R Z2028 u104 104),(R u127 Z3250 127),(R (R Z4758 u36 36) u72 72)⟩,⟨⟨(R u86 Z1058 86),(R (R Z6904 u18 18) u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u113 Z2526 113),Z3575,(R (R Z4963 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5496 u87 87) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1447,(R (R Z7290 u18 18) u82 82),Z1447,Z1447⟩,(R u63 Z2814 63),(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u79 Z543 79),(R (R Z5716 u36 36) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1798,Z3108,Z4510⟩,⟨⟨(R u15 Z732 15),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u106 Z2171 106),(R u63 Z3271 63),(R (R (R Z4816 u36 36) u72 72) u90 90)⟩,⟨⟨(R Z1153 u24 24),(R (R Z7042 u18 18) u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2544 49),Z3637,(R Z4993 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5033 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1294,(R (R Z7190 u18 18) u82 82),Z1294,Z1294⟩,(R u113 Z2633 113),Z3760⟩,⟨⟨Z300,(R (R Z5545 u36 36) u90 90),Z300,Z300⟩,⟨Z1519,(R Z7707 u108 108),Z1519,Z1519⟩,(R u113 Z2952 113),(R Z4084 u36 36)⟩,⟨⟨Z603,(R Z5778 u36 36),Z603,Z603⟩,(R Z1896 u38 38),(R u127 Z3164 127),Z4644⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6728,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u48 Z2248 48),Z3380,(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5127 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,(R (R Z7228 u18 18) u82 82),Z1356,Z1356⟩,(R u49 Z2706 49),Z3817⟩,⟨⟨(R u65 Z434 65),(R (R Z5605 u96 96) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1630 u24 24),(R Z3013 u90 90),(R Z4178 u120 120)⟩,⟨⟨(R u79 Z648 79),(R Z5860 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1971 u104 104) u110 110),Z3216,(R (R Z4741 u36 36) u72 72)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6825 u110 110),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,Z2358,Z3505,(R (R Z4891 u72 72) u120 120)⟩⟩,⟨⟨⟨Z176,(R Z5163 u38 38),Z176,Z176⟩,⟨Z1400,(R (R Z7255 u18 18) u82 82),Z1400,Z1400⟩,(R (R Z2776 u22 22) u38 38),Z3875⟩,⟨⟨(R u106 Z492 106),(R (R Z5669 u36 36) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u106 Z1749 106),Z3068,(R Z4458 u120 120)⟩,⟨⟨Z708,(R (R Z6034 u18 18) u82 82),Z708,Z708⟩,(R u48 (R u40 Z2050 40) 48),(R u127 Z3256 127),(R Z4767 u72 72)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R u113 Z2530 113),Z3595,(R (R Z4970 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5509 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1470,Z7352,Z1470,Z1470⟩,(R u127 Z2849 127),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u79 Z551 79),(R (R Z5723 u38 38) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1809,Z3119,(R (R Z4518 u38 38) u96 96)⟩,⟨⟨(R u79 Z744 79),(R (R Z6222 u18 18) u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R (R u106 Z2184 106) u108 108) u110 110),(R u127 Z3291 127),(R (R Z4821 u72 72) u90 90)⟩,⟨⟨Z1239,(R (R (R Z7049 u18 18) u82 82) u110 110),Z1239,Z1239⟩,(R u113 Z2568 113),Z3644,(R (R Z5003 u38 38) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18785 ok18785)
