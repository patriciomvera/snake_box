import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s16970 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 105560632983592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 801717702841729036) (lf 31338833174537) (lf 31338833174537)) (lf 8929206034056095482002) (lf 3227941)) (node (node (lf 11476787339) (lf 7600923345159537033262) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 7674692292762348781588) (lf 64325524299827) (lf 64325524299827)) (lf 1827035) (lf 3457393)) (node (node (lf 83418980840614172431630340) (lf 860290892853379092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504349) (lf 7674755353052736733222) (lf 33539064504349) (lf 33539064504349)) (lf 7852679251) (lf 1335408)) (node (node (lf 86441664369572614215221262) (lf 1004417079669555274) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 8707746009480191049784) (lf 981897982089117834) (lf 981897982089117834)) (lf 141304224719085) (lf 12482723864))) (node (node (node (lf 1409359877) (lf 123156980039726) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422562) (lf 7231970430594467725324) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 51132995510293) (lf 3424565)) (node (node (lf 1171471) (lf 116555749425204) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 6936723459416915230756) (lf 31339772796967) (lf 31339772796967)) (lf 1990891) (lf 3539327)) (node (node (lf 12282159239) (lf 882810541331480612) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198940) (lf 882806686598234160) (lf 138551150198940) (lf 138551150198940)) (lf 13724936101522781798484) (lf 954876383787122766)) (node (node (lf 2214830097) (lf 6567707497755597504520) (lf 2214830097) (lf 2214830097)) (node (lf 5436383245) (lf 909834883042984004) (lf 5436383245) (lf 5436383245)) (lf 2056439) (lf 1008919572671741976))) (node (node (node (lf 13221798021) (lf 12214730806) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 6125057704176870785044) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1108007568553951382) (lf 3178821)) (node (node (lf 44533509398537) (lf 1008919573745631310) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558581) (lf 9002812838871671652388) (lf 35737953558581) (lf 35737953558581)) (lf 15906726091) (lf 105564055535640)) (node (node (lf 14698127515) (lf 882810541734133802) (lf 14698127515) (lf 14698127515)) (node (lf 106115557171361) (lf 1098986069003108400) (lf 106115557171361) (lf 106115557171361)) (lf 2023669) (lf 7822122127965194256400)) (node (node (lf 303139) (lf 7674593206973476683784) (lf 303139) (lf 303139)) (lf 8781650092566125297806) (lf 17249050849) (lf 138548935098396))) (node (node (node (lf 22541666230281) (lf 14227996756) (lf 22541666230281) (lf 22541666230281)) (node (lf 92484965266054652776169490) (lf 846758097833033748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 53332555816989) (lf 3342675)) (node (node (lf 5570207763) (lf 105012756086796) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 9002947946860493013028) (lf 103916399648939) (lf 103916399648939)) (lf 1957999) (lf 102265520603176)) (node (node (lf 86322065875085) (lf 882810542942093372) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1099008059235991600) (lf 1630279) (lf 1630279)) (lf 16846315739) (lf 927820695592353808)) (node (node (lf 1368103) (lf 9002839845076273135624) (lf 1368103) (lf 1368103)) (lf 123709085573265) (lf 3522833) (lf 14227767336)))) (node (node (node (node (lf 1335429) (lf 116555749425192) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 909804095509233676) (lf 31339370061833) (lf 31339370061833)) (lf 7852433491) (lf 3162407)) (node (node (lf 13624500363) (lf 954858786031042606) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 7748515297854340235284) (lf 33538930286629) (lf 33538930286629)) (lf 6510321745) (lf 3277173)) (node (node (lf 85771907383428) (lf 1004413777510744084) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311925) (lf 1098971775351783466) (lf 68723839311925) (lf 68723839311925)) (lf 7718199347) (lf 100066497314868)) (node (node (lf 1564833) (lf 122609505894480) (lf 1564833) (lf 1564833)) (node (lf 5436432453) (lf 936849883737489464) (lf 5436432453) (lf 5436432453)) (lf 1153060609606975724) (lf 14362001432))) (node (node (node (lf 2483200005) (lf 12482723892) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7674728317161321299980) (lf 1433647) (lf 1433647)) (lf 134704470319253) (lf 3506487)) (node (node (lf 9731956875) (lf 123152819290164) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 8707610890496253411364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990819) (lf 819744752043212816)) (node (node (lf 31337759285257) (lf 936853736860024868) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 1062950674377408560) (lf 516155) (lf 516155)) (lf 13724936101521842143284) (lf 981901280086278228)) (node (node (lf 4362346521) (lf 738665108900970504) (lf 4362346521) (lf 4362346521)) (node (lf 7315628101) (lf 8707800059272789360708) (lf 7315628101) (lf 7315628101)) (lf 2023615) (lf 123152819290136))) (node (node (node (lf 4764803079) (lf 117660629778496) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688745) (lf 6936714443421567451156) (lf 62125695688745) (lf 62125695688745)) (lf 6510272537) (lf 3342661)) (node (node (lf 114908697059469) (lf 1008923971792142422) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558553) (lf 7674674287159932289060) (lf 35737953558553) (lf 35737953558553)) (lf 16846250187) (lf 117660831105048)) (node (node (lf 14698373275) (lf 105015977410608) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 936859778536783920) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 17248985273) (lf 95667175669776)) (node (node (lf 1351843) (lf 828737101985349640) (lf 1351843) (lf 1351843)) (lf 6510223439) (lf 17248821441) (lf 1134992876326256668))) (node (node (node (lf 9731907719) (lf 14362214486) (lf 9731907719) (lf 9731907719)) (node (lf 133602945163411) (lf 1062930883168043028) (lf 133602945163411) (lf 133602945163411)) (lf 6510321749) (lf 3408225)) (node (node (lf 12013707411) (lf 1004410478438940684) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 846767993437683750) (lf 102816351084699) (lf 102816351084699)) (lf 16040943823) (lf 1335348)) (node (node (lf 103914654638229) (lf 1004413780731969604) (lf 103914654638229) (lf 103914654638229)) (node (lf 14430101703) (lf 9002893911361545863218) (lf 14430101703) (lf 14430101703)) (lf 16846119099) (lf 95660598951960)) (node (node (lf 88859811120685952419553314) (lf 8707773004689676255240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 50033618231379) (lf 3326229) (lf 917544)))) (node (node (node (node (lf 1335431) (lf 1135030259721961512) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1098955282677366796) (lf 58827831894059) (lf 58827831894059)) (lf 46734814781461) (lf 3457321)) (node (node (lf 86321394720907) (lf 954863182198259764) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 7748542319452104507412) (lf 64325255864357) (lf 64325255864357)) (lf 140752589668512) (lf 3187075)) (node (node (lf 954848892909928580) (lf 1062954525352886292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11658900734477227950108) (lf 828760191729549360) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16577880243) (lf 954863187500105782)) (node (node (lf 1564827) (lf 129757338239068) (lf 1564827) (lf 1564827)) (node (lf 6241738821) (lf 9003074058645175894072) (lf 6241738821) (lf 6241738821)) (lf 1153060609204256956) (lf 16912449560))) (node (node (node (lf 10000343173) (lf 14362001460) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122137102) (lf 7674755338759085572108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 134154714497172) (lf 3350935)) (node (node (lf 11745222795) (lf 927847083871420480) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 846766893926055972) (lf 101717107859607) (lf 101717107859607)) (lf 7852564549) (lf 954870333050617872)) (node (node (lf 84626873552489231146975240) (lf 1062954526426628132) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 103360267518000) (lf 1564859) (lf 1564859)) (lf 138554908754132) (lf 1008923977362178134)) (node (node (lf 6510092321) (lf 7674584199774221926408) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 936859779342139466) (lf 1695823) (lf 1695823)) (lf 9445859000902036996286) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 116562057658446) (lf 11208302727) (lf 11208302727)) (node (lf 35737416572945) (lf 8707601874500905631764) (lf 35737416572945) (lf 35737416572945)) (lf 104576584825608357357961242) (lf 3359055)) (node (node (lf 720655664502898824) (lf 860288693024784392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638497305) (lf 7453367401470543560740) (lf 31339638497305) (lf 31339638497305)) (lf 1941613) (lf 10939662360)) (node (node (lf 51129237020685) (lf 14966030384) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 945870276460675120) (lf 614467) (lf 614467)) (lf 2056315) (lf 117657408552976)) (node (node (lf 1351717) (lf 74772965097480) (lf 1351717) (lf 1351717)) (lf 53331750412305) (lf 3285391) (lf 8265096193911231774748))) (node (node (node (lf 2885787659) (lf 138553095848026) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 9002812830075578630164) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 68725987057693) (lf 3514795)) (node (node (lf 12013756563) (lf 122604942491660) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 1062940778772693030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 62129722499121) (lf 13087801408)) (node (node (lf 720662262378037388) (lf 1004418178778546244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1712327) (lf 9002956961756329164850) (lf 1712327) (lf 1712327)) (lf 68727329366077) (lf 116553870016536)) (node (node (lf 100067236438178) (lf 738667307924226060) (lf 100067236438178) (lf 100067236438178)) (lf 120410953392339) (lf 3391773) (lf 1008901980485435432)))) (node (node (node (node (lf 1597587) (lf 105564793733166) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 7453313345080875483148) (lf 102816082649227) (lf 102816082649227)) (lf 6241820693) (lf 3506479)) (node (node (lf 79174300680324) (lf 1135012667535654964) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299797) (lf 1098959680724238356) (lf 64325524299797) (lf 64325524299797)) (lf 942181) (lf 3539325)) (node (node (lf 5838675991) (lf 105014366699556) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472861) (lf 936846584397054000) (lf 139101174472861) (lf 139101174472861)) (lf 9224480056519836713138) (lf 864793393975787578)) (node (node (lf 1564815) (lf 630578720796672008) (lf 1564815) (lf 1564815)) (node (lf 6241738765) (lf 8707773033276978577468) (lf 6241738765) (lf 6241738765)) (lf 2105595) (lf 864791188308672536))) (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 936825694481678348) (lf 131403384938639) (lf 131403384938639)) (lf 1761367) (lf 3473729)) (node (node (lf 13892968591) (lf 8265105220901695832128) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 1062939679261065252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925227) (lf 1335320)) (node (node (lf 6107389979) (lf 860288695038050342) (lf 6107389979) (lf 6107389979)) (node (lf 96716463925156082222497824) (lf 936856480001851440) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 2023639) (lf 819734300642705424)) (node (node (lf 12953329809) (lf 747672308155727880) (lf 12953329809) (lf 12953329809)) (node (lf 114912858300615) (lf 1062963868517236816) (lf 114912858300615) (lf 114912858300615)) (lf 8657969249) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 6936723450620822208532) (lf 1466419) (lf 1466419)) (lf 1126021967331803290) (lf 3539279)) (node (node (lf 936836693155233928) (lf 1098983321566609416) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33539064487979) (lf 9002893903664964468772) (lf 33539064487979) (lf 33539064487979)) (lf 16913375466) (lf 1335336)) (node (node (lf 85837127663781805736280084) (lf 105015306584114) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 1062964968028782640) (lf 1663171) (lf 1663171)) (lf 16980599027) (lf 954842291477315600)) (node (node (lf 10773348927598900822020) (lf 7674647250169005228040) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 7583965201) (lf 3293449) (lf 12214255656))) (node (node (node (lf 9597722763) (lf 819750793317351470) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 9002839851673342902292) (lf 31339638579237) (lf 31339638579237)) (lf 778331) (lf 3342691)) (node (node (lf 1220629) (lf 860278798225293332) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 7674674288259443916838) (lf 1548349) (lf 1548349)) (lf 111225898279995991998988336) (lf 14362894422)) (node (node (lf 846764701413179532) (lf 1062972120760156228) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613961) (lf 9002857885863061717048) (lf 1613961) (lf 1613961)) (lf 114852675792889672658288700) (lf 138546786926616)) (node (node (lf 31338833174565) (lf 8707601870102859120652) (lf 31338833174565) (lf 31338833174565)) (lf 133604958691475) (lf 3490079) (lf 100063074762792))))) (node (node (node (node (node (lf 1106053) (lf 113257214492712) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 828739301008605196) (lf 31339370061861) (lf 31339370061861)) (lf 1744981) (lf 3260709)) (node (node (lf 13624270987) (lf 7822284274044454305838) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 846758099980615700) (lf 29140480991253) (lf 29140480991253)) (lf 1827031) (lf 3482023)) (node (node (lf 83418980840616371454885892) (lf 882810540257738772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570860085) (lf 8707800042780114944038) (lf 68723570860085) (lf 68723570860085)) (lf 7852679219) (lf 1597552)) (node (node (lf 1319067) (lf 1004418179181199434) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 9002893914660080746552) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 141304224719037) (lf 12885426200))) (node (node (node (lf 2483101701) (lf 11677859886) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 7453331359479384997900) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 64327135043605) (lf 3359031)) (node (node (lf 3154255887) (lf 1135023662652096564) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 7231871364596804927524) (lf 30239992635415) (lf 30239992635415)) (lf 1925315) (lf 10939924496)) (node (node (lf 14429642887) (lf 891817740586237988) (lf 14429642887) (lf 14429642887)) (node (lf 138551351550108) (lf 909828284765110320) (lf 138551351550108) (lf 138551351550108)) (lf 13724936101522781667380) (lf 1008919577168183374)) (node (node (lf 4362346525) (lf 6789068426640514777096) (lf 4362346525) (lf 4362346525)) (node (lf 7315628113) (lf 8707773037675025088580) (lf 7315628113) (lf 7315628113)) (lf 2056431) (lf 113257214492696))) (node (node (node (lf 7231862348606289805445) (lf 116560715481146) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 738671705970737172) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1108007568553853078) (lf 3195205)) (node (node (lf 82209907429036952849072140) (lf 8043744303011894837332) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772813353) (lf 6936804524210208047140) (lf 31339772813353) (lf 31339772813353)) (lf 15906726059) (lf 113262784528408)) (node (node (lf 14698111123) (lf 105015306240048) (lf 14698111123) (lf 14698111123)) (node (lf 141300197728441) (lf 936857579513495600) (lf 141300197728441) (lf 141300197728441)) (lf 16577896633) (lf 9664004112)) (node (node (lf 319523) (lf 747672311108517896) (lf 319523) (lf 319523)) (lf 8781650092566125265038) (lf 17249050817) (lf 837755296490618908))) (node (node (node (lf 9739988966106397196292) (lf 138552693194836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031301390908245950482) (lf 882786895388868628) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68725718605909) (lf 3391835)) (node (node (lf 5570453523) (lf 860285394758287372) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 1062939679261425700) (lf 103916399648923) (lf 103916399648923)) (lf 7584211023) (lf 116559171977256)) (node (node (lf 103914386186389) (lf 891820491177246788) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027664488512300269574) (lf 8707691962986127622194) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16846315707) (lf 1008885488885170192)) (node (node (lf 30239724216359) (lf 7453367386077380771848) (lf 30239724216359) (lf 30239724216359)) (lf 15101206673) (lf 3178773) (lf 14362001448)))) (node (node (node (node (lf 1597573) (lf 1008923970718318632) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 936825693676109836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5704933397) (lf 3211559)) (node (node (lf 7453250302387237781643) (lf 1008901981559586862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 882786896999645204) (lf 33538930286613) (lf 33538930286613)) (lf 106390194929471084095471648) (lf 3309941)) (node (node (lf 954848892909928580) (lf 945860935041040404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311901) (lf 6936777505910978658346) (lf 68723839311901) (lf 68723839311901)) (lf 16443662547) (lf 116559171977268)) (node (node (lf 1826977) (lf 1062972121565462608) (lf 1826977) (lf 1826977)) (node (lf 6241787979) (lf 8707800052675719594040) (lf 6241787979) (lf 6241787979)) (lf 9445872513900345131196) (lf 14630469656))) (node (node (node (lf 4630683653) (lf 12885426228) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 882782498953134092) (lf 26941189349415) (lf 26941189349415)) (lf 134704470204565) (lf 3522871)) (node (node (lf 9731956871) (lf 1135030259721961524) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 6936741473815424745508) (lf 101717107957927) (lf 101717107957927)) (lf 133056612024482) (lf 837759150552727568)) (node (node (lf 1677893641) (lf 945860936114782244) (lf 1677893641) (lf 1677893641)) (node (lf 516151) (lf 1098979471933243440) (lf 516151) (lf 516151)) (lf 16980549875) (lf 1008922875703066708)) (node (node (lf 6509830169) (lf 6567779555349635563528) (lf 6509830169) (lf 6509830169)) (node (lf 6241689613) (lf 1062957271447470148) (lf 6241689613) (lf 6241689613)) (lf 1958111) (lf 10469310492))) (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 7231862348601457147924) (lf 35737416622097) (lf 35737416622097)) (lf 6510256153) (lf 3162439)) (node (node (lf 88520417976457) (lf 107764958093380) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772715033) (lf 8707691955289546227748) (lf 31339772715033) (lf 31339772715033)) (lf 16846250155) (lf 119859854393368)) (node (node (lf 1286173) (lf 103360468844592) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 111056849027120) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2007225) (lf 9664102416)) (node (node (lf 1368227) (lf 846751500763267080) (lf 1368227) (lf 1368227)) (lf 7583965263) (lf 3162371) (lf 7084387479601361141788))) (node (node (node (lf 9731907717) (lf 138552827412566) (lf 9731907717) (lf 9731907717)) (node (lf 133603213598867) (lf 1098959680723877908) (lf 133603213598867) (lf 133603213598867)) (lf 68725987057749) (lf 3440993)) (node (node (lf 14161191059) (lf 1004413776973873164) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 882796790993518630) (lf 138001260109995) (lf 138001260109995)) (lf 16040943791) (lf 12215148598)) (node (node (lf 103914654638221) (lf 936856487451033668) (lf 103914654638221) (lf 103914654638221)) (node (lf 963883583311200390) (lf 9002902918560800620594) (lf 963883583311200390) (lf 963883583311200390)) (lf 2072701) (lf 3489988632)) (node (node (lf 88859811084653856798556166) (lf 1062924286098636808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 102158438020456222141603906) (lf 3408153) (lf 16912449576)))) (node (node (node (node (lf 1204363) (lf 11677368366) (lf 1204363) (lf 1204363)) (node (lf 10994736881380318601250) (lf 6936777489418304241676) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 64327135158293) (lf 3162411)) (node (node (lf 86321394720901) (lf 864793387331960884) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864341) (lf 9002920916466635718676) (lf 64325255864341) (lf 64325255864341)) (lf 1153045214564843680) (lf 3219847)) (node (node (lf 116558702747780) (lf 1098983322371915796) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115557187741) (lf 846774590507466800) (lf 106115557187741) (lf 106115557187741)) (lf 16846315731) (lf 1008906383028650038)) (node (node (lf 1826971) (lf 630578717843881992) (lf 1826971) (lf 1826971)) (node (lf 7315480645) (lf 7453367414664683094076) (lf 7315480645) (lf 7315480645)) (lf 1056879) (lf 819750793317302296))) (node (node (node (lf 11074084997) (lf 15033172020) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 909804096717406220) (lf 96218744414351) (lf 96218744414351)) (lf 1098995421161226388) (lf 3375425)) (node (node (lf 13892706443) (lf 7896161332227578953792) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 882795691481890852) (lf 135802102669479) (lf 135802102669479)) (lf 7852564517) (lf 1008895936393117712)) (node (node (lf 1269787) (lf 1098983323445657636) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 1062952873400696880) (lf 1564855) (lf 1564855)) (lf 2023543) (lf 123156241973344)) (node (node (lf 10805813393) (lf 738665111853760520) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 8707800062571324244042) (lf 44535523139655) (lf 44535523139655)) (lf 8658067569) (lf 105563585773596))) (node (node (node (lf 13355786375) (lf 117661569302606) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 9002749779680795328532) (lf 62126769446953) (lf 62126769446953)) (lf 104576584825608357357895706) (lf 3408207)) (node (node (lf 7674566190327676371080) (lf 882810539452432392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953443865) (lf 7674728330355460833316) (lf 35737953443865) (lf 35737953443865)) (lf 8389533805) (lf 10940022812)) (node (node (lf 51131384569877) (lf 860290894866645042) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 114355383959600) (lf 680003) (lf 680003)) (lf 8389615707) (lf 123154966773776)) (node (node (lf 10773132748219717271556) (lf 1062924286098276360) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 62127843434513) (lf 3326211) (lf 954848890426392604))) (node (node (node (lf 5033271307) (lf 15033303136) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 6936804515414115024916) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8389369941) (lf 3539297)) (node (node (lf 14161240211) (lf 1062972117002059788) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 1098969576328527910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13577380161132323242064) (lf 13825761358)) (node (node (lf 846764701413228692) (lf 107764958068804) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14027382921) (lf 1098976173398655026) (lf 14027382921) (lf 14027382921)) (lf 68727329235005) (lf 117653515862040)) (node (node (lf 95668720124038) (lf 7231862344203410636812) (lf 95668720124038) (lf 95668720124038)) (lf 133605092925651) (lf 3490077) (lf 100059182432296)))) (node (node (node (node (lf 7158066364012550996100) (lf 113261375242286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 7674674273965792755724) (lf 129205167055019) (lf 129205167055019)) (lf 7852433477) (lf 3162419)) (node (node (lf 85771571798154) (lf 954876376337989684) (lf 85771571798154) (lf 85771571798154)) (node (lf 64324987297813) (lf 9003074038853966594068) (lf 64324987297813) (lf 64324987297813)) (lf 876647) (lf 3359103)) (node (node (lf 5838921751) (lf 860285396368900132) (lf 5838921751) (lf 5838921751)) (node (lf 105565801365660) (lf 1062947375842476080) (lf 105565801365660) (lf 105565801365660)) (lf 2007157) (lf 102265521045562)) (node (node (lf 1826959) (lf 8707493781512778776584) (lf 1826959) (lf 1826959)) (node (lf 7315480589) (lf 7453376426261984362564) (lf 7315480589) (lf 7315480589)) (lf 2105591) (lf 963875879145439256))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 8707800028486463782924) (lf 855780147877691534) (lf 855780147877691534)) (lf 5839151175) (lf 3506497)) (node (node (lf 1187857) (lf 1008911877164236864) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1098968476816900132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315742763) (lf 1597464)) (node (node (lf 10537361555) (lf 122606687322150) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 945863679390810160) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023607) (lf 1008885487810838544)) (node (node (lf 15100813457) (lf 6567788562548890320904) (lf 15100813457) (lf 15100813457)) (lf 131405666967755) (lf 8657969217) (lf 119857237147676))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 6936741465019331723284) (lf 32439284441139) (lf 32439284441139)) (lf 53332555817045) (lf 3162451)) (node (node (lf 936836693155217544) (lf 860268902083624972) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 32439015923739) (lf 7674755351953225105444) (lf 32439015923739) (lf 32439015923739)) (lf 1941738) (lf 1597480)) (node (node (lf 85837127663781805736280076) (lf 1062954527366152242) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1098993765584617520) (lf 1728707) (lf 1728707)) (lf 16980599019) (lf 1008885487811067920)) (node (node (lf 1351842) (lf 9002812823478508863496) (lf 1351842) (lf 1351842)) (lf 62128917192721) (lf 3326217) (lf 12482723880))) (node (node (node (lf 10403029131) (lf 837765192095268910) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 7231970434992514236436) (lf 31339638579221) (lf 31339638579221)) (lf 778327) (lf 3244397)) (node (node (lf 29139004497941) (lf 860280997248581652) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026805) (lf 8707691956389057855526) (lf 35738222026805) (lf 35738222026805)) (lf 13577380161132323012656) (lf 14631067738)) (node (node (lf 270363) (lf 1098986074036666436) (lf 270363) (lf 270363)) (node (lf 1712265) (lf 7453367412465659838520) (lf 1712265) (lf 1712265)) (lf 114852675792889672121417788) (lf 11677319192)) (node (node (lf 22542605918217) (lf 747674507178983436) (lf 22542605918217) (lf 22542605918217)) (lf 8929206034056162730178) (lf 3522847) (lf 954868679756480552))))) (node (node (node (node (node (lf 1138821) (lf 963886874261880872) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 846753699786522636) (lf 26940786647049) (lf 26940786647049)) (lf 6241820755) (lf 3309861)) (node (node (lf 11476885643) (lf 8265006131814288850990) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 8707709960891962720276) (lf 64324987412517) (lf 64324987412517)) (lf 1827023) (lf 3506545)) (node (node (lf 117108525670547) (lf 891817739512496148) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860061) (lf 846770192460939306) (lf 68723570860061) (lf 68723570860061)) (lf 7986896947) (lf 16912769148)) (node (node (lf 1319063) (lf 122609103241290) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 7674755362948341383224) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141304224653501) (lf 13825064984))) (node (node (node (lf 4630585349) (lf 138550143057966) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 8707709956493916209164) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 134704470319301) (lf 3424567)) (node (node (lf 5301739535) (lf 1008926169741606964) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258023) (lf 7674593222366639472676) (lf 65424633258023) (lf 65424633258023)) (lf 1925283) (lf 13087408144)) (node (node (lf 14429905047) (lf 909832139095752740) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 936849882931986480) (lf 1564735) (lf 1564735)) (lf 13724904574675183108148) (lf 113260637323342)) (node (node (lf 6509830173) (lf 6936642379230459625480) (lf 6509830173) (lf 6509830173)) (node (lf 6241787917) (lf 9002920942854914785348) (lf 6241787917) (lf 6241787917)) (lf 2056383) (lf 116555749425176))) (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 6567779561946705330196) (lf 35737416622121) (lf 35737416622121)) (lf 6510272597) (lf 3260741)) (node (node (lf 82209907429036952849072136) (lf 963886876006727764) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772813337) (lf 7231952429390097743908) (lf 31339772813337) (lf 31339772813337)) (lf 16040943819) (lf 116561319460888)) (node (node (lf 12550627467) (lf 105015708942384) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151800) (lf 1062958370958917680) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2023609) (lf 1008885487810969616)) (node (node (lf 352291) (lf 8707610875103090622472) (lf 352291) (lf 352291)) (lf 8781650092016033906830) (lf 2105569) (lf 864776894657495068))) (node (node (node (lf 9740061023700435124228) (lf 119861129461846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031319405306755432466) (lf 936830091722620948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6241869853) (lf 3490139)) (node (node (lf 10134659219) (lf 846753702135431180) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 801731996492890150) (lf 103916399583387) (lf 103916399583387)) (lf 7584210991) (lf 123156241842216)) (node (node (lf 103914386186381) (lf 1004411581708681284) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106338197510) (lf 9002839868166017318962) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846250203) (lf 10469212184)) (node (node (lf 30239724199943) (lf 882780299929878536) (lf 30239724199943) (lf 30239724199943)) (lf 123159329751184) (lf 3277077) (lf 14630469672)))) (node (node (node (node (lf 1138823) (lf 1135024762163740712) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218129416) (lf 76971988353036) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 64327672045651) (lf 3309863)) (node (node (lf 1155085) (lf 837769590141796404) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 9002893894868871446548) (lf 64325524332597) (lf 64325524332597)) (lf 140752589668560) (lf 3252619)) (node (node (lf 116558702747794) (lf 105013293318164) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723570810909) (lf 6936804527508742930474) (lf 68723570810909) (lf 68723570810909)) (lf 16443662515) (lf 10939662388)) (node (node (lf 1269911) (lf 122609640112210) (lf 1269911) (lf 1269911)) (node (lf 7315529803) (lf 9002947957855609290808) (lf 7315529803) (lf 7315529803)) (lf 1153060609606910140) (lf 15033171992))) (node (node (node (lf 4630814725) (lf 13825065012) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 8707745985290935238668) (lf 25841409253391) (lf 25841409253391)) (lf 134154714497220) (lf 3440955)) (node (node (lf 11745239183) (lf 9298023806540972556346) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 801730896981262372) (lf 101717107957911) (lf 101717107957911)) (lf 7852630117) (lf 864780748316999696)) (node (node (lf 3825410069) (lf 105014367060004) (lf 3825410069) (lf 3825410069)) (node (lf 516143) (lf 882808885621522480) (lf 516143) (lf 516143)) (lf 16443662549) (lf 1008922877850550356)) (node (node (lf 4362346513) (lf 6789140484234552836104) (lf 4362346513) (lf 4362346513)) (node (lf 7315431437) (lf 1098986069003305028) (lf 7315431437) (lf 7315431437)) (lf 1958079) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 12885819456) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 7453223277486374420500) (lf 62126769446959) (lf 62126769446959)) (lf 1794139) (lf 3293511)) (node (node (lf 114908697043081) (lf 860268901815189512) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953542185) (lf 9002839860469435924516) (lf 35737953542185) (lf 35737953542185)) (lf 15772246187) (lf 123156241842200)) (node (node (lf 33537319477269) (lf 107764957872176) (lf 33537319477269) (lf 33537319477269)) (node (lf 565315) (lf 1062960569982206000) (lf 565315) (lf 565315)) (lf 2105529) (lf 105562780467216)) (node (node (lf 1400995) (lf 882780298319101960) (lf 1400995) (lf 1400995)) (lf 5436465169) (lf 3187075) (lf 9297996768450533867548))) (node (node (node (lf 79174032212100) (lf 123159932829786) (lf 79174032212100) (lf 79174032212100)) (node (lf 837769598262853778) (lf 6936777493816350752788) (lf 837769598262853778) (lf 837769598262853778)) (lf 8389402717) (lf 3473761)) (node (node (lf 12013723795) (lf 1004417075508805644) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 936839987327270950) (lf 138001260109979) (lf 138001260109979)) (lf 16040714415) (lf 12483584058)) (node (node (lf 103914386137229) (lf 1004417079266902084) (lf 103914386137229) (lf 103914386137229)) (node (lf 14027382981) (lf 9002920932959310135346) (lf 14027382981) (lf 14027382981)) (lf 68727732019261) (lf 100059182333976)) (node (node (lf 88859811120682653817520134) (lf 666609713886167052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 102158438002440724053245970) (lf 3424537) (lf 819750793317302312)))) (node (node (node (node (lf 1335435) (lf 100067235512366) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 9002812825677532119052) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 6241820741) (lf 3195179)) (node (node (lf 702640716170477700) (lf 954865381221548084) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 9002947938064399990804) (lf 33538661720085) (lf 33538661720085)) (lf 843877) (lf 3391869)) (node (node (lf 1237015) (lf 860278799299035172) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 882803388063301680) (lf 139101174472891) (lf 139101174472891)) (lf 16846315699) (lf 100066497790006)) (node (node (lf 1237135) (lf 7231754255613330292744) (lf 1237135) (lf 1237135)) (node (lf 5033730061) (lf 8707746011679214305340) (lf 5033730061) (lf 5033730061)) (lf 1007727) (lf 100059182432280))) (node (node (node (lf 13221568645) (lf 917556) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 8707773006888699510796) (lf 131403384971431) (lf 131403384971431)) (lf 1098995421161226388) (lf 3408193)) (node (node (lf 11745222791) (lf 8265096213702441074752) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 936838887815643172) (lf 100617327796375) (lf 100617327796375)) (lf 6778560549) (lf 89619862257680)) (node (node (lf 3959660571) (lf 105014500917286) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1098981670956531760) (lf 1564847) (lf 1564847)) (lf 7986667575) (lf 702640708586242064)) (node (node (lf 12953329821) (lf 8707601867903835865096) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 1062960569982353482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8658067553) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 123159127523406) (lf 11208351879) (lf 11208351879)) (node (lf 62125695639569) (lf 747678905225494548) (lf 62125695639569) (lf 62125695639569)) (lf 999919527894007962) (lf 3457359)) (node (node (lf 936828446616682632) (lf 1004413776705437704) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526455) (lf 882795693092667428) (lf 12953526455) (lf 12953526455)) (lf 13429788193594314408036) (lf 954870333855924252)) (node (node (lf 51131384569869) (lf 882810542271004722) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 1062963868517138480) (lf 1614019) (lf 1614019)) (lf 8389615675) (lf 9664593936)) (node (node (lf 10773348921001831055364) (lf 1098953083654111240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 7584096337) (lf 3178761) (lf 11677319208))) (node (node (node (lf 2885902347) (lf 138553498501216) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 7674674278363839266836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 68725718556701) (lf 3162467)) (node (node (lf 14161436819) (lf 1098983321835044876) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 6936777503711955402790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13577380161132323242032) (lf 14228414548)) (node (node (lf 846764701413228684) (lf 122608700588100) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630345) (lf 9003074055346641010738) (lf 1630345) (lf 1630345)) (lf 68726792364093) (lf 123151745089560)) (node (node (lf 100066766635142) (lf 7453223273088327909388) (lf 100066766635142) (lf 100066766635142)) (lf 118211795902611) (lf 3522845) (lf 102258474123304)))) (node (node (node (node (lf 1089541) (lf 116559910174766) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 828739303424589836) (lf 129204361715851) (lf 129204361715851)) (lf 5704818709) (lf 3195187)) (node (node (lf 85771370446980) (lf 981901273039798324) (lf 85771370446980) (lf 85771370446980)) (node (lf 93091568025198314593337364) (lf 747687701318516772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 942183) (lf 3383707)) (node (node (lf 12282159251) (lf 860288694903832612) (lf 12282159251) (lf 12282159251)) (node (lf 138551351550138) (lf 1098976173398310960) (lf 138551351550138) (lf 138551351550138)) (lf 68727329415221) (lf 954868685058244672)) (node (node (lf 8191210140627507527822) (lf 6051198663690790535176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787973) (lf 7674755369545411149892) (lf 6241787973) (lf 6241787973)) (lf 2105583) (lf 1008911876090232856))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 1062926485121892364) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1108007568553951430) (lf 3522881)) (node (node (lf 26939175837705) (lf 8265105228598277226574) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 6936777502612443775012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040960235) (lf 10939170840)) (node (node (lf 10537361547) (lf 1098983323579875366) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288176160) (lf 107758314094640) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16577880279) (lf 79172353589264)) (node (node (lf 15101075617) (lf 6789149491433807593480) (lf 15101075617) (lf 15101075617)) (lf 131405666967695) (lf 8657838145) (lf 123155772080156))) (node (node (node (lf 13745036271623) (lf 119860995244116) (lf 13745036271623) (lf 13745036271623)) (node (lf 32439284424723) (lf 801722100888240148) (lf 32439284424723) (lf 32439284424723)) (lf 6510321755) (lf 3277139)) (node (node (lf 1204243) (lf 860277698176778252) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 909817290856939556) (lf 67623924949035) (lf 67623924949035)) (lf 16913375466) (lf 10939170856)) (node (node (lf 85837127663780156267462668) (lf 1098983324385181746) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 129749620588592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980599003) (lf 79172353818640)) (node (node (lf 11074289796) (lf 7674674271766769500168) (lf 11074289796) (lf 11074289796)) (lf 15101206735) (lf 3375377) (lf 12885426216))) (node (node (node (lf 11476770955) (lf 954858784151732270) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 7305757411287486660628) (lf 33538661834789) (lf 33538661834789)) (lf 778319) (lf 3285391)) (node (node (lf 46731190542357) (lf 860285395295158292) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738222026781) (lf 9002857875967457067046) (lf 35738222026781) (lf 35738222026781)) (lf 13577380161132188794928) (lf 15033720928)) (node (node (lf 221199) (lf 1004413780866187334) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 7674728341350577111096) (lf 6107553867) (lf 6107553867)) (lf 139105067245757) (lf 426008)) (node (node (lf 31339370061863) (lf 6936723446222775697420) (lf 31339370061863) (lf 31339370061863)) (lf 8929188018558074372242) (lf 3178789) (lf 963875879145439272))))) (node (node (node (node (node (lf 1204357) (lf 1008922871206674472) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 882782497342357516) (lf 31338833158153) (lf 31338833158153)) (lf 5704933445) (lf 3326245)) (node (node (lf 13624369291) (lf 927837188266770478) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 9002857866071852417044) (lf 64324987412501) (lf 64324987412501)) (lf 1843297) (lf 3539313)) (node (node (lf 117108525670533) (lf 909832138022010900) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738221977629) (lf 936842186350526506) (lf 35738221977629) (lf 35738221977629)) (lf 8255332403) (lf 954870335063883822)) (node (node (lf 1319055) (lf 1062972121162809418) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 909828285973217336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104664527037) (lf 14227767320))) (node (node (node (lf 2483134469) (lf 12214255668) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 7453367388276404027404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 117112149942421) (lf 3473719)) (node (node (lf 5301985295) (lf 1135026961187029044) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 747687704271306788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990851) (lf 89619861766160)) (node (node (lf 963870385950048390) (lf 1004413778584485924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 101161244229680) (lf 532543) (lf 532543)) (lf 112434676543674628493180980) (lf 963886881576763476)) (node (node (lf 2214797329) (lf 9002677715489687502856) (lf 2214797329) (lf 2214797329)) (node (lf 7315529741) (lf 936856480807256132) (lf 7315529741) (lf 7315529741)) (lf 2023663) (lf 117655261069336))) (node (node (node (lf 2617319431) (lf 116561118134336) (lf 2617319431) (lf 2617319431)) (node (lf 26941189333009) (lf 6789140490831622602772) (lf 26941189333009) (lf 26941189333009)) (lf 5839167513) (lf 3293509)) (node (node (lf 79724190736521) (lf 1008922872280514644) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 7305739405685070168100) (lf 35737953558569) (lf 35737953558569)) (lf 16040943787) (lf 117658683621400)) (node (node (lf 14698111115) (lf 101161445556272) (lf 14698111115) (lf 14698111115)) (node (lf 9445602264933595545760) (lf 1098987168514752560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2105589) (lf 79172353720336)) (node (node (lf 417827) (lf 801715503818473480) (lf 417827) (lf 417827)) (lf 1712209) (lf 2105537) (lf 85769423585308))) (node (node (node (lf 9740061028098481635332) (lf 123159664394326) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133603213631667) (lf 81370034864148) (lf 133603213631667) (lf 133603213631667)) (lf 68725718605853) (lf 3318163)) (node (node (lf 10403094675) (lf 882810539720867852) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 828753594659766310) (lf 138001394393259) (lf 138001394393259)) (lf 7449731119) (lf 11678277678)) (node (node (lf 88521223348365) (lf 909834889686761540) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 9002857882564526833714) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846250171) (lf 327704)) (node (node (lf 56628540203047) (lf 8707745983091911983112) (lf 56628540203047) (lf 56628540203047)) (lf 1728595) (lf 3293461) (lf 15033172008)))) (node (node (node (node (lf 1204359) (lf 123152819290152) (lf 1204359) (lf 1204359)) (node (lf 32438747488267) (lf 1062926485121531916) (lf 32438747488267) (lf 32438747488267)) (lf 64327135158341) (lf 3424553)) (node (node (lf 1946296333) (lf 864791188308672564) (lf 1946296333) (lf 1946296333)) (node (lf 31339638464533) (lf 9002902902068126203924) (lf 31339638464533) (lf 31339638464533)) (lf 123709957996704) (lf 3449251)) (node (node (lf 116558232961156) (lf 122605479362580) (lf 116558232961156) (lf 116558232961156)) (node (lf 11658900736126696767540) (lf 9002857878166480322602) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16577880275) (lf 864791194952532022)) (node (node (lf 1269903) (lf 1098993770618060882) (lf 1269903) (lf 1269903)) (node (lf 5436432397) (lf 1062950674377703480) (lf 5436432397) (lf 5436432397)) (lf 1139548161054703804) (lf 917528))) (node (node (node (lf 9463472261) (lf 14227767348) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 9002893890470824935436) (lf 61026049810471) (lf 61026049810471)) (lf 117112082825364) (lf 3277117)) (node (node (lf 13892722831) (lf 8265069192104676802624) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 828752495148138532) (lf 135802102669491) (lf 135802102669491)) (lf 7315693605) (lf 927831143100301328)) (node (node (lf 3825410057) (lf 122606553104420) (lf 3825410057) (lf 3825410057)) (node (lf 1581247) (lf 936852081955274800) (lf 1581247) (lf 1581247)) (lf 16980549845) (lf 116561319690324)) (node (node (lf 6509830161) (lf 7231862342004387381256) (lf 6509830161) (lf 6509830161)) (node (lf 7315628045) (lf 9003074065242245660740) (lf 7315628045) (lf 7315628045)) (lf 1827007) (lf 10469408796))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688721) (lf 7674584206371291693076) (lf 62125695688721) (lf 62125695688721)) (lf 51133398278219) (lf 3342663)) (node (node (lf 114909770817677) (lf 860277697908342792) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953542169) (lf 9002857874867945439268) (lf 35737953542169) (lf 35737953542169)) (lf 9224444023324234301610) (lf 123158389325848)) (node (node (lf 33537050976269) (lf 122609505796144) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1098989367538040880) (lf 581699) (lf 581699)) (lf 140753999134904) (lf 116557896908816)) (node (node (lf 1466531) (lf 936823494652854280) (lf 1466531) (lf 1466531)) (lf 62128917192783) (lf 3260675) (lf 9298023790048298139676))) (node (node (node (lf 1138699) (lf 14630649946) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 7674647256766074994708) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6510321693) (lf 3490145)) (node (node (lf 14161207443) (lf 945860934504169484) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 91265639514150) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 131407344681134) (lf 12886237248)) (node (node (lf 6936696433977169445004) (lf 945863686705791044) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630405) (lf 9002947954557074407474) (lf 1630405) (lf 1630405)) (lf 68727329366109) (lf 105557411561496)) (node (node (lf 819750800901554310) (lf 6936642381429482881036) (lf 819750800901554310) (lf 819750800901554310)) (lf 102158438020455122562727954) (lf 3473689) (lf 954858784151683112)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 7231952416195958210572) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7852499029) (lf 3359023)) (node (node (lf 702640716170477700) (lf 1135009369000722484) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299813) (lf 945837291782946836) (lf 64325524299813) (lf 64325524299813)) (lf 876645) (lf 3416479)) (node (node (lf 3691192343) (lf 860280998322323492) (lf 3691192343) (lf 3691192343)) (node (lf 139100906021021) (lf 891810587452260400) (lf 139100906021021) (lf 139100906021021)) (lf 16309182643) (lf 1135007172595253302)) (node (node (lf 1564823) (lf 7453115184498247565320) (lf 1564823) (lf 1564823)) (node (lf 7315628107) (lf 9002893916859104002108) (lf 7315628107) (lf 7315628107)) (lf 115457138689183988937637950) (lf 105557411659800))) (node (node (node (lf 10000375941) (lf 16912449588) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 9002920912068589207564) (lf 131403384971407) (lf 131403384971407)) (lf 134154714382484) (lf 3440961)) (node (node (lf 13892706439) (lf 954868681635692608) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 90166127886372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6912794663) (lf 10939072536)) (node (node (lf 6107144219) (lf 860285396503117862) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 909834881834975280) (lf 1581121) (lf 1581121)) (lf 2023667) (lf 9663873040)) (node (node (lf 15100813469) (lf 9002749773083725561864) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 9003074068540780544074) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8658067521) (lf 116558702215196))) (node (node (node (lf 11208417415) (lf 13825343566) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446929) (lf 6789149498030877360148) (lf 62126769446929) (lf 62126769446929)) (lf 1126021967331868826) (lf 3490127)) (node (node (lf 936836693155233932) (lf 122604674056200) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12886417590) (lf 8707745998485074772004) (lf 12886417590) (lf 12886417590)) (lf 16913375466) (lf 963877533110681628)) (node (node (lf 85835946946058649289785356) (lf 909832140035276850) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1098992666072973360) (lf 1630403) (lf 1630403)) (lf 8255135803) (lf 138548129792016)) (node (node (lf 88255274414891845003001860) (lf 6789203534629336137736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6510223377) (lf 3211529) (lf 426024))) (node (node (node (lf 5033517067) (lf 16912449648) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 8707691946493453205524) (lf 33538930286643) (lf 33538930286643)) (lf 794719) (lf 3309923)) (node (node (lf 7748434236364146507923) (lf 860277698713649172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 6936804525309719674918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13577312605488510795824) (lf 14362632278)) (node (node (lf 846763051944411276) (lf 1062957277017636932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1712325) (lf 8707709980683172020280) (lf 1712325) (lf 1712325)) (lf 114852675792889672658419772) (lf 7516520472)) (node (node (lf 26940786663461) (lf 7674584201973245181964) (lf 26940786663461) (lf 26940786663461)) (lf 133605361361107) (lf 3359007) (lf 105557411659816)))) (node (node (node (node (lf 872488965) (lf 117659421818926) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 8707691942095406694412) (lf 837765199679471754) (lf 837765199679471754)) (lf 7852433429) (lf 3309875)) (node (node (lf 85771571798148) (lf 1008922871206674484) (lf 85771571798148) (lf 85771571798148)) (node (lf 1499191) (lf 6789149506826970382372) (lf 1499191) (lf 1499191)) (lf 106994141370981130044981282) (lf 3506559)) (node (node (lf 14429642899) (lf 860290893927120932) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730652) (lf 846777889042399280) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 68727329169461) (lf 105564055928896)) (node (node (lf 2214830105) (lf 666607514862911496) (lf 2214830105) (lf 2214830105)) (node (lf 7315529797) (lf 7748542345840383574084) (lf 7315529797) (lf 7315529797)) (lf 2105535) (lf 105560632983576))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 9003074034455920082956) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 999917328870719638) (lf 3547567)) (node (node (lf 44531361882121) (lf 963883577471844430) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 7674647265562168016932) (lf 1515577) (lf 1515577)) (lf 16846266603) (lf 100066497314840)) (node (node (lf 12550643867) (lf 860285396771553322) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268019740704) (lf 1062957271447273520) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16577650871) (lf 85771570872336)) (node (node (lf 1335331) (lf 7231871349203642138632) (lf 1335331) (lf 1335331)) (lf 8191291231262545068174) (lf 2105597) (lf 10469900316))) (node (node (node (lf 13745036271621) (lf 123159530176596) (lf 13745036271621) (lf 13745036271621)) (node (lf 63225878470707) (lf 828743699055116308) (lf 63225878470707) (lf 63225878470707)) (lf 68725987057755) (lf 3293523)) (node (node (lf 3422724115) (lf 860280996711710732) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 8707773020082839044132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2064621) (lf 100066497314856)) (node (node (lf 85837127663781805736230924) (lf 882810542673657912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561454579844) (lf 134148203970608) (lf 116561454579844) (lf 116561454579844)) (lf 16980598971) (lf 8265069165716397735952)) (node (node (lf 11074289796) (lf 8707691939896383438856) (lf 11074289796) (lf 11074289796)) (lf 14027448465) (lf 3490065) (lf 13825065000))) (node (node (node (lf 13624254603) (lf 1135002771930906670) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 7453331363877431509012) (lf 33538661834773) (lf 33538661834773)) (lf 1843423) (lf 3375473)) (node (node (lf 46732801155093) (lf 860288693830090772) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311931) (lf 7674728331454972461094) (lf 68723839311931) (lf 68723839311931)) (lf 1990771) (lf 15033983072)) (node (node (lf 188431) (lf 122608834805830) (lf 188431) (lf 188431)) (node (lf 1053962173398212802) (lf 882806688208945208) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 139105067180221) (lf 12214255640)) (node (node (lf 26940786663433) (lf 765688905688498188) (lf 26940786663433) (lf 26940786663433)) (lf 8929206032956583854226) (lf 3195173) (lf 1008911876090232872))))))
set_option maxRecDepth 524288 in
private def p16970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3c1b243eb86a60faa229c47908a50ed623e83b48bef18fc2fb463d8c7e18f2315c63f0c55178631f85e0830319c40c045f38ce217ca32bc6710cad18c633886648bbf19c42ef40018c620002303c6310c0d176e31885da8cbf199c32f46818d061a0232ac6830ca9184634186108c431a3c310467d8d2e1a52331c6970cc519d634e86748ba71a742e946518d3a1942311c69d0c4519e633e86888c5f19f4317449f8d22127a2e5c6910b95196e348865a8b2f1a842cb46778d3e165a33ac69b0b2d127e33a849e8bf719e424f45f98cee127a0c0c5f9030117de2fd81808ba717dc0c040018ba600022e7c5cf0001172e2e5800088a311e422843b788fa0eda1f7c35307dd101e20e8406985f0cc461741138902044a1a3c32f068d0d2e0de834a984b072c6124a9786aa2a5a2e1c3310b85302e0d78c0a97d316f45f44c138372304a5ffc35917fd30061ac8c0097df0d645f74c4b836e124216fc32905bd2ea61ac8ba897c30d3c5f04bb989022ee211ec3350479090e19a824283b707240ed43c5890a0f1210fc1cd043d088e0e68222844307341104c4986b22a5a1afc35506bd0e1e1ac838687030d641c0437f86b20dfa1dfc485077d0f0e24283c2856f0ccc15b42bb86660aea15ec33305790bde19882f685e30cc417842ef86620bba0fac1cb03e908960e6822484db073c1364271839e09c2200c35b080107be0e581ee8887120c22144418906110215cc33305712f061988bc084eb073c13a426f839e09ba139c1cf04e5089e0e6822686d70d5c1b5438386b20e0a1c2c35907090ffe1ad83fe887b120c21e443f890610fa1a2c32f0689115e240845688ab120422a445989021162247c47f091d123623f848c986b0d5c61a43fb86b60fea60fc1cd183d30460da8c1097a7120c5e94be5839e2f925eac33317a90ac60e582b0988f00fc21545ed8d1e17b22f4c23b016a02b40364103820617a41ae460f8d1e183a312c68f0c49311603089c8988714941ae8c418c8e1a2a61fc0df185130f60da83489877179c3454c3980aa30cc0f94c378b6208e40ce4c3580b20daa619c0b50162006a1aec34d06b9299e5338b31029e2832618c1c903be000c0fa4673834a19cc0ac85f58c7e17d2617c55f05e130b610d82f098570144018806c946f0e4c1d68a3698530d3401581010bd20d72179c33105e5309e007806c984b01440fa43fb8902120c1fd4263838e098a2e1c55f05e50d1e2e1834687fb0d6c1fe45d98cce17620f8c1cb03e1192e051832b09ca16e41ed8bf109f6185e325861685eb0cc417a4c238662157c17a4c21827e05d260fc4cd01120892120c335048128f611e8a3389d612aa1a5c5c9069528ae5198c1f14560e4c51e4c1f9466307c1c88a2c983f0e5c519ca3514660ea45134c1d8b6615e25d5c399072a2eaa323c6670c8d179e33385e68bd3192431885e8808301040ef4c1b87520eac4cd4c198cda305e341868109f530562e481bd0691304e05680d698230c64607c5c3069130362db833a981711dc2dc83db091530260dc8348980f15642df85b0892717242494c058a8a15342d8461b8d22186a06dc4d310e9035606d818701a907760e4803d03b9124e23f81bd09252a8e10281ff1545300e55981fb15d5190e255852b09ad0a9e19582a68baf175c3214be9864e2fa201cc03903bd300603f838097ff050409e838097fb120c091801b027606725fdc69d0c2d2fe652181fb14a92fde33485f18d2e17c22adc4fb0c9619422acc55b0ab212aa5e1c1b9015a03625d9cab515da07ec4e7409f898a13ba04dc09b000a027a0f9c1cb03e52ea603f8382973b072c5e14a3b96aa0e4c5a44a31865e171c16a834a945328c45d48a29173928c65188395072628ea518cbb3075a28c25fac32f06952fce2ae858c94530e6c1c98a2897e313940f182308783121405c83c097df01fc1c24bb98ac20fdc22b4ba7974e2ea41d58a3a974f0ea41d78a28947328e45dc83ad174d2fb626084da97d711dc0d88be9091618ec337c6710cdd2fa60d8833e82ff0cac0f184e5046205fc15442df8aae04e416f449188fe12425f3c481066215a42d84be58a2e03d41384179815a06e4068417782ee060c0bc4be3850e108c06f810297c312dc025836697bf07ec349c1d500ca17fe2ff85d78d26175a5eec03702112f6e1f18bce97b300dc0b681088d1b0b940ce467b8d1a19ea5ebc16b019602525eac53f024a0ae25e9c53f024a11022f2c6030cfa17925e8c5410a8e16c2089c55d08ad0436089800702192f3e23f849297970d645e542b18562015c0fa4bcd979204225e5c4cd01120e0a5e4c0e701ca06721e0c4ed078108fe19a823e8b23121427683c48b1f163c2cc8590977f073c5df467f8246067232ec48507811936333864c8c971a7433f45cd8b9a192a215c3550855184e34886128c3b0e5c59e45d18ba21972305c60b0d261872215c42b06bd08ee19a823a8c2b182c34986148c131a4430441df8392077a091c11f0246006a5e3c121023a006a1a4c32f06912f162ae814108ad2f0e02c81f497830c4c0da8348867b0c9c19e4bbf81d214341384b87977e2dfc1ca8b86977f0e641d58b7a97270eb45c941d5838207525ddcbbb051a0a2455d4bbd95620a145894bbb955e0a5c5954a9780760d7a088c0370221101e2038415152d) (ReplayFast.packedGroup 6 0x23d22ebc02d119a24142eb8423053633722ebccd30176331c3cb898f11b210442eb4905919a03346638cd3032e167c0c485a9088210cc5e7890499ef0a6c67b81d6920b1074402880708921dc2466ccc7032e16a44858cd31226103c67d88cd088210cc4028375120933ee663890b19a6244c20780bb0f2e175e02385d699eb1e5c0fb8cf386660cbc16b894492df127c66382590f2e25bc481802919ea33cc67b81d719f307dc4a64cf78a02104c47c4cf585361f22679c2590f91127e19883330c5508460f38211093d335e198833519ad33c64a08cef84562532676c331066a130c66b4ceb825a04024b1c8d30092258a674c50b07f923fe148829b11fd339e0b6809c80cf04bc0334557805a155c0ea45d7804a0d742eb806499cb12c41488ce3805a337261fc423187d019e024806699c300a40948207197d337e142895499bb155c0eb4cdb86620ccc19a8cd984da003c0f747c986620ccc4bd87c912a9335e03e822699ab0cc419a84cd0112089a482c90b08762412667c5cb0bfa075a3cbcccf0f2d334e19883330f9117fe2ff806699a304ac0334ccf86660cd40f84ccd917a0f5445f4bef89822fba665c00d012d33262ab81d8998f0cc419980f50a2e09d2660c4c109ad31ce1988335127930ee198833518e514960808c3b0a49225e0b6831a8f93143413747c585fa225a3e1c7c50f860bfc3e4493d80fa087a49bc0490655179601481010bca075a49ac50901c60fb248ac0eb021d1fce2cf85a90a9d1e5e3f98937127a1e5a47cc525111f19e430147f391f22454199832f19821e5e1998797065e223c3f983351269330e198833304da001c0ef48f98f2e0ccc19a832f11f2223c3f98935926a21e23cbc333065e0b5c3cb49398a0614923fbc58706391e5e661832f12721fdc16382cb0f2d1fde3b582c90fed3316199832f05ad330e66188f91229330e49e893706660cbc660c279198123e649e893706660cbc0ee88f904f6330616b8938926b091449a493d86620ccc137826d0c56143400388f903be24f414d89148c470c2424542a785fe046c29a825b05820a9c24586230c65317e2dd81ad04ae317a28ac1cd039608f2288c5150a212e362aa857a94eb29d45c6829b1591074e01481d29903029c6404cbf80ce17fc0eb4cbd8b7e14bc2a74cbb8b8a153a65cc0a90156006a65bc5c51895314e629833e996b16d422f834e976311741be83c9176132ce29a811b055132c61208c6b0b3a2f025dac4b506b9036e06d88729743154c5f1483d822e046441e40f3945619945d083ad176903be07980ef033932be3c884d30f1d0cee0d4833a836f06dc247433b861216dc167833a995b0cc409f819c995713b405c83c2988331042904c9b8236326a611c317184531360d88c4c8b8704fc2e14bab834216cc0478baa995300bc04a4ca787e2110264ec4ed1939329611d81950579328e2658224994317242484c9f8d0213ca60ec28513a9195632a866c85bf096c16f432982360ca25efcbdf183918ae074826c8b2f0494221432988f60ca429a825b054e18ac2cb4be38b6a2f8a22ac35b06b2115264ec0b90481326e29a82a69933003c0844c978bee196264ac3f117a5324e0f182c315cd2fc605c8bf0992300c4647cbd700d932360c780d8991703a40874a3b94762ce262cc1bb0b822f3a0adc33d02b617cc31d45578aae0d725d5c4d317552ff62e08c588d131704625461781262ff209ec4e50d12185c27c413b827604f400d4c0f8372303a331c19d056a090a329c6630ca5308e09f8c22991304ec0828172990f28345038391141132161ca8b3e99070df4640c4e70769144628885b098ff130c26d4c7d98fa0eac1cc8b3698fb2cf41ca8b4a98f7172c2fe81d89757028c2728baa98f30c2c2db833c98ef11c42da834e98eb168c17a4c7389860882638c33d0af631be33e863498db172462c4c6b8476090427582248aaf181c32444538aae0df42294c698b8230b2633cbc70575319605383b69887138c6214c638496028c62f4c61806e025a62fc33d18a6030a34cc0ab01b117d62fa869898bb02bc06c4c5b80a207ca5f1cbe3069d31660db8bce98af050422c4593826e119c2a9845289fb1a1427d44f789fa164c27b4c558b760cf2629c5df0c75314624183f11789313e056823e989b16f419e4c43814a0ed261ccb3d0742283261bc07f01391a1e1cf8a068c7b18f43434c2d87c606ec5e74c0d869e300e337868497e313b411f45e1818a178427d4beb872a2b4a5f1c57b17bf19f4334434b865e0d2a2fcc6470bf12f5e026804f033919de0c086769757030c27c85e18bc21a1a5d3c00d00d92a8e2588c42947b0da42214a39814a0312350cab309622aea34fc0b1047500ce01981de8d3b03d428b82728d370cd461b4697866a28f20bfc24902fd1a560118bde8d23072c61c464b84aa192a347caa318051a261248bf08d070c9c5f54671974e28e2333c335185919961cd8baa8c7f072c2ac448b864e303223cc02f17ad0d9e0158be284c3071c13041d38382074a19fc327067d084e0e28212842f071410b4215838a08521a7c47709150cae1a7836685530cac15441ed838607b20f4c1c303d107ae0e181ea84630cb411841d78382075a0ecc1c103b109960e3826486770c9c19d4339864e0ce21f6c35307d90d8e1a7836286cb)) (q (ReplayFast.packedGroup 6 0x8fa1dbc34f0caa0eda3c9c3f10edb050422b4739851e0a4c4db47358e6a0a0c14d8b6e8e6b2a541428a6e8d931214057819c8d8f1b1c36484aa8d2b068c0d681a90e690a7612d829c8d0713a4255467b8b7a1a0a32dc1bd194118be03e82248c4716742d185888c3f1f84030874e8c3706940ac460b8876101446146098cb60fb2301c43b126918060b68c608bf703842058cea8ba3223c0eb41018052040226ec4a109b9173e03e8222822305b408845af808e32fa290c56f0a4115e600981088aef011c34a45078fce1f8c22487668a0b03a408444d58062309c0874401992e0ed20a6c351029a038c20042658906120413244bb927630d44bf414d889e053224ec2ab177d08462868210886b12042428c00881f012c25b8364880317442e743ef8a1a09ca1bfc7a106e70f543d1431f84ae0c7a1b3cc6f0aed0c9601c8170863f16ec27181ad07a60c3e187833e862316e41ed8c1918150c3e60b863884f706c42de855308be0c243118c6f0af10996075840084c7120424284c106fd09862db855318e1097e63e8c8684bb09741428287133909764d0829b1355085e2608382842713341c2421185c209ca0f4c2ab03e90796155827082df004c04e4075805a2ed2037c277081e01bc03a816f03ca07a413e82831201079625a802d080623f41b3895282df09dc03a806f081e05bc0f281e98806079e25a802d199107960f388fd053625720b7c331065e14bc18e407584ee103c47389550f2e240c03a82a1198a257a03ac79719f200a414180df0f2e05bc0f2406f84ee01bc03a41e583ca17f40eb8499092a098c30581e883cb182430d843482df31cc678407591ce103c4aa890305060cd403a887d18e62504677879680eb240c20c897280df01d413b840f02de236c20e840f11c6079446f80df050612d4016834d0f2e0cc419983351122225443e825f03c6075c2fe860700dd079606f8283083a0792107c5d30c6507963cb833106660cd4448889503ca21f20b7c16f082a05bc20e890c82b7068c0ad416f98e605bc47d8c73127e0a0c417416f841e05bc47e895d0536250c3cb8335045621f2107c16f03ce08443cb8331066a210c40e825d03cb083c0f241e7850a0a0c489416f82de079c1c8890c83cf01dc3cb83350726079c14180df042221f40f2c4b5005a0d340e181e303ca333a108c3331075079e198832f0fee256a0b7c16f096a00b41a689570422241a0ecc331065e1fda0b7c1e7042624444ad84b5005a0a0c0ec834d02dd084e2c38cc083cf079c1d4890c829b038c0a641e7896a00b41a681e704230a0c0ec816f82de17f20f3c3a912b1053628483ee80eb09dc207807512a62584480802d096a0a0c0a686050c8e0d7420e890082df1e5c0e1833106660cd4448889510fa097c108414d8f2e075c0fb894880eb09dc2078189032201d4471816f04fa0532037c79703860cc419a81e703ca17ec2e584b900de089a0a6c331065e20a441582fd0f5d01d613b840f04f6240c207895504fa1e5c198833500ea250416c8cef10f501d606f802904fa33546768cd712ce25dc25c84a106a212bc0ec85fd0c0e186c0a6856b00e905363cb81c3066a14c44bd85030ae217ec13181e710fd01d6014827d11961e5c25781d90bfa181430186010c26186c2ec862f0cf601d44a08cd512ce25340fb838d12d60dc41bd896319a2234a03ac0df0f2e0c9416c84bb0426085c132830f0622098426a822f045a01d428285070b760534151867684f70cc413d837311fa09f444a82d9063d0dce25a802d06cf0a54664427b84f6107447e427b84f6107418fcc7311f509ee13e82d906620ccc4468797066a21ec0f187f484ef103c490827704f6247448d831f123e0a042a58932863f0cc413d891f081e246c46e8c73122e0b643cb8335119a21ea13dc40f1236248446e8331065e09ec44b88f684f709ec06f83670d160dcc4998503050e0c7a1b9c331065e0dca1b3c331065e179c1b3893306e70c742c3892d075224c21b3c331065e0d9c0a5831a863f12c40158331065e149c2b5831f0296040a13bc27704f71054496427792361e5c15088dd066609ec47b82771122246c13d88dd11ee09dc24e82bf0b3e16a42a78797054210a4495850901c604bc13185af119e187c494865f07da10ec1b9892284ef0cc41978277112e247a2d7c39d125912763cb82a106661e5213dc91b11ba09ec3cb82a1123204b41998335065e1e643c9824b0e7109ee48d879705420ccc13d80cd1232233c0fe81290ed910d60f4849d04c509ee48c892904f60e7c498427b923609ec3cb82a106660cd46768917045621e2207c40f19862374663833106660cbc136862b04de004c28687c9063a24ac49088f70822169419885af0b3e0cbc18d8bc5125a10d42c48bef124a113c42e47c98662128419a8227122e24cc495892111ee10443cb891f05321f24466c22b12311f2619a843510f9127e30481ea881f096420784b509661f22207c40f11fe23344b7849f081e23fc46d8cc711de00b467b879703ee238247fc331066609b447ac0070026026246cc00d0131175e00380978026025a207c96f005a127c66387970bae0afc0fc88d91216334c48988ff081e140447c81d691b3175c4b7841d0f2e00b40fc828f19b9175e4b7802d093e331c67a85d711de236c67b88cd99a6) (ReplayFast.packedGroup 6 0x1b6c4b18506826724443a780ff1286094c5fb884a8237061406c40ff8d4a167461680ff0d4a28fc2ce892b02361c0c3c7887314660b542968c35186d046e07f86a5147e16740dc834912560afc0ed80ad09da25cc09986bb0f0a1df43c68a33079e16e416a852d0efe30d44a98789144a24cc29a811b0eca055c15480d90e6a0de428b843285530ddc1bd8a4d0865055e0d281ff055218a4337846f069d04ce51f859d03720d2417c892b057e169c16a869b148228cc2968c35107a254c0468a2509e620cc3de819f01f604c42f585f102ae04cc09b8bb910d913ce0d58449106213cc53787b889e713b442983cf0b7213842f7868109e613443118ba094830d6c1ab86ff087a112437c49ab93561e2a51fc1cd0396240234dc59d03720d240ed80ad1256016c0ff820502f22894499869b000607d40958a4092e703fc2ce86a512561b6c29682d5186a141a07fc0ff0d4a06e405683e3182631b451f80d881ff1a943a780ff122325cc3c7479388961e3a07fc59d03720d240ed80ad12560b543c989110f1a20cc22380ff10ce152c528859d03720d24056805b040a2f0c0bc83771266292c20d8a5292231e4c2ce892b05aa06e41a481db015a112c222877d0f12152c4888a5194a2304c56980d894a302b40dc85a706f60dc40bc843d126629365f2825c922313ac0ed805b040a2f0c0bc8377119a136c48647938b3a24ac16a82bf03b61e1c42f883b0356045c2a58793122204c43b18a2512a705e41bd8c12922313b442883cf0b7206ac27085ef0bda1a0433584f309a2188c5db47938f0e16740dc8349015a13ac02d820502562f0c0bc8377119a24cc26d8a4b149a0e4c528474f8ece1f9c22587e08d4b196c4a986a50b3a169c3c9874f0a5a153c16a8c19186a244461bc44910d1244612a8910986b168c2ce85a707e6305c2208519173a06140ca811f04760d24170826c98331a9428385a707e6305c1b7842c8d4b13ac36d86a504aa1c043818a328d4b1a9435184aa8db71b6436d8a32982f0fcc21e474f8f26254c225874e981712ac4b1c3f317a5254e4a9878e8f27258c439474f8e9e2182194c5a309c20ca43c987e48ca70df420045f58102088a09cc1390ca6114a0acc5f502b1057607e815c97ef112c423493b81f624ea510c125057924ee1868a2086531fac3ed87d90fce1f8c2aa85b50651248e49d8c6a8f8f2fdc49187c697ef03ec07e88a0924703fc3e947638ec6248c3d7476381f603f441746738ce60d3a39ac73515c2293c1438abe84bb09743b14bdb8306115a56bc1b30d9123f634484de8e9b1d343aa88fd10991a7e56b869f109a09144114bcf8f061dec126878e92b325640ce48c5889223125e2c93b19620272499c03712650ba6174819c976f112c1a7846d10c52ebe078819c97570b3c16488269743134c4354ae387ba124a56fc12505752b7601681d6893f127c2fe4ad78d3e1fa256ac3cf0fcd2b4e51f8a258b3a06e41a4809102ca289234dc09d12b601f434d890094df03ec098425d83a209744d3828313b528fe2ce81b9069224ac017809d12b601f434d85e8935726ac22c4a258372167449580ad0d3632c247fc59d092105ee0dd859d17b5057e47f834e82bb05740bd815e94470d84221469b8b4616ac2ce85a705621a6a510c47110fa2fdc0af491f8cb61f9a483c91f0f551d0e3a187e90eaa091c41141c7920e1fa40e387549007200c1e4880e9003015c0fa47f98eee200416487f88e9301ec3a449f980fe02624dbcad713f20e5456f48b191760f24458490d921a2b7c56b839115c5016602c81f2927702c449d476384ba26da3b0c76107921d8a4acc18f12b208ea4d5c14902820c824d0c0031995263e225886092e721844b7c44b10e525ae16787dc92c71d4c12a87e68e9f1f8412a874e8e93059404a47438e86092412a8748812f00dc04b495f8ef609243b3495d8fae092440946158006256a0f5c61503d51836306864d17c11d0e3a1824f0fa9256e03d816501390cae2e6832a92b30b940428c6a92af0b9411249538e6e09543b349438ece094c3c1493f89a620da49dc07d047524d63c182570e6d1a7e34f824d04a61f5234fc7dd049220621ddc3bb17961a7a499c5ad0b5605b45e649318e96095c415492d832a0342495c1b917e924a627683e4924b0f7c06c409782da025c084474d924a093c126874c924b206412b8748924703fc3db491f84aa1cfa48dc2550e6e245e3a9891188921d42486c90d15aa0e5c568490d87260ea456e490b87a2215a483c9070e9a094c3a1490784aa095c3ee490589a61faa481c84d09a6213a480c0ad047523fe64f866c91fb092c41148fb94460e4c51048f791ee2b441cd89f291ef0eb41c989f491df0e7c1d389f291c72b4c1d689f691c30e5451248df80fa026246ec183031e034246dcbaf176e0e5451f469f89de1a7c1c148cd87762ea2465c1b301a1071e128884c829b071c0a64521895a1482461c45f1741225e1478ce0912b0f645d54891835a318a447c7f70d45223620d879490ff009c0ea4453814e320a09cc13908a5068e0d18c7890fb069463b46678ace199a43dc5c1092121e62408bc490bb060c0c780d68fef091c36c47f58dde091436c47c9839e073418e8323027e0bda3d1c03b186d1e6620e835c8f2b12c41ae45978a7e165a32ac07d00f2))) (q (q (ReplayFast.packedGroup 6 0x1036259840d0ae60a5c45d4b03815e0f0a580c009002e042a57fc5c509192bee2e0848c95ef01fc00d407980f201fc32e401f803e0192118c5b9069d029e053823095bf14ac3414ad5866614ec2d842138112084a569c2e71945144e288826e8a1f144c28785b094df04140838c3294a314dc25544f989c60f4c27c4a4b835a292a2f0c1ad014a16ec27183d30bc128f629c8369147a06541e14a4d835a01841288a4b98a60312520c5c7125528d62df8588945b0da46554a2b802a0e12221c539088524c62e283dd0919199628a801b1866014412046198396090a273c1ad0cc90cf60d6833c8463139c640861904612216498883488432ce45a9842114c9210e423882f05f6210a30cc6570c31179625a841101c217920aac4bf180905460a8815514c108d611a8c5a8c37092430d47f1910a1fc2514c42303cd1e660108798912b093c44a4a278a7a305a512c4e718c92236012888c90ff12bc43f4a238b8a30b2154c561055127de2ae8c5693eb14fc56f48cd898a23322e1c3170b8504f6196813c8cc70cd433149639452258c1cf83a7071a289a4e0c9c113ea0e7c1d38a1693eb286c1d68b7c93832e2c5c083a1143d26e61ce838b166d216e3c3885f0892216a4a1c9430836107453549b5888a112c3c44973895604cc08d84490ded25be307863692c7258c1c783a11745258e51683891469231e55a81e716711e963d288c6918b063422b488b93ee0e244fa4803874a0eac59c463d8c7a200a444c24504a62222443c245110d13d627a88c28f4b222c3d287a7888a1e9a445c44b11892216442824504a6222a405c5b9181a13e23f8c7f10ffd2026223880a82bf16e40af47fb90122b2c3fd89b4901320243fd81f9138920264ef81fb15f51fee1038201155118f656a87de89eb18f427a466598aa18f433247ef8fde1fec1268808917f112445f495f840e26e24aec0e1082230a24acc4b316c1254e0128aa28d431a8425984b51681149e281852692872d0420f8a6282df001c0b748bb8a02149a442c8bb049222123f8c80f049a1fc249dc94312a624ec4d849538402081c552494395f22b240fd89dc927707e44e04933846a1d3a496c02b08462a8a488c38d073e2cda483c009002a0272461c5bb067d19962dd84f889eb16ec27a457b830a065406944518aa604dc233845082b305642bd462186b6002c1aa8019085f0424217429d872a2e120f6c621053903ce51580f30cca0ebc1d58ba28097012c0f647cf86020c0c3e748c1879a23022ebc5d717b922c61b485968d5b1ad412686ac8bdf169c2f78682915f03ac216488197ea061415d465388fa194a2d6c5ad0b5603b45d743e1837602bc1f080d690fb134c461483d8a1a09c2411c0230d25206e0c2892c8f9b0bec18383090f9915560c285548fc722c41ea83cb115d1a3657b822b16190fe62d185a7094e14641fc801a8cd313141c1407b80f601e40ce42378b5a16ac11a823712b117d62d685ab0cd217d434642e381e20b8c136474f898e088a387c25b19351c0e042819c8dff060c64646a5831e0bda34dc86d0e1d0ede0c283b68cff045415e4669898e088230dc3cf110114c60e681cb039e32920bec9070f7d04c60f18cb281ff161c298409f8c361a6c09887030e0203fc2ce869f03720d2404f84e9015e0f7c25580d701b214b44998379086d027e07f81310d3e167430d869b12560b54420878f022e30b443981ab10ae1124434817d079203fc34f859d0d3624ac16a8c250262208c3f4884103c60dec1bc84ef013e2bfc25e8b0107262c0a0bec69b026216746168873079203fc0988823014e1fa434f859d0d3624ac16a884103c6076c0dc8349065a07c40be840193820814552417d8b3a30b443984770e061c0427085a706e2110c21e819507e205f443787bf06fa04dc200461b82621e3c34d813110c204c42ce8c2d12dd17c625084ee8bdb30b43aa412185720adc09081f28aab065406c43b7832a035a194c3c91059044e1f88ca7031a044a098c0ff12be03fc34f869b0b3a30b407f859d0d3624ac16a81b906920be44ae82bf0dfe06ac0988c1117821d3c22586a507aa134c23688c317c60ca42aa8249102d05f62d685ab01a2024c0b280910cfd04c607f86ff02fa169c41e844b0262112452086a509d21f8c2f784aa82fb1b9c12486d8826303fc22586a5103604c43a7852f09de12f43114131879e03fc2ce869b1256257407d81ab0b720b54488811703720d2417c82bf09c2169c23884490fc621f449d866b0cd202342f685f10262186c02d817d01a20edc0ca8a2290371f7c124881a9223205412487d891c312f426c486d8396073c15b481f898e173a3f1c81f04921f8a41ec7ab04921eb23a7c7eb0492209237fc7e70492208236dc4bd09b51a9640e82490fc11a6e07f87428bdf0da460b45eb837a124229ac7bf061621da279cb9911c22e521fbc30d0f650aa61fb876c82f70d6c1ab843c82af073c1ad8517095504ce35c86bb0955046e37e86ff095503fe07f81c702f603fc0e38a3f015a169c09981570e061e3c4398a33023630da0abc13301fe071c51f80ad0b4e250c0ab82a904a61bc44258a330892046c42442a98b3a169c36d852d05ae153a08dcc1707e60dc41ba811b0881055e07f89430266071c51f815704a61bc44258a3312c6112442441578266) (ReplayFast.packedGroup 6 0x173c37242a385ba0a8c15286768ca70bec37445e98a660af22e7c6e703d628fc32985cf0ab21ad41e887248b9f073c37385150b4607340e5823b031e0bdc2d38531147e072400485e91766173c12a86ab0d521a9c12d8941157d173e0e786b50e361c5436885cf0e19194e3738a3f08aa07240e581cd00121ccc35982550ab217a45d94621814a292a2e7c25b00c227622acc4550dce07ac2e785590d65173e22a86e703d60f6c1e987228ab30f3c35744bb8da60bf437644a787960f6435744a385a629320f5c0b909da07aa22ac1cd03961b9c11d8515030e23fa1aac4d109ed0bc625284da85df0bbc0c1890b05e105260a48354885f13ac1214407801615621f4c4cb0b9d0f160d883cf09c60c3a1bec89f07b61d621adc35b13722d2c1c48b3c86b72d245a9839116710d665de8b3482a305445334357860a22621aac1cf039a15a417b432794122cdc1d68b4c861f16ec18742bb926a1cf20bdc59f097504c629d82ba82372e1c50e410b96ba17445a540fd91b628dc5d2839b145d01ce1898072801705ec0054019858604c2005c35902361cc465b801906aa002c1ad842f06b2046c36b84a3094e1b1c00c835500160d6c393810b01fa101c54584051511046e00c800b02361884367810b0cb6171451189310de212442468695064e060c0c383c708aa0d5c22381190daa1cbc39486b10e420f1438381370ca50d5e36586c506ae1b0a08dc4a7094632dc08d43598df2112435d435786b20d6c1f4837d06ae1074548472d88362cea1abc35506ae0d641ad89508d9f1b3c39688f70d891b3e22284470d9d25465cf843b173525360fd81f7138d250610281f713750ade10387028327064c2d841c1896a2b7209fc53b056d01ce09f82ee804f0704013807318f51f362e38c088f8b1f343e2492f8b8e0d12490c2851545243e25a81d48c5b16842cc854e809712dc025461d8c5a18721a3c1b506320d1a485c599069105ee29c817a878b0d5c1ac84e109c60f14390470786ae0d6405180a50e0d23de22488f70a721c9a47bc44902f61c9a2c8c0b90b211c1e39085910e0d0ae616a853b05720614518480b87aa134c40548ef973a3272471c8f7136d09463d982510e7d1f3618586188f8b18643e687c48ce723bc471450f95b22e0c1478a8c84ff09fc14b861c84ff09fc5298281148909fe13f829915810ffe28783fe88c30694230867285ff0bfc5c644bf897a12fc2d847c38f860d222abc4b50aad1dde04f8660898728cc25584c3047d0ba615a82e88e7b1cf43bb48f1827606cc0ce80d701222f1a473c4bd0986313a3afc3d507b20f2c3af48d78eaa242c43948b7993a19a445b48d395a60d0c2d8421d843a13ac62748bb81ea2f4a45bcbcb047922b622588c88f3f0a3c20e87028e7b1cf4128879e87eb0fd408f8440915314ac255475d91520f5c3ae48898376035a441c88314f6106c5434883883a107c5cb487d861a22b2029c05300d9209654684171515206629c836a902f14ec15e48159112220c12488b68f970d5c60547c3830e09023d0c0af01520e0a32ac6550cc91cee1018703896a338a349ca2300d919860568240888314e4220453f8a7e28821f6cb1d050629aa1a9c1f503e2015411f400186a6012421d80010cc20fb2316c285052e0a6c536461d8c3a0a0c14a8b668c3b2a1c13e8a708c331f0c3e687cf0f9509d628882748a4b1404070852482e706cc0b9461387aa21f21b9c3730f520f2c3d0437387920dca0adc5b7026e119c0ad45d1872618722d2c2871575087e10f80810e05167e0fc81fb139112ee4af8ae6864b0c945f58ada864b0e3c1d08ad085b313041c2429d853a285c50d838914310a7614e8b7d071e2dea14ec3a1053907ae0e6861880b3165c02c89f4823b0ccc08e8baf0a760ae20ecc1d912ee07ac63988e70662307c1cd896683d707644a68941097607ac4b08333066a2054198881705b2255412d881285b31694198859f065e334c2c4831c83d70cd41988817065e20642d2859f05f20bfc16c882512aa334c2c541d9929a0cc419a832f03b230ec25d8819102e0bec40941d9929a1e5c30988d303fe011c4b08c3b097625040ec897b064a248401185d103d601ba192c3310312064419781dd064a0c6a309c94d187612ec3cb8335006624840fb87d48ba30cc41998335102618ac66f44bb8f2e08ac4a0449f8062043a0a9c1a9035a1cea0a8c15113da054c502437f893e25d41bf892f0c5a261401c839511e1127e1bf8041125d10d61ea885486ff12ec4ba849f097625d42e88377131210d44c2847f090a2a5c1b7897f0766184c21d898d084e243c095837e8c2711fc2418485199912ee45d88d7097612d401685d108fe1214309898907ca02ec4a882050d25184e24084850712184a45dc37b131218b41c489848c5b10d42e84613980226122e8c8f10ba226141ca8975071e0ddc4c444bb890612140238049097517461318991074e0eb44c4837712e9127e1bc88d6893712cc2e888ba892f00dc673421587aa08c20f5c0710936125c24a81eb0429126e0ea849f0bfa126c3098214893f127c0ea41ed83da18b25cac5c3027e30840b9803719152bde29c843c828f14b42554143828e050a407c02f15ed1d163a283d9101d050e0a1801a8af300142bc4b858376123a515ca2b09552c362b085650955)) (q (ReplayFast.packedGroup 6 0x1840c24193839e072411b418583d61b4436084e5035a093c16682d7061e095c1e383db030a123c3664149827e01cc0e7801700220724004806d02920c64084825d0d72018436c4149802200240368559027e030c03981eb039e07240e586d9048e064c1e6834108a62ecc1ee814909cd114e1e3848f08a50f360e781c916562abc1428b10827f07ac44786d909fa129c06181eb039e072c2a58541126204fc1e687130e2a1aa434d81af09ca0b3418744fd8db2152c2ac83cd0dd5139e0f587150d521c4c35f871709ca069c2d244a7878e2bfc229c4530d6a0f5c399445387b20f5435943cd83d6072c649424f8392072c0bd82cd155d08de4d48c1d138d05260f18ae5153a0a1457940c3846e052412780c2867b03ec4f6424f879a1c9211bc6b50293129c061c1eb0e02052435180c3049e16e4272855a81871a8c380814903d6093c2dc84e509fa07ac37981af0146093c2ef80c30b7219bc1a783991885052611b833d0d461bcc38281490ddd08de37e82370b92312c369433d846e01cc19e83190da50cf637986a303d6028c380824f09ca01cc17c86ef0b76139c62f833d0c76195c1cd8c42846f1a8c11b870103d6225438242378e0208dc37786fd037a21ea11bc1eb014601cc17c8236849729ac52e8285148508de0478c5e829307ac125807305f216dc448833d0c7618d432b867d08a6320437d839b0732052411b86ec8ba7216c4da878d088e219a2c6c46d04290b7e5f78385099216320f6c1ed05bd14f65678287157902de05b801a887b10f42cb853d04e1173e5d48c491802159403f803b0f4602645ff8173084e1db20e0c02d040e17fc0e045bd8922061465345a588da202a2cfc03f01d6109c087404b8c1a012a261c02119a1002e00584c28adb002c478453f801622a20a3c00b028d14c6005880e8977002c51544ab80162c320a1c00b028512a6005866488f7002c53744778016185a09dc00b027511a60058a5088cb002c633445580162b7a1fec00b12e50fe600585ee87c3002c3414339801632e219bc00b14650c06005869085ff002c34b42fd801618fa17dc00b180d0b76005864285b7002c5e341238016048a00dc00b00350a9600584aa8117217404542a3801601ac32a80d685431694556427f883a079a0c9c1930d7e0b44384419385960b0c35e41918322064a12bc1cf0396205a11bc5b705fd08be19b87c4845b0be413f415b8616056a115c1f70b3d083e12b85e0822b08dc08a41a18f9201ca0a9c02d121d05060d88152827b1fd40f54139801608a40f58c32826b12a41fc4119849204f208ac4c70be9025617d87ce80e7045404a8701026a04640d086ef02721bf4626863b0cde06c403984a509b60854234845d0dea1bec62881408273045404a813900e5050604a80730952005c43c814107fa163c2148172834308ac08ac09500e6304408a418183d60604125824f0e3d060635681ea822b046422a82fd03d60cb40e781cb039a1a8c38086ef0146139412781ad0b7631545828ae9129618cc16d82dd0ba60a8c33a81150bd21baa09cc3e317f904d604a807303d6093460886ee826702bc32e4119812a01cc60881cf039a01cc61786ed0ca61bba04ac6d3012a1a8c099890707c21bcc0e781cd00e630bc37681eb094a136c380822d07961bec2328138812b04cc60a811905fa025437581170d7102563778135023207ac12581810342028c05d832d039e00540e58009012a1bac0478a1313fa2394150820e82331bbc0c081a1039e072c29f82a5023208bc23d86f682331bdc08c86b885fb01cc0e781cd185e1bb2152c073039e073461781350dd908be0f5824b01460cb40e781cb0ba618cc19c82bf027d08b62e08bf28303060411682fd0ddd08b60e781cd00e630bc0c084bb0e31060660a8133854a073c0e68073185e07ac0e5856d0dda1b4c37e8135034a060422a8ae905ba08bc11683010dd604cc3778c0f0a621b62180c25b0dd106060e781cd00e630bc180413388ee07ac19681cf039616f4626863b0c66060409986748adb07ac039856d0d46303c3fa456d8fee07aa152c07303d6005400482a5181e1a8c04a888f0da6073404789fe854b073c0e68073185e072437784bb16162aac00b80090dd20a0c08486768457303c039420f841e0ce2039c0730e0a0a9437483090456152c2e742a580e61c142db81eb065a073c0e586b9035204fc37587010592139412688c30cfe13d45738947162218cc2b682a50ce919fe0f581cb039a1a3458f45cf83d6072c0e685ce845711540f581cf0392072c0e68bbd050a2aac1158aa08cef07ac0e581cd14c2296c1158a5880e701cc37745cf966a2bf41158b0e88ab07ac0e781cb039a2c2c589822b15e904ce299867e80e707ac0e780170396073400485cf0db21c140f1845500e61b4c09986e9061a03ec0848a5888ab07ac2e786d903c6073c0e586ed08aa1ba412d8af48b9f1bac2acc1cf03960b5409f4133895212940994531802207240e5800915622ba4036851583f6272a0f5c6e70396073448081ea86031ba437683010da51156374870506061bb21e8c1cf039604fa0f5c3d10dce07ac22a83e487a31b9c33b8515147e156434a83d10d6914562e786e7039e072c0e685150476169c2d1818f0a620bdc37086df0dba096c04f8b188d2b07ac392467788aa) (q (ReplayFast.packedGroup 6 0x122e25384ce83f31e5c0fc81fd12310c963328796848b0c9410186528433091410c43678b6e0d9c245435786ae224a04ac09510f90ffe1ff89970726266a1ffc3ad072a27a2042c085044d0c2e30489d115de07ec55b40ef81de0ffa150c837061620aa07cc0f905410fde33e83f7109d14562d6826c82f705ec55789ad03fe2a7a115cab10a2a2ba20bdc17b0456081410189bc8ccb25140fb891c894f021c1c0449b894e126c332468d8122024c00d46098c12270c0fb89b286530ca4419447f864611fc18e468383c6209a33fc323163d0b1e16982c70efd0c2e18587ae8cfb0c2418387c084031e5c33e820103f2233a33ec79711a207ec48e46778fba1d9c16487d884cf099c16b42e785ce0672192c3250cee27ca2b3c5670ffd15b64068779089220421bfc37f0ad919de192888a8ceb2ad459c8a65164a1e7c332cab515da07e459246638662067232ec68f139917e65928b2307122c82219c2f101de10ca25bc4b70bf1195e47d839b17251956530829b1669194e24183a107122822327c02b148515d6257895889cf15d42738291152917be0178ba70bdd190e0ca82b1048118fe04289568c6b0dd42cb8c248c3b003465881848bdf11e42f7461785c209bc250862e8c1b0cbc305ca410b8e15142fd4609840a07fc55345678ede11243fe44278ace158c152407d865e01f440f84268c0301a434c45ff82da178a2fec419153117ee21e84da8bcb04a42f245f58b4e16742a742f791762f52172c56305ed087e172821e80df180403744d9887a136223bc09108ed088626582208bc305ac2f045ef805e1d2405f45c980f60272173c00d0b910886173822083df015c0f74171836605c2067c0cf019206722f4c5bf07f5178e0b78bdc85670acc132407197ca01c222cc26307e722cc45a84490f0d098e131844b088e22e2093c51901de0fcc0934419883a107c20c8bac828712ac0a184588bc323d404c812700f5176e26482648a93150c2a482648b93004c093458587aa1d6a172c2e5033915fe2bf858504c916c65e589628b5f149c26c45ab83ea04ec16d819c86fb0df4450457589ce293a2b6c1270339108e211829b0e05156e5bc829b14e514f607484888a4f11a417d45178076026206bc1b901ad0a4e1498ace8a270f3415243ed8ade15d459a42a187da0a82288c4070b1114261478293157513f61478ab489df06240cc80d681c303842fd843b0c12178a273c28f05262b821f6c29b07d9139625784b3153512fe27783cc849f051c12744a795922c940fb8af8893707f41018aa489130f341384219858e078c10c4485852a0a5c5354483940e2ce41c78b36890328ec4888b4d07122cfa069c33901a511fe0d983b888c3187429e8a488433082c4b78be8828b08640a28c75047d015e02b8055033910d607a851703c90f2e1e5843488af00c41874453810a0672222c29b145104be1c183810992115a096c12d025e04ac523412d935a04b44ce406380c6323a05fc063017d10fe0318512887b018c25f43ff80c60ffa213c06311a50ba603182e8881f018c2b6421f80c6087a13ac06304e90476031811c80f7018c03d415580c605521fdc06315a90f3603185108773018c65640ef80c603ba1ccc06319210e1e031866286ff018c5eb436d80c6301217dc06305f50c660318bd0861f018c5e642f180c62f22132c0630b610676031819c84c71e74222879a84bb0974131880708922012131c44b101109763b88773088a1dd2127c4690a9d091e09b8460844b008c0fd85ae830312c40c0421589420e1a0dfc0230c9e181c0d6c1fb03a9066e02881e88327004c112418580063262031c06306fd06061438c3e829b008c103849a829300c4084413f88762f8208fc4b3050a149a031c47f090a047c0c0814d12d20e741d5898111d60f941b8837b017625f446a8049004a105409f89090256018c2ed8649176a052209fc11f0302053409f8987030a09940c5c4a109b506160c0811f029a25a41ce898106e225f42418481130610ec0c2845d10c906160c0811f08fe05344b4839d13020dc44be89830876120c433414d8302047c23f8483090a0dbc1bc897d11aa0ddc4c08489029a24242cf8983087622f41e588c883030e441c5818106f20dec4b64181872206041c5896d06e225941cb89790906120426d84a1030a0fec4b8844f0c1506161cb8391030225e426d84a109be14bc21b8265085906061bb838b030216ac0cd818b129e036411f874283030e441cb83990716066c0c5818106ee23b401d80d911bd060663f8978823f098c08f414d88fe12140958372829300e4493413f87520e5c4b4411f89021214600811f027e0e8c1d7837711d904fe08f88f3074a0ddc4c5411f823e25e41d788e8823f0ea41d588f281c7117410a40c3800a2e9a05fc02f191d01c621e811f087d000600086e880bf0ebc59f400180021a8a02ec9f114020a1450840018292060409f80c3002200240368193030a1adc03981cf002e07240df81cb039a00240008abb155a0a1c521810902da27c455b83af05e22ae2000c05f00ba0ec40d68b1d16120fb4084810f02da100c5088b5f017e01c45ab85571682109c5ad80e3029a14240008b4f07722d1a0d6c05f050a0a6c2598ae514ba0424087816d0806280405f8b1903aa155c2fe8b150b9a103c1b68b16830b) (ReplayFast.packedGroup 6 0x18c02783b91286210c5978b3515620af453040138016032c005803906f60dd41bc808d091e0cf42a3854b0a5a14bc5fa8013013a072c252801100e6000412481a102060c742d185690cea2c0c25d824a8027100c19a8331032e076413b81450d3e0c7422187030026252204ec00b06f60de419e85410a5e151c26c8147060a17f4034810306ea14b405f85fb0a962fd42478039005e0dcc04e821d18b61a7c1bec24b0ce90dce04885ab064e120219ec00b06f20dcc19e801500e6125c21b4373865e0ccc16b87f2867b002c15c80c700d20de4219868d08662f7421b40cb819617f205fc18f018e02fa193c7770d3d040e06380cb02050b760b58165033906d6061800b19520cbc2e381b50bde0d2216cc869089221ca122c245148509260f586d904921c02081c2f108ae05b4039868c805700ac08142cd8792215a076c0ed094d0aee2c084de80c700bc0b0816700c50ae62fe800b86f6002a154c2f1021d046e5c3811b0d360e4450c42698a0e246c4398263986e1e3a029c43d00a50936415877d05a61f5a078c0f101da198c13741fd849a2abc52f829b1655035e182838480bf035c503805f1679035e06b83a90756283a06bcb5d075a2832035c2d1059a1e0a028c447064d004e2b683090acd002e1bc800b002619c2019c4c500a1002e06b800b09821524061800b00660dd4035821681af09a401983750b62071c019c0131416200c5a9401386f2004c1ba82690cfa00cc52085b0806709a433e800b002600cc06b8375038e124c13186a303fa080c655867318b62aa2134cbed0015035e5f689c080d732ac3a1404d9642107452f401386f2004c197800b009a21741db81b901ae1b2405487a10cd20146264836c809b004c16a85c709260cbc00580330d4601342a58545060a10dc2b2849312860ae43c3837d18221a4416e83a10679004e1bc800b002601440448bf10d3e0b5c19986970cf901461548013015e0b5c1db825700d601a429d800b00360dd465583c318b6131413482a480270b5c15483b704ae2e1403580690666002c5e582d9002602a4207814900a212f4254405197960edc12b8b850a7619f401984c106e615342a582a50576250c15580f900a10dce2608053086d0b665e58669042e313c254867c85532bfc15442b989ae19f2154c2d700161a8c15484d505b20de415c42d986ea32ac3a642b9916214ec19982bf0cfa134426084590282152c26b894305721e9427084f485530de400582a9038e19f2154c6530186000426082d900a610dc15482a480a714bc26b404d8062014c0264305898a176a16ec7d30e820f6c3e842bd85360df2026c653065e00c40a4806d036a01341cc83c30b3a30f2134c26905790aee1998901097e0af2154c49f0552052214ec09f189e1a7a131c74507ae0f543a3424d8a12290c1488a6a848b0a6455d423592d61d9a09ac4fd14c9014644d889f079e2282005c00b00a2222424980ad0d3e1aba098c5c109bd01461bc8050811717a416b405192c6002c277860b0db6002c24183b706ea110c028813d006613bc330808b0262091414e824d0acd022e2a282bb05ad0146005806b0d52120c09e82a500a20edc1ba844304c6051c16e82350bea022c0f4813485bb1aa409e84ef0b5d0aee09882bd0a9a055428942b985f615fc039424b86e617e20cdc655156100d635484da8017002c35780350ca6030c1f9400b8d5e066c249874d12c6123c0c3800b09422bec26b419b8336258a0fcc5c70a760c120cdc19b0d5e1d0c0c58c7f03f1066e4b180330d5e309431a800105720aec442819b0a8e092c16e419b98b60f0461586a703360a741b984e68d4f1a9c39a42b98a76171c16a82b90496153c28682a48d5f0de424146ad82d20ee2355ca6505362d5a125c3330a7610f207cc0f904951a9e3af87610d4e2302354c8e718b51a9e1e488be8d471d7c46b469b970e285a2d8c09f0d3e313c65585b0849b09343fc456581861d0c61288b6888f111c6428a0e8a931e8406b44478726111a1c0c66907060e042b285488cef23bc65544bd813e313a254c7f10c7a1f8c25e83c9110d111e1cd8a06858f0b1c33b43f3813e12a43a1426384c60fca1b9c3730fc60b4c31e42c7858e20e4165878284c7100c131825d04a6111c3d387a8888f111c45643f38f4a0fcc129825c8d3320543f7424d849a1fb416487688d2f055426d45fb87c20f0a2c0c5810bf5009e06f80268ca7001c6134525906620c4224877c8733194c0b18398864b2c8c501839516410c1616a888085ff1ebc41b830510510536148814c811702a4045400b86a2002a0fcc35105fd05160fc8324816302c40a24351947e0002013c351004d104e20985248c370c5c5ca44bd84a6186a174c33305d1055625e81548ca7052407383988907194c2418b49072a282a0abc15717a91a5614a829714f117f601788d900d901be017806d001a023403785ee8b5b10542fe441988322092267c5ad099d17f620d85fc8d232d04559829b14c5139e2738a74848b0a74122849a8d0f0ea45a9467d8cfa283c3438a0a8cfb19f459c83ad16a919f61d383a1167d14fe29f8b248ccb27741028ac88b5b16b41ce83a3170116de564855716f9119643684648b5b2e2c5be83a9171114fe594839f1641149e293853f0fe5133e5c78b7f073e2e22253c0f10339))))) (q (q (q (ReplayFast.packedGroup 6 0x165c31e836f06e216da008c02f00220274037877c802300bc00c85410a3600442e381db0402156406585d30a4a14bc0a382d1060a02e43c6402f803200440ed804f005e03bc2a0851b0b8e076c10085d30a4a14b429783fd09b2129402a878f0efe1e445208737035e192c1ed808d0ef60cdc18c405588920b644358a410ea2018426989de805f013c00c801103b61e3401780c300aa14bc1a38763021a04b452b81fb1345015621c85410b8e076c10084d900a900be0ed802e809f00642a0851b0022171c0ed82010ab2032c2e985250a5e051c182804f00b202e63c7879114821cdc13481af07b6023418c84e10622117c4d58344811b1e3c2a8842709561e043c5830308be2f7c65a4059889229041348c450ea1013e520878d04d2055a00cc0110b8e076c100862d0bea153c04683fb0a6e14e429283fd0972013c02c8347017e02e43c7877f0f121d941ea81a508de08c433586250e1e006464d87810ef6096418a8666817f1e340308a410ea5016601780b90f1e1dfc3c8878914821cdc1ed805903c207ec49d8acd0a3a02fa02cc1af1966016431440b9889201845208750805f00bc0bd404f935a2784142829b13ae14f44d1402f90ce20fc3c681e11966290431382690ea61844030820a8023076c0318011009e047405c802f009e146c008806303b6080406d86b90f1e1e0c3c8825304f60f143c5878509560c6427681f102f5036e017804f0022018c0ed80db040214b407784490a360b6443588490dee094c13d83c510ca0484429402f809e004403181db005e047629780da805f018c3c68011009e076c06d8875040215042a384d9109606a441f88730dfa051c02a8439054e00bc2138844809f004403181db009e02e60778524809f17d4008806303b6080402786b90f1a1e3c3c1877f0362094c46183c50c6e18cc3c2862517f6047429382fb0a6614e40bf87890ef61c3c65980b90f02078410d8242823b1e3c031878304a61e340d888c30c7619bc2c68790809f18b40088063009e16fc2a785370a720ff416c802f035611241ea884904a6230c31c868106aa28d2017c84b107e219c0d48253118618dc312870f003232cc64d88451042078412c802e809f004403181db009e036e07785d2809f18b40d085f503b6013c0b482d901b611240a240db82d20b6431681a1009e17d40ed82011096036c0d4825309a216bc26e84c109ea0474271885482d3076c07740db81b621ca027c1db038e013c0bd81fd06460c740f8880108f61ab20a2c84904a60f1442980af07be0f0c5ce817a81b7076c425883f0352094c46186370c4a015465981e102f5015643380c30289004603181db040214ec1e880550022146c2a380cb0ba614b4297824f060a036c3c6878f0f061e44129827b078a1e2c3c2812189560f8418c40db87a2036c0e389c900c2245a06dc2d9023a036c224884910a6094c1e2411d87c20f7c09940db90ea212c0d48253061204742ca80db09e9047606d836680ab14944198835105622c412983c5105900461e881db040214ec2fa82fb00c60154008878d0f1e1e0c3c881b104a6230c081c63b00b319bc2c6405587a2076c100853b0bea0bec26f401180c600442e9859706de0dc4267401187a2076c100853b0bea0bec031810300aa21cc22488690022016202ac0630bea0f440ed82010a760bec081812108920152081c1db0402071c027817b03fa2abc5958323063a04140838163050a05a41808b1105d20e1c08e405583b6018c0bd81db040214ec2fa82fb00c6040c34f80548207080429d85f505f602b40818ba1002302b42fa862d024a2f542cb8bd3192a11fc3e5869d0436004417a410395962e4414b828516ee040c5b1412180c6212c129812102af31143a9412187a2076c100853b0bea0bec090814581b61fea090c84b10ea0cec31c86810c6e183c129806303b60784105812b028a015609081f3009e0ad402a847e828b21d4425830900c602b406d84f716ee29dc1e3832308fe05b42bd411d80ae07ca081c2b508fd03be061817a81970f4402c8bd505ee2f4c0ab83ef09d6109c18c40c3973a200422140bf83860ddc1b88ac5158e0d3425884b71119023603185c707f6023404ec09d05a20b0c3bf409d8ece0b143ec408d8efa1f5c037c2cb104d01ae2ad8ac280d303b41394063849a01ac11a404f97762c7a026c3d90b09012e2d68418806b10ec025402f84361a94217401593de0e3c53f4013845a1182008c36909161f2a005c00b06f60dd41bc802f00b600e4009804f006a072c00a801100e60924349847900d201bc2a3854b0a822fd42328063058e0132037c1cf00db250c07c870a80d301cc0b68b0080c707ac38e86e30e560864388404f8312065c24784430ba500d600580cb001600e41bd837506f2123c05f804f0a8e152c5fa82b900d2040c01a811d184a0c9c33a854b00c62fb4163853e80c70efc12540358a8e152c5fa837b006a027c151869e806b0dd4005837b00d214c41df85470a962fd4247803906f20df4005837b00d214c41bc80350901013e005804f00d202fc1bd848f00260dd41bc802f00c605bc2e48531031a01b41ad8327013e171c0fc8a4106fe0db457b84ab01dd01b662d82b10bea0a8a031c4770ba5013e00580bf06f6123c009803906f200bc061865300da32a40da83f300de) (ReplayFast.packedGroup 6 0x2b0458e820516d2054c30285d900460dc45b5806702122d9208bc39d16e5044e0828ac1040a008c1bb859f16de0dbc5b880c116d610ec024882303b20192078c0f116d20ddc5b783a316e504160828039142904160208b6907562dca081c01f00922daa078c3a916e503b6193874c81c7066c242824480af015c0fa40b7816e03c2062caad129a2b92052c6a3014706d45d940a18eca1efc05187bd01421f042da81ab0f5603143d98103014903163df80a30f7a02843e0811701421f0405181050f7902863d580a30f7a028436984490f7216fc203853907f609943d883350f2e078c3d640a584a60b4c19f40a394461cfc3d5806101461ecc16987bf04a21cfc3d985bb07b2188400587b507ba273a051c0a315c61ed2051c7ab0f7e028c511873e814706f40d3825500c202941e980c50bbe1a1443d87c10b66134c27c40a18f7e1d9405080e301461ed2071c7650f560284511873f00c2069c04f84e107a6029451c820f0bba177c3d986510d0a124c1da84f706f60ddc04d839303e502863de844b0141028e27687ad0f7e0f743b280e31446124c39f87b3014616ec25187aa81c716743df83d9185a1cfa050c0ed035602843db87bf0b72027c27085a70b4a1f0408987bb09f6300c07141198016004208bc73f08da16d407681af069e19b434084d302fa13da082c46d0b8e03b40dc87bf0eca134c0d5834905f22f8c2ca815e81db0f543df40a188921ee2029c00b01a9005e01e800b01da206c02980eb0882005a029c00b0372034436c8338802f005c3e6891f090e014c050825c80a71f3400581b901da034405780eb11ba02a406a812f068604341bb832f0352014c07940ed8bfe1f32069c00b01b10286005803d03720414050816d01a50286005803d03720cbc08283390b8e03440728348807b00c401b803d007e06e419780d10c1a171c0508545047203b2050c119021a06e416a803700620344050832f11ba206c36480d5078e05e4001815706c220643b387d50fbe1eac3ec832d08fa28940cf81170cb217dc09b87e5194e0daa0abc031006e206c2218a230a0d046660884df023103b60768051040a238a08cc037006200f401f811918220cbc46e81b910361b240bc80050b8e0b545e0815703de09dc3ec87d70fd61f6c07984730a3e096c1c08b7284ef0c2c20a8224823300dc08380311196028406a83c702f2304416a883b103a218c3f088610b66134c08c427590261a0c3eb4273837209c60058c5c84df0fc42de84910b422f6a128c2510f5509b664e84ed056503960b680e48447132c1114269875a2d0212cc377086d05be07c816e849f0e345a5424d8a6a2132125c57307da2d82121cb5d0ae22d7a11cc3050f4108d645084d3114508c62ce85a30b15080e1708202836b06d4200421d91c60814076c3ff0439020e068805f0106097a043c08707050166076805882f70fdc150405980b217c40bd40fd845e03f414b88e2845f195c27941ef865e23740bc81ee845b0f2c166887282031a2c2f38100844f0e7459f42258cba1a3c4d781f7137d08764f389e303e70e6c4ca40718b2e01c20bdc1f3091104266628696811b058c084404f809e021604686648103089c042808105cd05a60b48a7a82df05ec0b788ab08c62292093c195024d02d605a861c81c3102c070421b80fe0b7a0bdc17b113d05d618687ea827704ec0ba4219820e041400d412182420992109c943105d082e10583d507ae1d52105c75307b221ca104c281155904e609c8337047d01ae035820904160a4c524420b851a0a2c529406b80d61a545668299148d0826147828905222a1a101c0ed04d908065ce859103e107fe5328b57156a0a6c5328b57139e2ad457684b3025608920fcc0f9009907ce198826c83db102439641eb85de0bd42b1827083b3125419585d483872aec57981fb13a906d60ff81f7136106c621382f2835322bc21b41a599b210fc11c851483432fc4109859083230aac66c40e597ba175c07280e7019d053e52a814f13f506260c48c3916a506264018a07073a282a041c083042d02de15682af031206440ce4095816e18641178094816f08bc1ab8618816702cc05b41938f2a12c46204189833a0bb4034417f84da10fc13780ed077a17c20bdc8a308be22720b7c45b08d6229a0b4c9ef072a29fa0abc26f0be210fa0a3c15509ad014e2a1805281e303c4138404d809a1d720a2c4c9175104b660d89e7075e2652090c4cb05d6064c13a411d8102114a077c09b013200342f040db966a2ccc2b78b3081970eb44f240b98172032c1d583ad171d032e50f83a9143902e65c08b7f075e285a04ec9e10536268a046c203041226c2008c08d01720042046c011144602741a581c70002023426f8bed0db6101c2f482c7064902fe48287e8813b004404e80b986ee2bfa04ec0110696288c031834b038e2ca459083a9164d023651188fd013501be1c88b4c80b303b41384055880e17a2027cab5139e081c592402f8a521264291401987be28b2008c0110fae0064031809d065e171c29d854f0196141a00cc0110fce1d9c0d587e90fae076c283844b0a721f8465e83f50fd600643ec802f0fba0cbc2e3854f0a3620f4027831909c2027c2d2404f8db2109c25587db0fca0c0c12d81ed0256275a017c539197a1fac3f381ab0fd2040c19d40199162)) (q (ReplayFast.packedGroup 6 0x29e1fc8a3c81272cfc2e88b36812301440d4867c8107233403bc19d0956035a036c28f02d101a63048225040a07dc1d489c4800f0d7c0038ce88057055c01540558b0615f40ce404b8096193c559404b805a00a45314047808e2d541138b5c808f011c59c83a31679011e1cf868680570304311811900560004608805505ad00ae025852f00ee01a4015804704b2012a034c113009700ac03b80c9019a06cc60881f30c3601b401c8a97031601a402581d30a860042025cc7f014e027c627804b0d3101b66088083005601dc04880930192163c0eb81b303e601b409186890ba5029e07c821280db07240e7813d06be01b2041c02b00ee03342a5801080ef01dc1bb802a80ef3044041813d00ee1a2400588cb015a02ac05487f1179e086412140838016232c0d980af010501de0b8800b11b900ae029817318220a74015404782da163a015c02b01a6031c0568235043e02ec4e78047041e163c0b68b5716aa12b40208b53156a1aac2bb8813105a0e5c05340478056024c297835e8057087c11a8091048a2ce40158b49042e1a1c5aa402b843e024411a80d3012608e419c818f02e6308c12280c701d62c1c0e289cf16720374056819500ee011c07a8b19048e299459c814b050612d4210802a808f2994012834d01ba2d4407b841103be2ad403a80bd0c822c942e58191008e2bb2075c0eb025e0d6a123c039156909160b98c110539090e225869882e7034c056818f012608d411c8339127a170c18b80e902e5034e0d980d284731a242528ba913ee1bec37e8bb10de508d60d98270843f06cc13886890459023e04780a0835b08b4139820a8047008c0d6417d84de166c0be40ff8852142c07f417d8b3205f2107c113152d080e49f883483df15bc20b811e81e30f9c228401983de20743f0820301e21e1c169801910be21841e28850803300642e9420390c2094c3f041ef903a211c3c381ef037202b400580d10b8e28c41a48bc512b6015a0f7c1b9015a002c06885c7069200e45188a4103e6000c0fa86610476248c04f8c7f0c2e0c54101854b01f207ba101c99f14d22fe405f41f381da00c401b80d083df08d409589d283c7027c11f874c823b047456940ed81da0aa208ec0ed0239015e076805681cb03b407240b781da02da0f0c0ed04d90166076805883b303b410140ef81da03ba090c0ed02410206076808082ff03b40bf414781da051a034c0ed00d1035e07680d6806703b401941d781da0b720e9c0ed057506f6076857e819f03b4067407b81da01ea0aac0ed02a906ee07686c8836b03b41b641b181da0c3a0d3c0ed05e106760768264833703b40ce417d994e0fc446241698522007a0a9ca05075a2cb20a8c0ed0335045607681f50c2a015a078c1bb07c6054a03cc539194d01ae0a8817c80cb03b408a8241043d016e20d841d003d00560328a7b06ee2a0400a8a8500b60e3453f405b80ca29ec02d89ef002a2a1403583a7150101ae032837714f5016e02d80e680cb005454283a91505016e5308015150a002c4d2805b1492019453d83ad007227ba032c00b134a016c0208a4880b7005454284af0176016c03280f106e229f2032c0ed002a2a1454080d50aaa1bfc1c6839f14fe29ec3d18ad70b9d005600a806506ee04245398a7b14c201e4441806a80f301941bb8a7b09b6137c26081a680cb0054530809f00e62a045f68a7f071229ec032809b0a2e06dc03c822c80d701ac39d8039149101ae01c806a802b05a45f6801482d32fb41bb8168834f29fc1c881a681db06c43cb81e1066a0cbc07641b199e60ccc19782c6835f02cc1df41998256272a00ac0151501065e0cc8238824f065c09341a9898a0eea09cc351027104ee039813a834b01cc0d8415999b6069209bc4710b7204dc2a9824709e205620d3c587150501960c584df00ca316411640c182120462032cbed07c204ca00fc01f151a019454d83a91531019608c89130d2d007e0d481a70016269c1b78a8f00920ddc54a8a6b018201045298023003e019424a85d50b9a0d941d98bed152506a60d3836f151e0ddc54a800b134e29ac0d4804114a506a602484e5003d069e00589a70082294c1028a6a81e30124078419b86da00420bec1770141057e06d87ea813300dc04c40db81b6092c121406f875201ba0abc54b0231054e05680d2822f2bc44fd83ad15d5039e01d89f8811b039c0464113822616a46628cbc8227002c34b8010820b07843cb8696820704ac20940b7879a02da078c205104502f6103828f0bc9019e25980230522081c0eb401f8182208a009cb1d020a2b040098a150016276c102801f16d2019c302887f16ea0ddc5b7838f17da2db2033cb1d0026285400589db017a041456082050bb2019c081401f963a004c50a800b13b602f40828ac1040a054c30285d907422dbc00f837116d5007e024801e802703c40098b1d00ce2dac024810515820814011811316d20ddc5b780c11046019424a84af0baa2dd42e68bed06ca0ecc5b64113820a2b0410284b502a6208c30280bb0c8e026c0ab816d14e1019e1b8836f16de045c5b44013820a019c0098a71163a0414560811313b608140e986050bb2191c0ab8b6906de2dac02484c282af041456084b50f31044e0828ac106f209fc5b4406780ce03c600589da80cf03c45ba8b1d02262da408b8b6f020a) (q (ReplayFast.packedGroup 6 0x2ce4018804f0aad00c6592803d005e2d4455a8031008a09e41448b19165e03a42868bbf042204e414f8c5b06ea2bb424d80351685011601588c68087002c4e7403d801600ac5ab8b39156a273c44686450cf200f458c81ef023e01145aa403d956a2d5c0178b5100562ce44e7888d0c8a19e42068b2f085a03a40888188805700bc5a88ab5007a311c5ab83790a0212cc4e78043164a00ac576836f168606fc09f40458ad6137a021c4b3052223e4033402b839600fc26f815500560bf423482a50a0a146201ec03f007a10ac5ab403d96aa00bc5a88501007a1a2c290402380462bb201ec02f16a22ad45aa856f06f2273c0a68b250a02193432f836f16860124301843b027e2c641f5836315da03a40f4844d089e0ec40f2800d042a2d22017c02f0b3e011a017c1090b3e2c945a98ab5167210540178ce50e062d5c14480ff165d00be005804e805b05ec33f40198a5e31a400085c100321442013c7c7021a005200fc3a307162d3200ec295052e007a00cc131185a137c63f8bed0d12026c32d8491091a061c1bb81e304bd003e2c7800502bd002652f8005800a01a42e38249013e003c2838539033a12ac002806900321f6c3eb80090492003c28387670fce027c2e38539033a101c3f583030356184c3f24019800a01a42e380190bd61f9a00cc00500d21f5c3b385c71782028407d819f0012092404f84870a0e14e40ce8be7080e1f943f58175026d003e32d800480131fa40348005838e002c14e813d013e05442658005084e18ba002c1c70016004404f8151053a001409e805306ee00240078427038e0c9c34f829d0466002c4658005012a307c117400f838e0a74002800b013e054402983770012152c0ed855f183e03f410e87d680132b4c04480f2800b31fc14e40038016003c001811903b6001400c800901460074057822c803b003c0018009001604640ed80a30032082a004c1190212003c08c854b06ee00140ca83710886006400480c9012e10dc2e9400986ee01a402f40058006002c007811903b601a42a581c30a8a0d042e38027000a0074112841b001200bc11d800b03b6070c112841b06820dc4016817f00b201c418a83df09be03bc048402d8016070c0628503017600b44d48a4312a606c40d38bd900ba00ac1d688e1157100b6281802d124100be2d185c7039a01940ec84c706e20a9427f802f01f2012c551402f81da06c40938a27178202d40404009801e04642a2802f00320022017c1bd028d002600780030482002c0a8822102320d042e380b703b601a42a5801d004e00240008407095600bc08b806b046e01740fd830b075e2ae2017c00b03b6152c04b830b086e05ba004c00b03b6070c112841b01a203940258008803b0ddc013401986823282002c01d004e000c005800f0232076c2a58545068201a42e3800501a200f41bb89430212002403e8229086e0062004c00b06ee1a8411281c312020f7c1ae80590c8a03e433c8939005e2c6c2b58202800b009c0078003023204241bb8009000a151403485c70086025c028809100ed010e005811903b601a41bb82250212002400285450b8e010c041806f0615009e001800f0232076c24983410016028c06c820a80070154007800b00d230c408c8341017a07c405680b1014a13ac0fa80570652021c001804512b602340bc8929156a2c645328b491416152c0828575004d02960078119068207c402b80a5036902c62e3800f02320d0424840a5831e06342d1811d047d015600580111862003c034834100aa0c4c05e80a5016102f6171805680ab003c1a08c3100d2171c0ac80550163152c07c4055801e0d042e3806900aa058c02b405582b230c40e5832103e2015405280f880ab150c02a852b066d02960c281f4801f003c49785c7187a3054034854b03b6042405281f5018606140718524814b002c11581c3014a163c17f40a581c618ac00d406b8e96209c41988130c9620d200dc2970411003e2e38349030601cc007842705e9003e0058069125e076c007822b0a96171c61e801b02a21f0c05e83e90149006e034806b001624bc0ed800f0456152c2e38c3d098e006c3a7881f014b15e407180a104ea053a00dc92f0b8e0d240c185a305e6076c0058069001e08ac2a581b9182a01cc64e80b1021202945f2800b038608940f682a509fe09ac00d801d1546064c14b8571157101ae2e38349037230f40c289a100d502f600585c702a21f0c111400f925e15142e38349030607d4006800f03d624cc09081a4815b08040568bf103e102b6266863f00ad01a605e80ad00d2046416a86770e8502f60058011013e0dc403480ad000206d425581a10e8502b60348085801602bc0dc892480d302142a280bd0372076c056800b0b8e01a406880d5032e0ddc10e4069810a171c05e81b90692288c16a81db0016031c0348377035a028a034c08505aa02f42e381b90692031c05681db0016027c0a8814500d22432063c1b9022902f6000808505aa002c2e3809f02a21d0c3218427017a07d41a9800d194502f63e1823d06820472052c377014902160ed800b0b8e24ac1a586a307ca021205dc503050e24b204ec0bb00da027205dc9ad0e722672056c109015a124c00585c712561a8c0ed8084815b171c084892b06960f92055c2c10efd02a60d98c8900e61a340bb81070275) (ReplayFast.packedGroup 5 0x8c2017c0190016155408c805705ae095c37f804506360c8c2af85bf011601540f084e9103e00bc152404f809e002c00c805280af021402aca23045a013a029c5550dfe06ec1164051800a272a027c0190051012e02d8556808b002c00c80d4807b00342f1401982320f7c0608377000a00f40198018807b03041bb8016802b2ccc00a8199195d00d605c8bed0235009e30f87868033005c5d4805e802f042c03780928023004400c80170296288c3aa808f013600140058992803317143f480270f1d005e0508cb7002321cc131878f001600644398017008a004200bc0350fd21c0442682d3002e002c00881090a9611b42888876806b16642ce800b02a1006665b8018804f01842f64019800a02840cf801910ee00d4426824d034618ec2f9802710820b240278873007a21842e28c2d0eaa11d4050808f02b900f60278873007a012a027c471002d00f600281a30c7618c40ad846704c20e6c2c94027803221dc0508005006a21340d1863b0c62049401380790079009e00c8035049a0c8c01340358cb600d2025c17d10dd00f65e980f110dd00d6439844b10c2028441a80fb07ea00f402280090292004200cc835003221cc4c780350a7232f4022c2d500061fa201ec2d10fd100d600c887301422134167846f002d006600c810d0b82028407d8c2d000a1d5404d808f13d9005e13180170f26218200bc005090e1c0433d83c7014e08b2007c12d0069003601e816d00e6058401b800d001e033c16d801700060b5a00bc01705ad003e04c800d82ce01ec158800503ba01fc006800b02da01cc01b8cb70a9604242c7814301b6003c438887508ba0c2a01ec029007a06dc105816d02ce18040544043835e02cc03f82db033500f60b38037008a010c01e4045836e174a021c19501d900f601b8915088100d64cc80cb13d500c618380a08037006c5de4007884a001a017c26705c900ae2ab841d001100a6002802380460de400880290a962d5a011c00b004600e40c440238046273c2108b3900522d5c55a854b164a04d415b4029804629940ed8ab5053612cc0148b39005600bc00589cf014604ac0c0895d163210d45a8402f80522ce40118a6503b6108c55a402b8046299459281db156a107c0148b3905360adc021402986f2076c55a802314ca0a6c4e7812b0052013c3b540298046076c4e7851b03fe008c532812b03b62ad4259829b0052107c0818b51086a2c6406f81011271008e0ee802f16a2008c2028b5280472d4c55a802b1672002c0f3803d00622ad40158b39096a273c03a86490c0e00d4597827d163212740114035806a137c02340358b0e011a018cab50056)))) (q (q (ReplayFast.packedGroup 4 0x46400c8005086e00f4010c0c100bd006602b8018803f0eb44f640078182005a000c0011682076c07181fd0212005c1d6800d1421000602080e303fa2aec084800706ee008c1d380011421004e0e8801b06b209f40094017802e002c4e94017802e0ddc0118b5d074a007c02c8a0e800f29a4003854b16c20a6c1bb802315fe0132003c00b13a6005c003836f1689001e534800b13a62ca409480210092009455c828f112e081c0e08499092a15d42618b3f01c217545ac85cd126e10e400340258016274c0208017967e076c55c84b5002e29a43cc86490c0e2ae425a802503aa11141038b610a962ca200bc05f002e00dc02a402982ae00a2004c29b001100a606085bf00a6162200cc3770051003600280010212005c023807f119a15142a681b50066035c2b0802e8003013c0b2800d02d600ec01c854b152e0ddc1b78431036e008c00c822d01ea00045f2404386ee008c1d1824e802b00540a04027802a009a000c0010085016600a80e680af0054105404d802a013202ac01513f1014e0008406809f005404d4045802a1d5a017c0010549006600a81f9004500060008015944600540d9804e802b00bc00c800b0aaa046402b82d704ae001402281090bc60154029817b0029014e08c8109003216fc029808b0266157410d405388aa) (ReplayFast.packedGroup 3 0x14348400f805e0304007804a805f0024011400f8016003c10380348013074403680090a1d00b60608005005200b2001c00305aa0462003c005000d00b605f8016804b00a426f80051206005a011c0c10052001410180168043017c003c00706ee010c01183a700b20e8c50640018536000200dc0190219004e002801701c6006400d8abb0042004a00dc297003627c4645803f075a2aca010c0e91422005c087803f04d1006600280250052030400b80211206006465d8cb70a7600b45d580aa804b00a40108019057e030400b89030022134c02283d9063e008c1ee88588043006460a834b001a00841bb84928033)) (q (ReplayFast.packedGroup 2 0x2aec000c0070232152c08c8109004600040e8802d0016001401e80088017002c0e8801d01c608140284009802e004c0a9400180020304002800902da0082004c1190002152c00d80228003055c000800d00160744011809d00da00240fe820500550006007802f000a008c08480170002007a017c02303a2) (q (ReplayFast.packedGroup 1 0x1401180630016152c0048007001e00440128015118618dc307802d0002106c00c802680030004106400f80022aca006c0011561002e0008aae8013) (ReplayFast.packedGroup 0 0x8003005900060ed8001196e00a40118025000a00c4191800c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16970 : (runProg 6 (evenMask 217) (s16970,get4 s16970 0) p16970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h86 h88 h90 h100 h102 h108 h110 h116 h120 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16970 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5265 u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,(R Z6946 u88 88),Z978,Z978⟩,Z2135,Z3491⟩,⟨⟨(R u65 Z232 65),Z5456,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,Z7121,Z1295,Z1295⟩,(R u127 (R u79 Z2443 79) 127),Z3829⟩,⟨⟨Z483,Z6126,Z483,Z483⟩,⟨Z1506,Z7370,Z1506,Z1506⟩,(R u49 Z2920 49),(R (R (R Z4302 u22 22) u86 86) u120 120)⟩,⟨⟨(R u15 Z741 15),Z6604,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),Z7650,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3214,(R (R (R Z4940 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5323 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),Z6982,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2154,Z3566⟩,⟨⟨Z300,(R (R Z5569 u90 90) u120 120),Z300,Z300⟩,⟨Z1343,Z7177,Z1343,Z1343⟩,(R u113 Z2534 113),Z3886⟩,⟨⟨(R u79 Z555 79),Z6194,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7502 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R Z2986 u60 60),Z4624⟩,⟨⟨(R u15 Z760 15),Z6735,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1937 38),(R Z7744 u110 110),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3253 127),(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1180 u88 88),Z7037,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2238 u108 108),Z3632⟩,⟨⟨Z372,(R Z5832 u120 120),Z372,Z372⟩,⟨Z1395,Z7226,Z1395,Z1395⟩,(R u113 Z2732 113),(R Z4078 u76 76)⟩,⟨⟨(R u79 Z648 79),Z6310,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1644,(R Z7530 u88 88),Z1644,Z1644⟩,(R u124 (R u116 Z3099 116) 124),Z4761⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6772,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2027,(R u127 Z3293 127),(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5400 u22 22) u86 86) u120 120),Z158,Z158⟩,⟨Z1256,(R Z7084 u88 88),Z1256,Z1256⟩,Z2352,Z3706⟩,⟨⟨(R u1 Z415 1),(R Z6046 u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,Z7277,Z1478,Z1478⟩,Z2806,(R Z4206 u84 84)⟩,⟨⟨Z702,Z6494,Z702,Z702⟩,⟨Z1765,(R Z7566 u88 88),Z1765,Z1765⟩,(R u127 Z3162 127),(R Z4880 u120 120)⟩,⟨⟨Z917,Z6828,Z917,Z917⟩,Z2065,Z3399,(R (R (R Z5201 u22 22) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5295 u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z987,(R Z6951 u88 88),Z987,Z987⟩,(R u44 Z2139 44),Z3498⟩,⟨⟨(R u65 Z239 65),(R Z5491 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,Z7131,Z1299,Z1299⟩,(R u44 Z2465 44),Z3847⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6140,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1513,(R Z7410 u88 88),Z1513,Z1513⟩,(R u49 Z2932 49),(R Z4370 u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z6640 u110 110),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1925 38),(R Z7669 u110 110),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R Z3224 u110 110),(R (R (R Z4946 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z6994,Z1129,Z1129⟩,Z2172,Z3578⟩,⟨⟨(R u79 Z328 79),(R (R Z5581 u90 90) u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,Z7186,Z1366,Z1366⟩,(R u113 Z2538 113),Z3998⟩,⟨⟨Z579,Z6206,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7510 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2991 u60 60),Z4656⟩,⟨⟨(R u15 Z764 15),(R Z6750 u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1941 38),Z7752,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3259 127),(R (R Z5051 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5367 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1189,Z7042,Z1189,Z1189⟩,(R u44 Z2249 44),Z3641⟩,⟨⟨Z383,(R Z5857 u120 120),Z383,Z383⟩,⟨Z1400,Z7231,Z1400,Z1400⟩,(R u113 Z2743 113),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z6358 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),(R Z7539 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u124 Z3110 124),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6794 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u38 Z2032 38),(R u127 Z3300 127),(R Z5114 u90 90)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1277,(R Z7093 u88 88),Z1277,Z1277⟩,(R u38 Z2359 38),Z3759⟩,⟨⟨(R u65 Z440 65),Z6064,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R Z7309 u88 88),Z1490,Z1490⟩,(R u127 Z2846 127),(R (R (R Z4258 u22 22) u86 86) u90 90)⟩,⟨⟨Z709,Z6540,Z709,Z709⟩,⟨(R u100 Z1796 100),Z7596,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3166 127),(R (R Z4922 u76 76) u84 84)⟩,⟨⟨Z939,Z6861,Z939,Z939⟩,Z2084,Z3420,(R (R (R (R Z5205 u22 22) u84 84) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5309 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z6958 u88 88),Z1038,Z1038⟩,Z2145,Z3512⟩,⟨⟨Z275,(R Z5514 u90 90),Z275,Z275⟩,⟨Z1303,Z7146,Z1303,Z1303⟩,(R (R Z2503 u108 108) u110 110),Z3866⟩,⟨⟨(R Z510 u90 90),Z6162,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1525 u22 22),(R Z7489 u88 88),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u113 Z2953 113),Z4442⟩,⟨⟨(R u79 Z749 79),(R Z6696 u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1929 38),Z7687,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R Z3229 u110 110),(R (R (R Z4951 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z7009,Z1154,Z1154⟩,(R (R Z2185 u108 108) u110 110),Z3613⟩,⟨⟨(R u79 Z340 79),(R Z5729 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R Z7204 u88 88),Z1375,Z1375⟩,(R u49 Z2549 49),Z4024⟩,⟨⟨Z586,Z6226,Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7518 u88 88) u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z3016 u90 90) u114 114),Z4680⟩,⟨⟨(R u15 Z768 15),Z6757,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z7799 u110 110),Z1977,Z1977⟩,(R u127 Z3263 127),(R (R Z5075 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5390 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z7051,Z1199,Z1199⟩,Z2318,Z3680⟩,⟨⟨(R Z400 u88 88),Z5982,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1408,Z7249,Z1408,Z1408⟩,Z2753,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z689,(R (R Z6388 u88 88) u110 110),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7546 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3124,(R (R Z4793 u22 22) u86 86)⟩,⟨⟨Z864,(R (R Z6802 u88 88) u110 110),Z864,Z864⟩,Z2039,Z3324,Z5174⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5411 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),Z7106,(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2364,Z3763⟩,⟨⟨(R u65 Z449 65),(R Z6088 u110 110),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,(R Z7318 u88 88),Z1495,Z1495⟩,Z2875,(R (R Z4272 u22 22) u86 86)⟩,⟨⟨(R Z719 u110 110),Z6548,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7622,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z3195,(R (R Z4930 u76 76) u84 84)⟩,⟨⟨(R (R Z965 u84 84) u115 115),(R Z6903 u88 88),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,Z2110,Z3452,(R Z5218 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5316 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z6974,Z1063,Z1063⟩,(R u44 Z2149 44),Z3542⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5541 u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1307,(R Z7169 u110 110),Z1307,Z1307⟩,(R u49 Z2511 49),Z3879⟩,⟨⟨(R u15 Z519 15),(R Z6178 u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1542,(R Z7494 u88 88),Z1542,Z1542⟩,Z2961,Z4470⟩,⟨⟨(R u79 Z754 79),(R Z6727 u110 110),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1933 38),Z7710,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3248 127),(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5341 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1174,(R Z7018 u110 110),Z1174,Z1174⟩,Z2189,Z3617⟩,⟨⟨(R u79 Z346 79),Z5739,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R Z7213 u88 88),Z1390,Z1390⟩,Z2700,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z634 15),Z6246,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1627,(R Z7524 u88 88),Z1627,Z1627⟩,(R u127 (R u124 Z3050 124) 127),(R Z4738 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z6765 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2004,(R Z7828 u110 110),Z2004,Z2004⟩,(R u63 Z3272 63),(R (R Z5082 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5396 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,Z7057,Z1235,Z1235⟩,(R Z2345 u110 110),Z3688⟩,⟨⟨(R Z404 u88 88),Z6026,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1452,Z7256,Z1452,Z1452⟩,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z4190 u22 22) u84 84) u86 86)⟩,⟨⟨Z694,(R Z6434 u110 110),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7555 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3151 127),(R Z4819 u90 90)⟩,⟨⟨(R Z889 u22 22),Z6811,(R Z889 u22 22),(R Z889 u22 22)⟩,(R u38 Z2046 38),Z3357,(R (R (R Z5195 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5418 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,Z7117,Z1290,Z1290⟩,(R u63 (R u15 Z2417 15) 63),Z3774⟩,⟨⟨Z459,Z6106,Z459,Z459⟩,⟨Z1500,Z7336,Z1500,Z1500⟩,Z2883,(R (R Z4292 u22 22) u86 86)⟩,⟨⟨(R Z723 u110 110),Z6564,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7642,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z3200,(R (R Z4936 u76 76) u84 84)⟩,⟨⟨Z972,Z6915,Z972,Z972⟩,Z2119,Z3465,(R (R Z5244 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5289 u84 84) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,(R Z6947 u88 88),Z981,Z981⟩,Z2136,Z3493⟩,⟨⟨(R u65 Z233 65),Z5457,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,(R Z7124 u110 110),Z1296,Z1296⟩,(R u127 (R u79 Z2446 79) 127),Z3830⟩,⟨⟨Z484,Z6130,Z484,Z484⟩,⟨Z1507,Z7381,Z1507,Z1507⟩,(R u49 Z2921 49),(R (R (R Z4304 u22 22) u86 86) u120 120)⟩,⟨⟨(R u79 Z742 79),Z6608,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),Z7651,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3216,(R (R (R Z4941 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u86 86),Z6984,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2156,Z3572⟩,⟨⟨(R u15 Z308 15),(R Z5571 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,Z7178,Z1355,Z1355⟩,(R u113 Z2535 113),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u79 Z556 79),Z6198,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7504 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R Z2988 u60 60),Z4634⟩,⟨⟨(R u15 Z761 15),Z6736,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1938 38),Z7746,(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z3254 127),(R (R Z5033 u76 76) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z5356 u22 22) u86 86),Z87,Z87⟩,⟨Z1181,(R Z7039 u88 88),Z1181,Z1181⟩,(R Z2240 u108 108),Z3633⟩,⟨⟨Z377,Z5838,Z377,Z377⟩,⟨Z1396,Z7227,Z1396,Z1396⟩,(R u113 Z2733 113),(R Z4092 u76 76)⟩,⟨⟨(R u79 Z657 79),(R Z6350 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1645,(R Z7532 u88 88),Z1645,Z1645⟩,(R u124 Z3101 124),(R (R (R Z4768 u22 22) u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6775 u110 110),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2028,(R u127 Z3294 127),(R Z5103 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5402 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1259,(R Z7085 u88 88),Z1259,Z1259⟩,Z2354,Z3735⟩,⟨⟨(R u1 Z426 1),Z6050,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,(R Z7288 u110 110),Z1479,Z1479⟩,(R u63 Z2814 63),(R Z4226 u84 84)⟩,⟨⟨Z703,Z6534,Z703,Z703⟩,⟨(R Z1787 u36 36),Z7576,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z3163 127),(R Z4898 u120 120)⟩,⟨⟨Z922,Z6840,Z922,Z922⟩,(R u100 Z2074 100),Z3412,(R (R (R Z5202 u22 22) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5299 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z995 u52 52),(R Z6952 u88 88),(R Z995 u52 52),(R Z995 u52 52)⟩,(R u44 Z2140 44),Z3500⟩,⟨⟨Z244,(R Z5503 u120 120),Z244,Z244⟩,⟨Z1300,(R Z7133 u110 110),Z1300,Z1300⟩,Z2478,Z3848⟩,⟨⟨(R Z507 u76 76),Z6146,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1516,Z7412,Z1516,Z1516⟩,(R u113 Z2946 113),(R Z4394 u90 90)⟩,⟨⟨(R u79 Z746 79),Z6648,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1926 38),Z7671,(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z3225,(R (R (R Z4947 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1130,(R Z6997 u110 110),Z1130,Z1130⟩,Z2182,Z3579⟩,⟨⟨(R u79 Z331 79),(R Z5583 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,Z7191,Z1369,Z1369⟩,(R (R (R u113 Z2540 113) u114 114) u115 115),Z4002⟩,⟨⟨(R u44 Z580 44),Z6210,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7511 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u124 Z2992 124),Z4658⟩,⟨⟨(R u15 Z765 15),Z6751,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1942 38),(R Z7764 u110 110),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3260 127),(R (R (R Z5057 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5369 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z7043,Z1190,Z1190⟩,(R u44 Z2255 44),Z3642⟩,⟨⟨Z390,Z5915,Z390,Z390⟩,⟨Z1402,Z7236,Z1402,Z1402⟩,(R u113 Z2744 113),(R Z4104 u76 76)⟩,⟨⟨Z671,(R Z6359 u88 88),Z671,Z671⟩,⟨(R Z1657 u88 88),(R (R Z7542 u88 88) u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u124 (R u116 Z3112 116) 124),(R (R (R Z4785 u22 22) u86 86) u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6795 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u38 Z2033 38),Z3317,Z5127⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5407 u22 22) u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1280,(R Z7094 u88 88),Z1280,Z1280⟩,Z2360,Z3760⟩,⟨⟨(R u65 Z441 65),Z6072,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R Z7310 u88 88),Z1491,Z1491⟩,(R u127 Z2847 127),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨Z711,Z6542,Z711,Z711⟩,⟨(R Z1817 u115 115),Z7604,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3177,(R (R (R Z4923 u76 76) u84 84) u90 90)⟩,⟨⟨Z940,(R Z6879 u110 110),Z940,Z940⟩,Z2104,Z3433,(R (R (R Z5207 u22 22) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1045 u22 22),Z6960,(R Z1045 u22 22),(R Z1045 u22 22)⟩,Z2146,Z3517⟩,⟨⟨Z284,(R Z5521 u90 90),Z284,Z284⟩,⟨Z1304,Z7151,Z1304,Z1304⟩,(R Z2505 u108 108),Z3868⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6166,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1529,(R Z7490 u88 88),Z1529,Z1529⟩,(R u113 Z2955 113),Z4454⟩,⟨⟨(R u79 Z750 79),(R Z6717 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1930 38),Z7689,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3234 63),(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z7012 u110 110),Z1167,Z1167⟩,(R Z2186 u108 108),Z3614⟩,⟨⟨(R u79 Z341 79),Z5732,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R Z7205 u88 88),Z1376,Z1376⟩,(R u49 Z2550 49),Z4034⟩,⟨⟨Z618,Z6230,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7520 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3018,(R Z4710 u120 120)⟩,⟨⟨(R u79 Z786 79),(R Z6760 u110 110),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z7801,Z1978,Z1978⟩,(R u63 Z3266 63),(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5391 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z7052,Z1200,Z1200⟩,Z2319,Z3682⟩,⟨⟨Z401,Z5990,Z401,Z401⟩,⟨Z1411,Z7250,Z1411,Z1411⟩,(R u38 Z2767 38),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨Z690,Z6406,Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7548 u88 88) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3127 63),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R Z885 u22 22),(R Z6804 u88 88),(R Z885 u22 22),(R Z885 u22 22)⟩,Z2040,Z3327,(R Z5175 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),Z7107,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u38 Z2365 38),Z3764⟩,⟨⟨(R u65 Z450 65),Z6096,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,(R Z7319 u88 88),Z1496,Z1496⟩,(R Z2880 u52 52),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R Z720 u110 110),(R Z6554 u110 110),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u100 Z1851 100),(R Z7629 u110 110),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3196,(R (R Z4931 u76 76) u84 84)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6907,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2112,Z3456,(R (R Z5222 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5319 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z6975,Z1064,Z1064⟩,(R u44 Z2150 44),Z3553⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5559 u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1308,Z7172,Z1308,Z1308⟩,(R u49 Z2514 49),Z3880⟩,⟨⟨(R u15 Z531 15),Z6182,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7499 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2965,(R Z4502 u120 120)⟩,⟨⟨(R u79 Z755 79),Z6729,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1934 38),Z7733,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3249 127),(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5345 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),Z7020,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u44 Z2191 44),Z3618⟩,⟨⟨Z353,(R Z5747 u120 120),Z353,Z353⟩,⟨Z1392,(R Z7214 u88 88),Z1392,Z1392⟩,(R u49 Z2707 49),(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z6280 u110 110),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z7525 u88 88),Z1629,Z1629⟩,(R u127 (R u124 Z3051 124) 127),(R Z4747 u76 76)⟩,⟨⟨(R u79 Z793 79),Z6766,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2006,(R u63 Z3273 63),(R (R Z5083 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5397 u22 22) u86 86),Z141,Z141⟩,⟨Z1236,Z7071,Z1236,Z1236⟩,Z2349,Z3697⟩,⟨⟨(R Z405 u88 88),Z6030,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1464,Z7265,Z1464,Z1464⟩,(R (R (R (R Z2802 u86 86) u102 102) u114 114) u120 120),(R (R (R Z4192 u22 22) u84 84) u86 86)⟩,⟨⟨Z695,Z6442,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7556 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3152 127),(R Z4822 u90 90)⟩,⟨⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z6817,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,Z2050,Z3359,(R (R (R Z5196 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5419 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,Z7118,Z1291,Z1291⟩,(R u63 (R u15 Z2420 15) 63),Z3813⟩,⟨⟨Z471,Z6110,Z471,Z471⟩,⟨Z1501,Z7341,Z1501,Z1501⟩,(R Z2884 u52 52),(R (R Z4294 u22 22) u86 86)⟩,⟨⟨(R u15 Z726 15),Z6566,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7644,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z3201,(R (R (R Z4937 u22 22) u76 76) u86 86)⟩,⟨⟨Z973,(R Z6918 u88 88),Z973,Z973⟩,Z2130,Z3467,(R Z5261 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5292 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R Z6948 u88 88),Z982,Z982⟩,(R u44 Z2137 44),Z3495⟩,⟨⟨(R u65 Z237 65),Z5460,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1297,Z7126,Z1297,Z1297⟩,(R u127 (R u79 Z2447 79) 127),Z3831⟩,⟨⟨Z492,Z6134,Z492,Z492⟩,⟨Z1510,(R Z7400 u88 88),Z1510,Z1510⟩,(R u49 Z2927 49),(R (R Z4310 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),(R Z6616 u110 110),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),Z7660,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3218,(R (R (R Z4944 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5326 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),Z6990,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2170,Z3575⟩,⟨⟨(R u15 Z309 15),(R Z5577 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1356,Z7181,Z1356,Z1356⟩,(R u113 Z2536 113),(R (R Z3988 u22 22) u86 86)⟩,⟨⟨(R u79 Z557 79),Z6202,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,(R Z7505 u88 88),Z1553,Z1553⟩,(R Z2989 u60 60),(R Z4638 u120 120)⟩,⟨⟨(R u15 Z762 15),Z6737,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1939 38),Z7747,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3256 127),(R (R Z5039 u76 76) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5359 u22 22) u86 86),Z88,Z88⟩,⟨Z1187,Z7040,Z1187,Z1187⟩,(R u44 Z2243 44),Z3637⟩,⟨⟨Z378,(R Z5840 u120 120),Z378,Z378⟩,⟨Z1397,Z7228,Z1397,Z1397⟩,(R u113 Z2738 113),(R Z4096 u76 76)⟩,⟨⟨(R u79 Z658 79),(R Z6354 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1654 u88 88),(R Z7537 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u124 (R u116 Z3106 116) 124),(R Z4780 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6777,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2029,(R u127 (R u124 Z3296 124) 127),(R Z5104 u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5403 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1260,(R Z7088 u88 88),Z1260,Z1260⟩,(R u38 Z2357 38),Z3739⟩,⟨⟨(R u65 Z434 65),Z6059,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1481,(R Z7307 u88 88),Z1481,Z1481⟩,(R u63 Z2815 63),(R Z4238 u84 84)⟩,⟨⟨Z705,Z6536,Z705,Z705⟩,⟨(R Z1788 u36 36),Z7577,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3164 127),(R (R (R Z4905 u22 22) u76 76) u86 86)⟩,⟨⟨Z934,(R Z6844 u110 110),Z934,Z934⟩,(R (R Z2080 u102 102) u120 120),Z3417,(R (R (R Z5203 u22 22) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5302 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z996 u52 52),(R (R Z6955 u88 88) u110 110),(R Z996 u52 52),(R Z996 u52 52)⟩,Z2142,Z3505⟩,⟨⟨Z247,(R Z5509 u90 90),Z247,Z247⟩,⟨Z1301,Z7136,Z1301,Z1301⟩,(R (R Z2501 u108 108) u110 110),Z3854⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6154 u110 110),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1519,Z7423,Z1519,Z1519⟩,(R u113 Z2947 113),(R (R Z4410 u90 90) u120 120)⟩,⟨⟨(R u79 Z747 79),(R Z6660 u110 110),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1927 38),Z7672,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z3227 u110 110),(R (R (R Z4948 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,Z6999,Z1141,Z1141⟩,(R (R Z2183 u108 108) u110 110),Z3593⟩,⟨⟨(R u79 Z334 79),Z5662,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z7202 u88 88),Z1370,Z1370⟩,(R u49 Z2546 49),Z4006⟩,⟨⟨(R u44 Z581 44),(R Z6218 u110 110),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7512 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u124 Z2994 124),Z4660⟩,⟨⟨(R u15 Z766 15),Z6752,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1943 38),(R Z7765 u110 110),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3261 127),(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,Z7045,Z1191,Z1191⟩,Z2295,Z3649⟩,⟨⟨Z392,Z5958,Z392,Z392⟩,⟨Z1405,Z7237,Z1405,Z1405⟩,(R u113 Z2745 113),(R Z4106 u76 76)⟩,⟨⟨Z683,(R Z6362 u88 88),Z683,Z683⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7544 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R u116 Z3115 116) 124),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6796 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u38 Z2034 38),Z3318,Z5137⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5408 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1282 u90 90),Z7096,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u38 Z2362 38),Z3761⟩,⟨⟨(R u65 Z446 65),Z6076,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R Z7313 u88 88),Z1492,Z1492⟩,(R u127 Z2852 127),(R (R Z4266 u22 22) u86 86)⟩,⟨⟨Z714,Z6544,Z714,Z714⟩,⟨(R u100 Z1845 100),Z7611,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3186,(R (R Z4924 u76 76) u84 84)⟩,⟨⟨Z941,(R Z6887 u88 88),Z941,Z941⟩,Z2107,Z3434,(R Z5209 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5314 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),Z6970,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u44 Z2147 44),Z3519⟩,⟨⟨(R Z294 u86 86),(R Z5525 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1305,Z7157,Z1305,Z1305⟩,(R u49 Z2509 49),Z3874⟩,⟨⟨Z512,Z6170,Z512,Z512⟩,⟨Z1530,(R Z7491 u88 88),Z1530,Z1530⟩,(R u113 Z2956 113),(R Z4458 u120 120)⟩,⟨⟨(R u79 Z751 79),Z6721,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1931 38),Z7695,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3238 63),(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,Z7014,Z1168,Z1168⟩,(R Z2187 u110 110),Z3615⟩,⟨⟨(R u79 Z343 79),Z5734,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R Z7208 u88 88),Z1381,Z1381⟩,(R u49 Z2551 49),(R Z4038 u120 120)⟩,⟨⟨(R u15 Z621 15),(R Z6238 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7521 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3037 63),(R Z4733 u76 76)⟩,⟨⟨(R u79 Z787 79),Z6762,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,(R Z7813 u110 110),Z2001,Z2001⟩,(R u63 Z3267 63),(R (R Z5080 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5393 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R Z7054 u88 88),Z1201,Z1201⟩,(R Z2343 u110 110),Z3684⟩,⟨⟨(R Z402 u88 88),Z6000,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1427 124),(R Z7253 u110 110),(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R Z2775 u22 22),Z4164⟩,⟨⟨Z691,Z6410,Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7550 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3128 63),(R (R (R Z4796 u22 22) u86 86) u120 120)⟩,⟨⟨(R Z887 u22 22),(R Z6805 u88 88),(R Z887 u22 22),(R Z887 u22 22)⟩,(R u38 Z2044 38),Z3351,(R (R (R Z5193 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5414 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1287,Z7111,Z1287,Z1287⟩,Z2367,Z3765⟩,⟨⟨(R u65 Z452 65),Z6098,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,Z7321,Z1497,Z1497⟩,(R Z2881 u52 52),(R (R Z4286 u22 22) u86 86)⟩,⟨⟨(R Z721 u110 110),(R Z6556 u110 110),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7632,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z3197,(R (R Z4933 u76 76) u84 84)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6909,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,Z2113,Z3458,(R (R Z5223 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5320 u22 22) u86 86),Z35,Z35⟩,⟨Z1065,(R Z6978 u110 110),Z1065,Z1065⟩,(R u44 Z2151 44),Z3555⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5567 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1311,(R Z7174 u88 88),Z1311,Z1311⟩,(R u49 Z2515 49),Z3881⟩,⟨⟨(R u79 Z550 79),Z6186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7500 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,Z2972,Z4526⟩,⟨⟨(R u79 Z757 79),Z6731,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1935 38),Z7741,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u127 Z3250 127),(R Z5008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5346 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1177 u88 88),(R Z7032 u110 110),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2236 u108 108),Z3619⟩,⟨⟨Z365,Z5824,Z365,Z365⟩,⟨Z1393,Z7216,Z1393,Z1393⟩,(R u113 Z2727 113),(R (R Z4066 u76 76) u90 90)⟩,⟨⟨(R u79 Z646 79),Z6290,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1630,(R (R Z7527 u88 88) u110 110),Z1630,Z1630⟩,(R u127 Z3056 127),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u79 Z794 79),Z6767,(R u79 Z794 79),(R u79 Z794 79)⟩,Z2013,(R u63 Z3274 63),(R (R Z5084 u22 22) u86 86)⟩⟩,⟨⟨⟨Z146,(R (R Z5398 u22 22) u86 86),Z146,Z146⟩,⟨Z1247,(R Z7082 u88 88),Z1247,Z1247⟩,(R u38 Z2350 38),Z3703⟩,⟨⟨Z406,Z6034,Z406,Z406⟩,⟨Z1465,(R Z7268 u110 110),Z1465,Z1465⟩,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R Z4198 u84 84) u90 90)⟩,⟨⟨Z696,Z6446,Z696,Z696⟩,⟨(R Z1736 u36 36),(R (R Z7562 u88 88) u110 110),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u127 Z3153 127),(R (R Z4823 u90 90) u120 120)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6822,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u100 Z2061 100),Z3392,(R (R (R Z5197 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5424 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,Z7119,Z1293,Z1293⟩,(R u63 (R u15 Z2421 15) 63),Z3823⟩,⟨⟨Z472,Z6118,Z472,Z472⟩,⟨Z1503,Z7352,Z1503,Z1503⟩,(R Z2885 u52 52),(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R u15 Z732 15),Z6572,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),Z7645,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3210,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90)⟩,⟨⟨Z975,Z6921,Z975,Z975⟩,Z2133,Z3488,(R Z5262 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5294 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R Z6949 u88 88),Z984,Z984⟩,(R u44 Z2138 44),Z3496⟩,⟨⟨(R u65 Z238 65),(R Z5485 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,Z7127,Z1298,Z1298⟩,Z2454,Z3832⟩,⟨⟨Z503,Z6138,Z503,Z503⟩,⟨Z1512,(R Z7404 u88 88),Z1512,Z1512⟩,(R u49 Z2930 49),Z4344⟩,⟨⟨(R u79 Z744 79),Z6624,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z7663 u110 110),Z1923,Z1923⟩,Z3221,(R (R (R Z4945 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z6993,Z1075,Z1075⟩,Z2171,Z3577⟩,⟨⟨(R u15 Z320 15),(R Z5580 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z7184 u110 110),Z1364,Z1364⟩,(R u113 Z2537 113),(R Z3994 u90 90)⟩,⟨⟨(R Z562 u76 76),Z6204,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7508 u88 88) u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2990,Z4652⟩,⟨⟨(R u15 Z763 15),Z6747,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1940 38),(R Z7750 u110 110),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3257 127),(R (R Z5044 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5366 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1188,Z7041,Z1188,Z1188⟩,(R u44 Z2246 44),Z3639⟩,⟨⟨Z380,(R Z5847 u120 120),Z380,Z380⟩,⟨Z1399,Z7229,Z1399,Z1399⟩,(R u113 Z2739 113),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z659 79),(R Z6355 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1655,(R Z7538 u88 88),Z1655,Z1655⟩,(R u124 (R u116 Z3108 116) 124),(R (R Z4781 u84 84) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6793 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2030,(R u127 (R u124 Z3297 124) 127),(R (R Z5112 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5404 u22 22) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1274,(R (R Z7091 u88 88) u110 110),Z1274,Z1274⟩,Z2358,Z3756⟩,⟨⟨(R u65 Z437 65),Z6062,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,(R Z7308 u88 88),Z1482,Z1482⟩,(R u63 Z2826 63),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨Z708,Z6538,Z708,Z708⟩,⟨(R Z1789 u36 36),Z7587,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3165 127),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86)⟩,⟨⟨Z935,Z6846,Z935,Z935⟩,Z2083,Z3418,(R (R (R Z5204 u22 22) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5307 u84 84) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,(R Z6957 u88 88),Z1037,Z1037⟩,Z2144,Z3510⟩,⟨⟨(R u38 Z262 38),(R Z5510 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1302,Z7144,Z1302,Z1302⟩,(R (R Z2502 u108 108) u110 110),Z3861⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6156 u110 110),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1522 u22 22),Z7443,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u113 Z2952 113),Z4426⟩,⟨⟨(R u79 Z748 79),Z6670,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1928 38),(R Z7683 u110 110),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3228 u110 110),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,Z7000,Z1142,Z1142⟩,(R (R Z2184 u108 108) u110 110),Z3602⟩,⟨⟨(R u79 Z335 79),Z5728,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R Z7203 u88 88),Z1371,Z1371⟩,(R u49 Z2548 49),Z4018⟩,⟨⟨(R u44 Z585 44),(R Z6220 u110 110),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7515 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u124 Z3003 124),(R Z4664 u120 120)⟩,⟨⟨(R u15 Z767 15),Z6754,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1944 38),Z7768,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z3262 127),(R (R (R Z5074 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5372 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,Z7046,Z1192,Z1192⟩,Z2300,Z3651⟩,⟨⟨Z394,Z5962,Z394,Z394⟩,⟨Z1406,Z7247,Z1406,Z1406⟩,Z2750,(R Z4108 u76 76)⟩,⟨⟨Z688,(R Z6376 u88 88),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7545 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 (R Z3120 u108 108) 124),(R (R Z4792 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6799 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2038,Z3323,Z5147⟩⟩,⟨⟨⟨Z194,(R (R (R Z5409 u22 22) u86 86) u120 120),Z194,Z194⟩,⟨(R Z1283 u90 90),Z7100,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u38 Z2363 38),Z3762⟩,⟨⟨(R u65 Z447 65),Z6078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,(R (R Z7316 u88 88) u110 110),Z1494,Z1494⟩,(R (R Z2855 u115 115) u120 120),(R (R Z4270 u22 22) u86 86)⟩,⟨⟨Z718,Z6546,Z718,Z718⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7617,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z3194,(R (R Z4926 u76 76) u84 84)⟩,⟨⟨(R Z964 u84 84),Z6890,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2108,Z3436,(R Z5215 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5315 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),Z6972,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u44 Z2148 44),Z3536⟩,⟨⟨(R Z295 u102 102),(R Z5531 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1306,(R Z7159 u110 110),Z1306,Z1306⟩,(R u49 Z2510 49),Z3875⟩,⟨⟨(R u15 Z518 15),Z6174,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1536,(R Z7492 u88 88),Z1536,Z1536⟩,(R u113 Z2958 113),Z4466⟩,⟨⟨(R u79 Z752 79),Z6723,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1932 38),Z7696,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u63 Z3247 63),(R (R Z4968 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,Z7015,Z1171,Z1171⟩,(R (R Z2188 u108 108) u110 110),Z3616⟩,⟨⟨(R u79 Z344 79),(R Z5735 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,(R (R Z7211 u88 88) u110 110),Z1389,Z1389⟩,(R u49 Z2610 49),(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R u15 Z622 15),Z6242,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,(R Z7523 u88 88),Z1606,Z1606⟩,(R u127 (R u124 Z3045 124) 127),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z788 79),Z6763,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,Z7817,Z2002,Z2002⟩,(R u63 Z3268 63),(R (R Z5081 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,Z7056,Z1202,Z1202⟩,(R Z2344 u110 110),Z3686⟩,⟨⟨(R Z403 u88 88),(R Z6016 u110 110),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7255,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R (R Z2800 u102 102) u114 114) u120 120),Z4168⟩,⟨⟨Z692,Z6418,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7551 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3140 63),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨Z888,Z6806,Z888,Z888⟩,(R u38 Z2045 38),Z3352,(R (R (R (R Z5194 u22 22) u84 84) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,Z7116,Z1289,Z1289⟩,(R u63 (R u15 Z2411 15) 63),Z3773⟩,⟨⟨Z455,Z6102,Z455,Z455⟩,⟨Z1499,Z7332,Z1499,Z1499⟩,(R Z2882 u52 52),(R (R Z4290 u22 22) u86 86)⟩,⟨⟨(R Z722 u110 110),Z6562,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7641,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z3199,(R (R (R Z4934 u76 76) u84 84) u120 120)⟩,⟨⟨Z971,Z6910,Z971,Z971⟩,Z2115,Z3460,(R (R Z5224 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5321 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u86 86),Z6980,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u44 Z2152 44),Z3560⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5568 u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1341,Z7176,Z1341,Z1341⟩,(R u49 Z2524 49),Z3885⟩,⟨⟨(R u79 Z551 79),Z6190,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1550 u86 86),(R Z7501 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2984,(R Z4542 u120 120)⟩,⟨⟨(R u15 Z759 15),(R Z6734 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1936 38),Z7742,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3252 127),(R (R Z5009 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5348 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),Z7036,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2237 u108 108),Z3620⟩,⟨⟨Z366,(R Z5825 u120 120),Z366,Z366⟩,⟨Z1394,Z7220,Z1394,Z1394⟩,(R u113 Z2731 113),(R Z4070 u76 76)⟩,⟨⟨(R u79 Z647 79),Z6298,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1631,(R Z7529 u88 88),Z1631,Z1631⟩,(R u127 Z3063 127),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨Z811,Z6769,Z811,Z811⟩,Z2025,(R u127 (R u124 Z3291 124) 127),(R (R (R Z5085 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨Z152,(R (R Z5399 u22 22) u86 86),Z152,Z152⟩,⟨Z1248,(R Z7083 u88 88),Z1248,Z1248⟩,Z2351,Z3704⟩,⟨⟨(R u1 Z414 1),Z6042,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,Z7270,Z1470,Z1470⟩,(R (R (R (R Z2805 u86 86) u102 102) u114 114) u120 120),(R Z4202 u84 84)⟩,⟨⟨Z697,Z6454,Z697,Z697⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z7563 u88 88) u110 110),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u127 Z3154 127),Z4879⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z6827,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,(R u100 Z2063 100),Z3397,(R (R (R Z5200 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5430 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1294,Z7120,Z1294,Z1294⟩,(R u127 (R u79 Z2437 79) 127),Z3826⟩,⟨⟨Z475,Z6122,Z475,Z475⟩,⟨Z1504,Z7355,Z1504,Z1504⟩,Z2912,(R (R Z4300 u22 22) u86 86)⟩,⟨⟨(R u15 Z735 15),(R Z6588 u110 110),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1918 u102 102),(R Z7648 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3212,(R (R (R Z4939 u22 22) u76 76) u86 86)⟩,⟨⟨Z976,(R Z6932 u88 88),Z976,Z976⟩,Z2134,Z3489,(R Z5264 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16970 ok16970)
