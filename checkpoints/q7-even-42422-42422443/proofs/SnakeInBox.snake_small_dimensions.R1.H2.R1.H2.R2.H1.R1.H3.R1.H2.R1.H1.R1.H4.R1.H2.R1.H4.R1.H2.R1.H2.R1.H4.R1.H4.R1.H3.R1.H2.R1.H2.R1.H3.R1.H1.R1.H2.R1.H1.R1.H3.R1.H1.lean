import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 8707691958588081111082) (lf 57349)) (node (lf 92370051022980) (lf 100065759117336) (lf 92370051022980) (lf 92370051022980)) (node (lf 12175328519692063694914) (lf 1117005965339295822) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8657969261) (lf 945866978798223434) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 7896134290838605381660) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 129755190755336) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710125199416) (lf 846766893925957640) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86321931657363) (lf 113255335444515) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 16107044908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 1098959680724262932) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 93465468026892) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 113259361976336) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 8855364992568851546158) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 97862910869554) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 9002857866071852417044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3359067) (lf 8707709980683172020280) (lf 1335443)) (node (lf 127005875364007) (lf 9150449835259330035736) (lf 127005875364007) (lf 127005875364007)) (node (lf 15839494346) (lf 1080987063388209236) (lf 15839494346) (lf 15839494346)) (node (lf 7718199347) (lf 14966128720) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 9664225296) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 864783491727196200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650899) (lf 105015708942348) (lf 16577650899) (lf 16577650899)) (node (lf 8255266875) (lf 103361072824328) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429905047) (lf 684626313834856464) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 927847081589604396) (lf 66524279136281) (lf 66524279136281)) (node (lf 12986944728738600452128) (lf 909832139095752740) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067569) (lf 103361072824332) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 8265006115321614434320) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 7449960523) (lf 1004423675531460664) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 1098959680724336660) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 882808888037507132) (lf 13221798021)) (node (lf 2751766537) (lf 8855446045267516456984) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192783) (lf 14965932095) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798484) (lf 1062972122370768988) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10738606222) (lf 360483) (lf 10738606222) (lf 10738606222)) (node (lf 4362461201) (lf 123156577386536) (lf 4362461201) (lf 4362461201)) (node (lf 67626072694811) (lf 122609640030220) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 738671705165299724) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 828750302635278484) (lf 7084306408210998558736) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864792845495894168) (lf 136347495596076) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990885) (lf 1004400584578973734) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 1098993765584617484) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 8265105194513416765456) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 15033172052) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314407980) (lf 122608700489796) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522871) (lf 7231970443788607258660) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 9003002007648207601732) (lf 13745036271621)) (node (lf 32438747504683) (lf 783712102706954268) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 122608700391432) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 5368807432) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161132302352) (lf 9298239969427482083368) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 51133398294557) (lf 882786897200971796) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 891802890870751244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537051025429) (lf 1008885487811002384) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393259) (lf 113261375242286) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 882810541734133802) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 9002776801278559600660) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 756688305919426584) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 7896134310629814681664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960495) (lf 108864469598278) (lf 7449960495) (lf 7449960495)) (node (lf 3342661) (lf 6936741474914936373286) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 846770195413827626) (lf 155655)) (node (lf 125355399856260) (lf 10201235480) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 9150548944137946316878) (lf 14698537163) (lf 14698537163)) (node (lf 111225898279995991999184976) (lf 111057654505546) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652997286160605194) (lf 3359103) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094009381) (lf 981870486714220572) (lf 4094009381) (lf 4094009381)) (node (lf 64327672045589) (lf 134155384815624) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 828753594659684360) (lf 17249018101) (lf 17249018101))) (node (node (lf 83572884127876) (lf 138546787287075) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802102669479) (lf 927841584031383596) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 1004396186398179364) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 846777889042399244) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413228692) (lf 123154966773776) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139101174472861) (lf 9298167915131978907694) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642343) (lf 105015306682418) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 8707745989688981749780) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3539291) (lf 9002893914660080746552) (lf 872488965)) (node (lf 8486322021408760414342) (lf 8855364980474223640600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 9150566962934502342742) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 134148203995216) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 1080943082922860560) (lf 13892968591) (lf 13892968591)) (node (lf 131403384938639) (lf 1116985074618040360) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 107758515421196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 107759119400968) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301653) (lf 702640709660016656) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279021593) (lf 1008911876090232876) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564941984) (lf 90166329475108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 990899676335603724) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 927820693713305616) (lf 1826977) (lf 1826977)) (node (lf 106115557171361) (lf 119859653066816) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 1062972119954849848) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 747687703466000420) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 103361072988220) (lf 1543577607)) (node (lf 57727112224777) (lf 783712100156801052) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513271053890756686) (lf 14965374984) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135043461982863588) (lf 134153237332072) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10738606222) (lf 100066497314860) (lf 10738606222) (lf 10738606222)) (node (lf 3020234769) (lf 8043600163634562908200) (lf 3020234769) (lf 3020234769)) (node (lf 104576584825608357357895706) (lf 6980100108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 882786895388639244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 8855193839290336739344) (lf 3959660571) (lf 3959660571)) (node (lf 9150449853405433495704) (lf 1008926169741606956) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1990887) (lf 1004411579695415334) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1099008059235991564) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 9298140877041540218896) (lf 4362346521) (lf 4362346521)) (node (lf 1459221260487139394) (lf 123159664394326) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175177963) (lf 1004423676336767044) (lf 16175177963) (lf 16175177963)) (node (lf 3522875) (lf 846766896878944292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098481635332) (lf 3277173) (lf 1098993765584617552) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 102265050841116) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 111063492804616) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 134148203315208) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (node (lf 133603213631667) (lf 981880382318559276) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 1004413777510744084) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 90166933094412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 131953073193006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 909832139498405930) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 7453313349478921994260) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 819738698689380376) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 8043744292016778559552) (lf 15503843527) (lf 15503843527)) (node (lf 16175194319) (lf 990900782491205702) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 846767994779959334) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1062942977796210730) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 9150593980134220103758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 1098989367538212938) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 3506559) (lf 3154255887) (lf 3154255887)) (node (lf 7315365933) (lf 8043744272225569259548) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 105014366601228) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 1098969576328445960) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 1135026961187029027) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 1008906378532012076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 846766896274964516) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 990893079265738764) (lf 2023663) (lf 2023663))) (node (node (lf 990895282651873428) (lf 7084369458605781860368) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 138551351550108) (lf 117659958689846) (lf 138551351550108) (lf 138551351550108)) (node (lf 13282160193960349040680) (lf 846777889243758648) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522847) (lf 990873288056635412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1062950674377605176) (lf 1409392645)) (node (lf 31338833174565) (lf 1080947480969510936) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 9150666047623862812768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 115455701016658) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898505) (lf 1080953531236483100) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 783718699776720936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040033) (lf 122608834625548) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 129749620490248) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 702640712344371216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136902151184567) (lf 113255335444524) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 990882084351082532) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 1098987168514752524) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 8855364976076177129488) (lf 1826971) (lf 1826971)) (node (lf 9445602264933595545760) (lf 138551351017536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943787) (lf 122608163815484) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 6936741473815424745508) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 1098981670956892220) (lf 4764917767)) (node (lf 57728185999369) (lf 981870486713892892) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890756624) (lf 122606686879752) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 138555110105316) (lf 1099008066416705644) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3422724115) (lf 117660831105068) (lf 3422724115) (lf 3422724115)) (node (lf 7583670289) (lf 9150449844055423057960) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029675162) (lf 129757338238988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 81370839941132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361547) (lf 9664036880) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 1080987063388209196) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 1004418176765280294) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8707601874500905631764) (lf 3285391) (lf 3285391))) (node (node (lf 10805813401) (lf 9150666003643397701648) (lf 10805813401) (lf 10805813401)) (node (lf 11953940565910645915652) (lf 131956428636256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980517101) (lf 1062957277017636932) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 945846087204864036) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812045835) (lf 3408249) (lf 9003002015344788996178) (lf 1812045835)) (node (lf 1053944578863022218) (lf 119857237147676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 6375997448) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393833) (lf 882786895388639240) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46730922074131) (lf 16107462768) (lf 46730922074131) (lf 46730922074131)) (node (lf 1089971177395601554) (lf 12214255660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839492374438441861148) (lf 990873288258060308) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056891) (lf 846767993437601804) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 783705505637187600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 8264961095818015064110) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369543845) (lf 1004423674591936554) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 8707691946493453205524) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 963853888912719896) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 8855446067257749012544) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 122608834904134) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 9002893904764476096550) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 7231970454783723536440) (lf 1204359)) (node (lf 127005338443943) (lf 9150404799263056248856) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 1008926169741606996) (lf 15906611397) (lf 15906611397)) (node (lf 7852679251) (lf 120952655151184) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 89619861700624) (lf 5301723143) (lf 5301723143)) (node (lf 59926403915789) (lf 9298167905236374257692) (lf 59926403915789) (lf 59926403915789)) (node (lf 12617996332616565440534) (lf 122606686879756) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615707) (lf 101162049536008) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 6420151563962208682000) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 864793387331960876) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 1004410480049553444) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 882808885621522444) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 7600923328666862616592) (lf 221207) (lf 221207)) (node (lf 516143) (lf 136351656640566) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 1004413779926663224) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 8117513229723985657876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1062950674377801784) (lf 4630683653)) (node (lf 7046766631) (lf 8855401009271242670104) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998051014) (lf 122606552866852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867109) (lf 1099000918718709842) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5435957261) (lf 864783498371137576) (lf 5435957261) (lf 5435957261)) (node (lf 7583686701) (lf 105564391079976) (lf 7583686701) (lf 7583686701)) (node (lf 51133398278219) (lf 12818448396) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 1098999263142838280) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12416393367) (lf 9297861653864642740240) (lf 12416393367) (lf 12416393367)) (node (lf 106115288604825) (lf 1117005965339246636) (lf 106115288604825) (lf 106115288604825)) (node (lf 876579) (lf 1062954526426628132) (lf 876579) (lf 876579)) (node (lf 17249050817) (lf 6979977228) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826959) (lf 1008885487811330064) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 123159127523406) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1004411581708681284) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 801730898994544676) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 1062957271447371844) (lf 11208417415)) (node (lf 101166412513444) (lf 1134992876326191132) (lf 101166412513444) (lf 101166412513444)) (node (lf 63228026216531) (lf 122607894986760) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 93461307031560) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 138549404860460) (lf 5570453523) (lf 5570453523)) (node (lf 7583834129) (lf 963862685006069800) (lf 7583834129) (lf 7583834129)) (node (lf 53332555817045) (lf 1004393986301149204) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 765702099425329164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 927820693310373904) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 1135039055815114796) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 1062972118746890278) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 8707610881700160389140) (lf 3178761) (lf 3178761))) (node (node (lf 10805780625) (lf 8855139800492854706200) (lf 10805780625) (lf 10805780625)) (node (lf 56630687948871) (lf 9150449851752004452406) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211051) (lf 1099000917779185732) (lf 7584211051) (lf 7584211051)) (node (lf 3195205) (lf 1098968476817162276) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033385995) (lf 3539321) (lf 5033385995) (lf 5033385995)) (node (lf 3020251149) (lf 864776895999770652) (lf 3020251149) (lf 3020251149)) (node (lf 51132995625029) (lf 122610311200776) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 1062930883167813640) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83418980732527781374738436) (lf 16913031292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 688172) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1062930883168165908) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 828755793682972684) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 9297942718657935556624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 8265006131814288850990) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1099000916034355242) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 846758099175309332) (lf 3375385) (lf 3375385))) (node (node (lf 88255274378863047984037892) (lf 1116976278525018136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 963883575726997582) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 1098969576328986662) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 9002839863767970807850) (lf 90117)) (node (lf 125355601207458) (lf 102264782405656) (lf 125355601207458) (lf 125355601207458)) (node (lf 12175256455500754599946) (lf 8043744299713359953998) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194641) (lf 1004418179181199434) (lf 7584194641) (lf 7584194641))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898317) (lf 8043708243428550230044) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 129749620613128) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 90165322481672) (lf 16712130805) (lf 16712130805))) (node (node (lf 86321931657349) (lf 119852807913507) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 16643981356) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 1099000914557960212) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 1062942977795899404) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 9664364560) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187741) (lf 1080959575597416494) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781959) (lf 122607492530226) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 882786896194338836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3391835) (lf 882806687403638840) (lf 1597587)) (node (lf 6715398561535624495238) (lf 927825091759816728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129757137682628) (lf 1117015860944044116) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577896691) (lf 129755190755408) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 13087408144) (lf 13892706443) (lf 13892706443)) (node (lf 96218744414351) (lf 92364614238248) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 122607894986764) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 1062952873400696840) (lf 8255135803) (lf 8255135803))) (node (node (lf 7896026202252887867526) (lf 8043465042451602014224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 105558753935404) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695200) (lf 909817291058266148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 1062952873400696844) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 8855301925681393827856) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 138550948364346) (lf 1581121) (lf 1581121)) (node (lf 8255266891) (lf 105015709335608) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 9003074038853966594068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 107763146588293) (lf 3195235) (lf 8707746011679214305340) (lf 107763146588293)) (node (lf 7046766629) (lf 9298167903037351002136) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412305) (lf 14966128703) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028083) (lf 1099000919389798492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10738606222) (lf 1335340) (lf 10738606222) (lf 10738606222)) (node (lf 7583834159) (lf 131952670539816) (lf 7583834159) (lf 7583834159)) (node (lf 67626072629275) (lf 120952655151116) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 747678904554258444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 756683907872915472) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780456) (lf 138546787287084) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876163) (lf 1004403883113906214) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 1098999263142838284) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 8855401004873196158992) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 16107044948) (lf 1663171) (lf 1663171)) (node (lf 13429788191944845590572) (lf 945863680263340100) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277113) (lf 7305757420083579682852) (lf 3277113) (lf 3277113)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 1062957271447568452) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 8264925057125391384604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 108864469516296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 120952453169160) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 11677319212) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 1004410478975811604) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 909817289648668684) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237069845) (lf 1080943082922672144) (lf 51129237069845) (lf 51129237069845)) (node (lf 7010609527555859234970) (lf 11677630510) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 1004410480452206634) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 6936804515414115024916) (lf 3326217) (lf 3326217))) (node (node (lf 15101075617) (lf 8855193843688383250456) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 8855365002464456196160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 108858027147334) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 828753597881057318) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3162451) (lf 8707709972986590625834) (lf 155659)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 9298122896727891165262) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541484) (lf 122609103339594) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3020201997) (lf 1008892084881096732) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 105013292728332) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 846767993437601800) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85771907383428) (lf 1008923975214694486) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 100061195714604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 1004400584444756004) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 882806686598234124) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 131951059927056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105565801365660) (lf 102266795671606) (lf 105565801365660) (lf 105565801365660)) (node (lf 66527500754985) (lf 122607492726834) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359007) (lf 9002893894868871446548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 9002902921859335503928) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 9298086838244058185752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 9298140915524447191126) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 134155384815696) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 1134999473395957800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843415) (lf 122608700391436) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 1098986069003108360) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 6420169578360718196752) (lf 18143619751945) (lf 18143619751945)) (node (lf 11511056563710617518104) (lf 1080969471201902636) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 843877) (lf 122606553006116) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 107759119400972) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 7896134284241535614992) (lf 1269911) (lf 1269911)) (node (lf 141300197728441) (lf 123158187999296) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 103360469008444) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 747687705076613156) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 1062952873400860732) (lf 2617319431)) (node (lf 3825541129) (lf 10469343260) (lf 3825541129) (lf 3825541129)) (node (lf 1513262256791076880) (lf 122605478772744) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 138555110105330) (lf 134148204068959) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1310865) (lf 107214597963820) (lf 1310865) (lf 1310865)) (node (lf 7583670313) (lf 8855256902879259574312) (lf 7583670313) (lf 7583670313)) (node (lf 121510733439179) (lf 14966128652) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 81369229328396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 9150341744470226436112) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120665752) (lf 1080983764853276716) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892547) (lf 1004413778718703654) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 6936714443421567451156) (lf 3195139) (lf 3195139))) (node (node (lf 6509830169) (lf 8855446040869469945872) (lf 6509830169) (lf 6509830169)) (node (lf 1459212463387459588) (lf 131955757547606) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16980484331) (lf 107764958167108) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 8707709969688055742500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421958) (lf 3309941) (lf 1098999263142838352) (lf 9740061028098951421958)) (node (lf 837765199679471754) (lf 105563585773596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953375891) (lf 111057050353672) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 738671705165299720) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 688163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 1008901980485435436) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556701) (lf 81370236452884) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 1062939679260966924) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 136351119769646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 105014769614890) (lf 15906676901) (lf 15906676901)) (node (lf 3260685) (lf 828743700665794580) (lf 3260685) (lf 3260685))) (node (node (lf 417827) (lf 864774695634173976) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 8265105220901695832128) (lf 13893165191) (lf 13893165191)) (node (lf 16175194287) (lf 990900776048754758) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 846767996390572070) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 9003074050948594499626) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 136349643374616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 9150666037728258162766) (lf 14832722117) (lf 14832722117)) (node (lf 17181843694) (lf 1099000918181838922) (lf 17181843694) (lf 17181843694))) (node (node (lf 5301739535) (lf 3539327) (lf 5301739535) (lf 5301739535)) (node (lf 7315234829) (lf 8265105201110486532124) (lf 7315234829) (lf 7315234829)) (node (lf 65426781003847) (lf 90166329114636) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 846770192460890120) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 1117015863829921888) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 1080963973643681836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 1004406082002976804) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 101162049536012) (lf 2023647) (lf 2023647))) (node (node (lf 990895282853224596) (lf 819734302656217104) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 532543) (lf 119858981978166) (lf 532543) (lf 532543)) (node (lf 13282196222757368004648) (lf 846777891391242296) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178789) (lf 81370840432660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 1098979471933440056) (lf 2483134469)) (node (lf 22542605918217) (lf 1134990677303263256) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 9298240000213807661152) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 122609640210514) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143082815497) (lf 92369915838504) (lf 18143082815497) (lf 18143082815497)) (node (lf 3154485289) (lf 8855220874082240544808) (lf 3154485289) (lf 3154485289)) (node (lf 1843353) (lf 111063492804620) (lf 1843353) (lf 1843353)) (node (lf 16846119099) (lf 134148203872264) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 8043483056850111528976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107875993) (lf 963883575726948396) (lf 101717107875993) (lf 101717107875993)) (node (lf 843843) (lf 1004423674189283364) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 1098989367538040844) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151776) (lf 13825114190) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 1062972120223285308) (lf 16846250155) (lf 16846250155)) (node (lf 3309873) (lf 765702101975515172) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 9003074060844199149628) (lf 4765048839)) (node (lf 101716168335525) (lf 1008892084880769052) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 105014769303560) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 81365202731016) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 123156241842220) (lf 5570207763) (lf 5570207763)) (node (lf 4362412049) (lf 9298023796645367906344) (lf 4362412049) (lf 4362412049)) (node (lf 9224371956933029609626) (lf 134148203995148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 1062930883167813644) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550643867) (lf 819734300642869264) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949019) (lf 1117015860944044076) (lf 67623924949019) (lf 67623924949019)) (node (lf 7315726437) (lf 1004423674323501094) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9002749779680795328532) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 9298239956233342550032) (lf 10805813393) (lf 10805813393)) (node (lf 1876165) (lf 138553498501216) (lf 1876165) (lf 1876165)) (node (lf 16980484325) (lf 1062957271447494724) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 990882084149657636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 9003074078436385194076) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 123155772080156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 14965932040) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621122665) (lf 945837291111350280) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46731190542357) (lf 16107044931) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089973376418857106) (lf 12482723884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101305051) (lf 1004423673115541524) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 91264834125836) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 8264925050528321617936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 7600923345159537033262) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 105014769811498) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 9002839851673342902292) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 981868287690637336) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 1062958376529264710) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 1062940778772955174) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 846777890384609336) (lf 1597575)) (node (lf 100616656707719) (lf 864774696976515096) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137682628) (lf 1080983764853276756) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679219) (lf 122610311200848) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 107212047745040) (lf 5301985295) (lf 5301985295)) (node (lf 59927477723149) (lf 783718697226567720) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 105014769303564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 1098979471933243400) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 83572547584016) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 102260219002924) (lf 66524816023607) (lf 66524816023607)) (node (lf 70925010313297) (lf 891817740586237988) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445859000902036996286) (lf 891816085010481164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516123) (lf 864770298930003984) (lf 516123) (lf 516123)) (node (lf 1581247) (lf 138550679928886) (lf 1581247) (lf 1581247)) (node (lf 8255283307) (lf 101161445752888) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 9002956945263654748180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1098979471933636664) (lf 4630814725)) (node (lf 31338833174537) (lf 8265123213309972791320) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 122606687084582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 120953259155548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2214731785) (lf 92364614205475) (lf 2214731785) (lf 2214731785)) (node (lf 4362461225) (lf 11274977320) (lf 4362461225) (lf 4362461225)) (node (lf 67626206978131) (lf 6375997452) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926889492573) (lf 129749620686856) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10805780629) (lf 756683905188560912) (lf 10805780629) (lf 10805780629)) (node (lf 136902151184553) (lf 119852807913516) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 1062972118612672548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 129749620490252) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 1080943082922999824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 131955220676686) (lf 614467) (lf 614467)) (node (lf 68726792478765) (lf 909834883244310596) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 828752496758816804) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 1098986069003206724) (lf 13355901063)) (node (lf 12349415590) (lf 95667980976156) (lf 12349415590) (lf 12349415590)) (node (lf 50033618214931) (lf 122608163454984) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 101158827950088) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 138551552344108) (lf 10134659219) (lf 10134659219)) (node (lf 11215908652483279650832) (lf 1080956277062533160) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 68725987057755) (lf 1004396185324437524) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 828752495148040204) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 79170474704912) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 1135043453861691436) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 1099000915765919782) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 9002758786880050085908) (lf 3211529) (lf 3211529))) (node (node (lf 12953329817) (lf 92369177608216) (lf 12953329817) (lf 12953329817)) (node (lf 47834057990151) (lf 927841584434233398) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211047) (lf 909835989198389318) (lf 7584211047) (lf 7584211047)) (node (lf 3227973) (lf 1062939679261524004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 7896071240443822080028) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045651) (lf 12818645000) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 1098959680723648520) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981044251920580612) (lf 864793393975787578) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 14362001452) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853149) (lf 1062930883168428052) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 846770192460890124) (lf 974943) (lf 974943))) (node (node (lf 103914386186389) (lf 100065222246416) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221912093) (lf 8855301942174068244526) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 1004410480989077554) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 8117414150532183326740) (lf 3408153) (lf 3408153))) (node (node (lf 10773348921001831055364) (lf 1134990677302935576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 981897974504915022) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 1099000917913403462) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 6936804527508742930474) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 7231970447087142141994) (lf 286725)) (node (lf 1026913085091496068) (lf 105563317338136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12175328513094792527882) (lf 8265105228598277226574) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969257) (lf 1004423676739420234) (lf 8657969257) (lf 8657969257))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59927477723179) (lf 8265069172313467502620) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045637) (lf 129757338238984) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 90166933094408) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 702645114753925252) (lf 123156241842260) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957911) (lf 16912449580) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 1004393987374891044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 1098971775351734284) (lf 2105567) (lf 2105567))) (node (node (lf 121508719763613) (lf 117657408552976) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472891) (lf 8855401021365870575662) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781927) (lf 1004418177570586674) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 7748515297854340235284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7748515317645549535288) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 7896134288639582126104) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15839494340) (lf 1135030259721961556) (lf 15839494340) (lf 15839494340)) (node (lf 16846332147) (lf 129749620613200) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 1008898681950535720) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 122608163454988) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 107757508788232) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253401) (lf 8855121781696298680336) (lf 1253401) (lf 1253401)) (node (lf 66524816023593) (lf 963875879145439276) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095471648) (lf 1004413778584485924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 1098981670956531724) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 9150449830861283524624) (lf 1319055) (lf 1319055)) (node (lf 4362575929) (lf 12885590080) (lf 4362575929) (lf 4362575929)) (node (lf 7181262891) (lf 122607895380024) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 6789149506826970382372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3228003) (lf 9002893916859104002108) (lf 1105927)) (node (lf 31338833158153) (lf 756690502258327580) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 12817891336) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028069) (lf 129755190755432) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187982) (lf 548908) (lf 1187982) (lf 1187982)) (node (lf 7583686673) (lf 7084369471799921393704) (lf 7583686673) (lf 7583686673)) (node (lf 104576584825608357357961290) (lf 122610311200780) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 828743699054886924) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378259) (lf 7895963147455695224848) (lf 1946378259) (lf 1946378259)) (node (lf 1116998273120780440) (lf 1008923970718318636) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876131) (lf 846767993639108646) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 129749620686860) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830173) (lf 8265123208911926280208) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 16912449620) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314358828) (lf 1004418178778546244) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359035) (lf 7453331372673524531236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9003074065242245660740) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 9297942725255005323292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 108858027065352) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 6979420168) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (node (lf 11289920813158002606098) (lf 864786790262095916) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057749) (lf 1004411578487455764) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 90165322481676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237069837) (lf 1116971880478507024) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 119858445107246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 891817740988891178) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 7231952420594004721684) (lf 3178765) (lf 3178765))) (node (node (lf 303139) (lf 9150341748868272947224) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 1080969471202066496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 122608834707526) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 8707691956389057855526) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 9002857878166480322602) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 119856968712216) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 8265123242996786741326) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541484) (lf 1062960569982378058) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652997286160605188) (lf 3408255) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7315234853) (lf 1080949679992766492) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879316) (lf 81370235961356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114361) (lf 91266444738568) (lf 16712114361) (lf 16712114361))) (node (node (lf 85772108734596) (lf 1008923977362178134) (lf 85772108734596) (lf 85772108734596)) (node (lf 9076653869361651925158) (lf 963870381587218476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1004403882979688484) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 101160438923276) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939732) (lf 136349106503696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551351550138) (lf 105565330604086) (lf 138551351550138) (lf 138551351550138)) (node (lf 66528037642281) (lf 1062972119552196658) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 9002902902068126203924) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3244381) (lf 990893079265935416) (lf 2483101701)) (node (lf 1384489) (lf 981868287690965016) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 8855446079352376918102) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 990907373118521426) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 95668786282536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2040023) (lf 108864469516300) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 120952453726216) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 85771570872336) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 1116998268757737516) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 945846088077295652) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 1062957271447273484) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 8043708236831480463376) (lf 1269903) (lf 1269903)) (node (lf 869299194305118368) (lf 131954281152576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726059) (lf 122608163618876) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 8707610890496253411364) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 9002956967253887303740) (lf 4764803079)) (node (lf 7046897705) (lf 819740897712635932) (lf 7046897705) (lf 7046897705)) (node (lf 1513271052884099088) (lf 105014366601224) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136355885498596) (lf 134155384815720) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1204243) (lf 105564055535660) (lf 1204243) (lf 1204243)) (node (lf 4362444817) (lf 9150404808059149271080) (lf 4362444817) (lf 4362444817)) (node (lf 9224371956933029675210) (lf 129755190755340) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 945837291111350284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 9297915697060171284496) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 1117012562409111596) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 105014501179430) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 738671708118220820) (lf 3219847) (lf 3219847))) (node (node (lf 6509830161) (lf 9150593946049359642640) (lf 6509830161) (lf 6509830161)) (node (lf 1459221259480481796) (lf 123159932829786) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091621) (lf 107759119622212) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 882795692287361060) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098951421956) (lf 3252619) (lf 134148204068944) (lf 9740061028098951421956)) (node (lf 1053944579064422562) (lf 10469670940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 122609103093768) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 828743699054886920) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 688195) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 1080959575597105196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492374438441861204) (lf 122605479264276) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 1098968476816801804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569877) (lf 7084333429808762830864) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 93464864358442) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 7748461254658811691028) (lf 3293453) (lf 3293453))) (node (node (lf 1351843) (lf 927825091356885016) (lf 1351843) (lf 1351843)) (node (lf 15503909063) (lf 8855401031261475225664) (lf 15503909063) (lf 15503909063)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 8707709970787567370278) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 828760193340211250) (lf 1335429)) (node (lf 100617059377319) (lf 7084369463003828371480) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463941) (lf 981902372551442516) (lf 15906463941) (lf 15906463941)) (node (lf 17181843692) (lf 115455096930384) (lf 17181843692) (lf 17181843692))) (node (node (lf 3154239499) (lf 734172510832263184) (lf 3154239499) (lf 3154239499)) (node (lf 33538124849165) (lf 8265123215508996046876) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834326425623) (lf 122606552645644) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 846777889042399240) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 1135030262339436640) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 1116992771199516716) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 882810541331480612) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 1062950674377408524) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 8855256889685120040976) (lf 270363) (lf 270363)) (node (lf 516155) (lf 123157516910646) (lf 516155) (lf 516155)) (node (lf 13282196226605860044840) (lf 1004410481391730744) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195173) (lf 1062930883168305172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 9002956965054864048184) (lf 4630618117)) (node (lf 57727112241189) (lf 8043744270026546003992) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 14965792776) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 1062964968028889170) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957193) (lf 107213658357800) (lf 1140957193) (lf 1140957193)) (node (lf 4362461229) (lf 9297942731852075089960) (lf 4362461229) (lf 4362461229)) (node (lf 2039961) (lf 111057050353676) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 990907372917112840) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 8264843985735028801552) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614297257) (lf 1008919572671741996) (lf 136901614297257) (lf 136901614297257)) (node (lf 843811) (lf 105014367158308) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 115454224498700) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 963849490866536464) (lf 1826967) (lf 1826967)) (node (lf 1153027620231119008) (lf 117661569302606) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 891820491177246788) (lf 15772246187) (lf 15772246187)) (node (lf 3326257) (lf 8707628904894762926116) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 990899676335702084) (lf 11208351879)) (node (lf 101166412513444) (lf 1080949679992438812) (lf 101166412513444) (lf 101166412513444)) (node (lf 50033618231379) (lf 122606955347976) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 90162369495048) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422773267) (lf 123158389325868) (lf 3422773267) (lf 3422773267)) (node (lf 7583834153) (lf 927833887852838952) (lf 7583834153) (lf 7583834153)) (node (lf 9224371956382669815962) (lf 134155384815628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 1098959680723648524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 837748699420786704) (lf 14698127515) (lf 14698127515)) (node (lf 94902964506261946789871642) (lf 1135030259721961516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 105014501376038) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 702645107706527768) (lf 12953329821) (lf 12953329821)) (node (lf 1613957) (lf 136355548954736) (lf 1613957) (lf 1613957)) (node (lf 1135039063399416036) (lf 1062972120760156228) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 90166933454884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 1099008059235991656) (lf 5033271307)) (node (lf 3020251173) (lf 131951865233436) (lf 3020251173) (lf 3020251173)) (node (lf 1089990970752647314) (lf 122609640030216) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077753) (lf 990873288056143880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46730922074117) (lf 16107724912) (lf 46730922074117) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 12885426220) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 81370840555540) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 91266444738572) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 8855220860888101011472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 864786791604420654) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449944167) (lf 122606955855914) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 7231970434992514236436) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 1008889885857513496) (lf 1351717) (lf 1351717)) (node (lf 1630405) (lf 9150666030031676768320) (lf 1630405) (lf 1630405)) (node (lf 16040714415) (lf 1062958370959122502) (lf 16040714415) (lf 16040714415)) (node (lf 3293515) (lf 1098969576328790054) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 8117414170323392626744) (lf 1204363)) (node (lf 127005875314855) (lf 8265006119719660945432) (lf 127005875314855) (lf 127005875314855)) (node (lf 14765605060) (lf 1117012562409111636) (lf 14765605060) (lf 14765605060)) (node (lf 8255332435) (lf 12818645072) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 9663963152) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 11274649640) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 122606955347980) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 882808885621522440) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 7084234350616960499728) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 1008908577555300396) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555735073) (lf 891802892548751396) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105473) (lf 103359462211596) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 7896071233846752313360) (lf 778263) (lf 778263)) (node (lf 1564859) (lf 105565599039546) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 122607895183416) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 9003001981259928535060) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 9003074058645175894072) (lf 11074183301)) (node (lf 57728185999399) (lf 8855419023669752184856) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 122608834625599) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389332) (lf 122610311299164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44532435656713) (lf 95668450738220) (lf 44532435656713) (lf 44532435656713)) (node (lf 3154452497) (lf 117659019165736) (lf 3154452497) (lf 3154452497)) (node (lf 51133398278171) (lf 14965932044) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 134148204068872) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416393365) (lf 6420223621556246741008) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184537) (lf 123151745450028) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 1099000915631702052) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 134148203872268) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 1116971880478834704) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 14362001492) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 1004413780731969604) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 828752498369429540) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 8117513256112264724548) (lf 13356032135)) (node (lf 12349415588) (lf 6715398554930970476572) (lf 12349415588) (lf 12349415588)) (node (lf 63228026183699) (lf 107764957872136) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 103358119641096) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161132335144) (lf 8265105207707556298792) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 53332555816989) (lf 1004400583371014164) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 846766893925957644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 963849490866208784) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 100067235512366) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 1004403883382341674) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 6789167512429386874900) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 6715371531134182948888) (lf 15100813465) (lf 15100813465)) (node (lf 56630687883271) (lf 8265105215404137693238) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584211023) (lf 909835982755938374) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 1098968476817358884) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 8043645193033766928412) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995624981) (lf 6980100104) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543863466164280) (lf 747687700647411720) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981046450943836164) (lf 1080969474624847936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 14630469676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980386013) (lf 1062972117538930708) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 882798990016725004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230805) (lf 102264245534736) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311917) (lf 9150449847353957941294) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 846758100785922068) (lf 3424537) (lf 3424537))) (node (node (lf 10773348923200854310916) (lf 95667712540696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033081278475) (lf 1008919572671791182) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695761) (lf 111057050402890) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490127) (lf 7231952432688632627242) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3293521) (lf 846770193803214890) (lf 90119)) (node (lf 1026913085091496068) (lf 113259898847256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12175328519691862294538) (lf 8855401038958056620110) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584161873) (lf 111063493050442) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 963856087936303132) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 134148203995144) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 1062939679260966920) (lf 16712130745) (lf 16712130745))) (node (node (lf 85772108734610) (lf 123158389325908) (lf 85772108734610) (lf 85772108734610)) (node (lf 101717107859607) (lf 864791188308672556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 860280998322323492) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 1098976173398310924) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 119856431841296) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 8855419035764380090414) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 1004423675128807474) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 8117450179329202356244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3490139) (lf 8117450199120411656248) (lf 1089541)) (node (lf 8486285992611741450374) (lf 8043708241229526974488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 129757338239056) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 1080943082922598416) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971407) (lf 1080956277062205480) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430036119) (lf 107764957872140) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 945863679390810120) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 9297843639466133225488) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023577) (lf 981890277923356716) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450596896) (lf 105014366961700) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034801) (lf 107757508788236) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 9298023783451228373008) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 117660629778496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 1062954527768805432) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 6936723459416915230756) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 990895278289190972) (lf 1006706695)) (node (lf 57728185999397) (lf 92369446043676) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192721) (lf 6375440392) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135043461982863588) (lf 129757338239080) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10738606222) (lf 1597484) (lf 10738606222) (lf 10738606222)) (node (lf 4362444841) (lf 7896026211044618059816) (lf 4362444841) (lf 4362444841)) (node (lf 104576584825608357357961242) (lf 12818645004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 846758097832804364) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946378251) (lf 8043537100045640073232) (lf 1946378251) (lf 1946378251)) (node (lf 1116994424628641944) (lf 1117010363385823276) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925351) (lf 1004410480183771174) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 134148204068876) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 8855419019271705673744) (lf 2214797329) (lf 2214797329)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 990899676537126980) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 846766895268331556) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 990907372917112912) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 100066027552796) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 122608834625544) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 129749619933192) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 13825761358) (lf 14161240211) (lf 14161240211)) (node (lf 11289920815357025861650) (lf 95663149137964) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555767837) (lf 909808494965243924) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 945846087204503564) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51129505521677) (lf 1134986279256424464) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 123156980039726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 1004411579963850794) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 7305739396888977145876) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 10200907800) (lf 319523) (lf 319523)) (node (lf 14430101703) (lf 1135012667535818816) (lf 14430101703) (lf 14430101703)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 7231970444888118886438) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 9002920928561263624234) (lf 1106053)) (node (lf 56628540203047) (lf 123155503644696) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 8855419053356566134862) (lf 14698504331) (lf 14698504331)) (node (lf 16175186156) (lf 1062972121162809418) (lf 16175186156) (lf 16175186156))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 4094009357) (lf 1134992876326518812) (lf 4094009357) (lf 4094009357)) (node (lf 12544308438262509764628) (lf 122605478772748) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018041) (lf 1062940778772611080) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691192343) (lf 1135024762163740707) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 981884780365135916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 846766894127480868) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 945857082320945164) (lf 2056383) (lf 2056383))) (node (node (lf 990895282853224602) (lf 138548129792016) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138551150198940) (lf 12214501430) (lf 138551150198940) (lf 138551150198940)) (node (lf 108807751488355205487820840) (lf 1099000916571226162) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490079) (lf 945837291111841812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 101162049732664) (lf 4630585349)) (node (lf 2751782949) (lf 1008889885857841176) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 9298167939321234718810) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 1004423677276291154) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973577) (lf 1008895937198424092) (lf 1140973577) (lf 1140973577)) (node (lf 1071961176664260750) (lf 7084333443002902364200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761433) (lf 108858027065356) (lf 1761433) (lf 1761433)) (node (lf 16846315707) (lf 6979977224) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 7084252365015470014480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115288719513) (lf 1135012667535654956) (lf 106115288719513) (lf 106115288719513)) (node (lf 876647) (lf 1004418176631062564) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 1098986069003108364) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 8265069165716397735952) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151800) (lf 136352327729216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 105015977771068) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 6789167521225479897124) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 1062952873401057340) (lf 2617368583)) (node (lf 7046766601) (lf 85767544471580) (lf 7046766601) (lf 7046766601)) (node (lf 12396716473473078771728) (lf 122606552645640) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138554908754148) (lf 1099008059235991647) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1812111379) (lf 107215269134380) (lf 1812111379) (lf 1812111379)) (node (lf 7583834157) (lf 8855301938875533361192) (lf 7583834157) (lf 7583834157)) (node (lf 8191345281055680184474) (lf 129749620613132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 990873288056143884) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 783705503087034384) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 1135026961187029036) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 122606687223846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 738671709728833556) (lf 3227907) (lf 3227907))) (node (node (lf 6510092321) (lf 9298167898639304491024) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 138553095848026) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177957) (lf 122608700686404) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 8707745998485074772004) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3375481) (lf 1099008059235991632) (lf 1138699)) (node (lf 1053937981793255562) (lf 117658213859356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 12818448392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 846758097832804360) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 16107044899) (lf 15944596496403) (lf 15944596496403)) (node (lf 1089973376620322978) (lf 1135002771930857516) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12839366271999406669852) (lf 1004418175557320724) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 765703198936973324) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569869) (lf 7600842263873569800208) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 7084369475098456277038) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547813) (lf 1004418177033715754) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 828743702276407316) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 83568521216024) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 8855419045659984740416) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 108864469794886) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 7748515307749944885286) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1062947375842721842) (lf 1138823)) (node (lf 96218610196615) (lf 8855256894083166552088) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611403) (lf 1008923970718318676) (lf 15906611403) (lf 15906611403)) (node (lf 1990771) (lf 122609640030288) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 878294295977984016) (lf 5301723147) (lf 5301723147)) (node (lf 59927477723173) (lf 9298140883638609985564) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672326) (lf 105014500835340) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615723) (lf 101160438923272) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893331) (lf 684626311150501904) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 1135007169977434156) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 882795693293994020) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 1098979471933243404) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 7084387473004291375120) (lf 778273) (lf 778273)) (node (lf 516151) (lf 131953610063926) (lf 516151) (lf 516151)) (node (lf 13282196226605860028456) (lf 1004411580903374904) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227941) (lf 1098959680724140052) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 990893080071340088) (lf 2483200005)) (node (lf 2751782921) (lf 8265105198911463276568) (lf 2751782921) (lf 2751782921)) (node (lf 131405532684431) (lf 122605479125012) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1062972121699680338) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 11275624488) (lf 44531361882121) (lf 44531361882121)) (node (lf 3154485265) (lf 100066832859176) (lf 3154485265) (lf 3154485265)) (node (lf 136354475983000) (lf 122609103093772) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727732019293) (lf 1098993765584617480) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893333) (lf 8855139796094808195088) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297241) (lf 1080977167783411756) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 122606553202724) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 120952453726220) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 981863889644453904) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 119860592590926) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 891820484734795844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 9002776810074652622884) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 107759119499332) (lf 13355835527)) (node (lf 11342758052) (lf 1116978477548273692) (lf 11342758052) (lf 11342758052)) (node (lf 63227757764691) (lf 122607492284424) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 91262015340552) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 131948911886371) (lf 5570256915) (lf 5570256915)) (node (lf 7583637521) (lf 8855364989270316662824) (lf 7583637521) (lf 7583637521)) (node (lf 1810525) (lf 1004392886789505044) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 747687700647411724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627475) (lf 864770297587662864) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 1117024657037197356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 122606687420454) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 7748380189865518874644) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 702645110390882328) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1062939679261327396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885804043) (lf 3506553) (lf 2885804043) (lf 2885804043)) (node (lf 4094009387) (lf 138548935098396) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 120952655151112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621024313) (lf 81370839941128) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182728842672787832836) (lf 16912769148) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 13825065004) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 122605479460884) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 1062940778772611084) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 9150368766067990708240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 8043645202929371578414) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986815079) (lf 1062972119015325738) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 7453331363877431509012) (lf 3326229) (lf 3326229))) (node (node (lf 10773348923201055662114) (lf 1080947480969183256) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1622212) (lf 9298276011418640646208) (lf 1622212) (lf 1622212)) (node (lf 8855513644349823500462) (lf 1062972120894373958) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342667) (lf 9002956955159259398182) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 846777891995222072) (lf 1597579)) (node (lf 100617059360903) (lf 8855301930079440338968) (lf 100617059360903) (lf 100617059360903)) (node (lf 15839346884) (lf 1135026961187029076) (lf 15839346884) (lf 15839346884)) (node (lf 8255332403) (lf 6980100176) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 10939924496) (lf 13892722831) (lf 13892722831)) (node (lf 3154468903) (lf 837761893560320040) (lf 3154468903) (lf 3154468903)) (node (lf 14430134471) (lf 122607492284428) (lf 14430134471) (lf 14430134471)) (node (lf 8255266907) (lf 103359462211592) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 7600743184681767469072) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 1080966172666970156) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695248) (lf 1004411579561197604) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067577) (lf 945859281344233484) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 8043645186436697161744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 117660227125306) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 1004418177973239864) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 1062930883168501780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 7748515319844572790844) (lf 13221666949)) (node (lf 57727112241161) (lf 9298140881439586730008) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 122609103093823) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316500) (lf 1062970465587028060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5435957257) (lf 107214061027372) (lf 5435957257) (lf 5435957257)) (node (lf 7583686697) (lf 119858042454056) (lf 7583686697) (lf 7583686697)) (node (lf 67626206978123) (lf 115455096930316) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 1099008059235991560) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416458905) (lf 92368640737296) (lf 12416458905) (lf 12416458905)) (node (lf 136901614182553) (lf 131948912214060) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925349) (lf 1004396186532397094) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 990907372917112844) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830105) (lf 1134986279256752144) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 14630469716) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144620) (lf 107758515519556) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506487) (lf 8707691955289546227748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 891803995751956615) (lf 3342701) (lf 9002956971651933814852) (lf 891803995751956615)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 107758515421192) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 107756703023112) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 11216124825265393434640) (lf 9150666016837537234984) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725718605909) (lf 1004406080929234964) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 882795691481792524) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 981863889644126224) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 105564793733166) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 1004406082405629994) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 6936741465019331723284) (lf 3260681) (lf 3260681))) (node (node (lf 12953329809) (lf 7084306412609045069848) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504854511682) (lf 8855401025763917086774) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 1004413780866187334) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 9003074047650059616292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 9150449837458353291292) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 14966128648) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259417144) (lf 828752495148040200) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046451145187332) (lf 1135012670153392192) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 15033172012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 1098959680724000788) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 93463857414156) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 105562780467216) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 1004413779524010034) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 8707709960891962720276) (lf 3490073) (lf 3490073))) (node (node (lf 125905424130181) (lf 7084333434206809341976) (lf 125905424130181) (lf 125905424130181)) (node (lf 58829979607051) (lf 1080977167783460942) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194665) (lf 122609103142986) (lf 7584194665) (lf 7584194665)) (node (lf 3178833) (lf 7748461266753439596586) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p27650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133e28984ce89a7144c26945298a2214a2830c3c120c1458e1e29162a2a307c48a8517f8ade4462893c1d5224d43ee0f990faa17f0e7c85f4b6b96d645f62f58612a2f704c48bcc8370efb21d43be517780720f3a8bac0fd225a0f3a8b9c7bf103f20f440f47bd90ea1ef28b8c1d9019145be0a98188840f088c112800f0a7a081a8b6c63f079e21ae3ef886a9eab03444f24f1f9eaa3c7a8b5c1d5076545a60ed83b2a1fb1dd443550718b8e17342a742a98e360aa40dd506180ba161c1f9505d814a028401243cf876e0f3a7f7c5090e62148a7abc2c90596268a239c3c508e53d567aa8f5709163fba7aac48308fe3d52826c53d040941160e18371029205ca7fbc48320b92fbe39484e713be07143c4c83f02e61a8e3ea8788829b05343518455098d2fb635583648a4f14242934ac58bce17942a7430b873e046c1854a15906e21ce43a887293bf14240e284e70a45277650a8ac513be0c6c4ee4ac5864e0c845624a1586520c7c1928a1497cb2f945f6845517dd3ae62b88eb89fe33e74830848120e127961db803901f644b41e744738c6611ca18ec31d13c93c7e7ad8ff709023fc25eccf81209a1204822447381d211ca568c73521fa45842a74acd9e3e3b1c2408f1894430f0c2da854e86cf0e741b34323834206ac0a0431d863a0c8c18c8acc863b2b4418e8bd8943306a40da814093cb28644f283171441459e0708474a2cb145428884b6a2c7144c28a846ea2c316142c0871a85cb07ac172515f83a205028aec3c501c211ca8adc6ab06cd45662cf81e9050a434287ec73521f9455e1e28472a2ab214c3b0c8310ec1454e7988f3308523cf21b4c39d06d145462da808104e10ac61d082b0a29f0e6c0ea83ac841307b42b78208a27b44f48a1514da29a3bec13d8f22a29b0a4413b8f02a10f0a3c843514b8aae164a8a4c93d12820b0c4a45147855a45162f985ef0a9d0f2e1db83caa28707a403982648f4b0a1c3d243b58e860ed28a0c557079d44fe0f68253061e08aa89ed09d0ec92e6605c80bf1cb5284e509913d171a0c9c5cc513d86320c845d74a139426280418d8a04820b00f4082513b9d1e08e475d51398e421b0a89bc39d0c4a18a41b55135806a0f462ae83d08f4b15742cf83b703d201cc01a82650f4a0f423efc8310fbd44ce2b786488eeb20c43ba51318dc2192a897c3b702d642e487a912d8fc21dde3e587769d7301041024eb59d6a122423e8eb69d6b3ad42418eb8a11f161c847512b8e8614a2894c74303c60eca893c389224b1ce41d951238e4a0e9a890c5090e5a111c292511f83be0eca88ec3b70aba0f3288dc07321ad42662ad9098a20f0f0428b851507e51ede0f09106819721ec3db40c581960694062511983da00f41035117813e030a88ac0e908ed0bfe1cb82fea22700bc1e6806522231d6c3ec510f805e0f32886c3c100ae02a41f951018782145c8808d4ea2170c0c84747a991161ea2884c1a7036e030a3c1c8350d4f22043c146a58d4e1a942a75107813a0322102c1ed0409089e0f78226a11f07bc847510587361cf419883b4a2070e6c1da443d8a2e02a421e510180ba0fca87fc7d1107720f441d50fd8bca1c6a87dc63301d20bc287cc09d21ef077c06041938c46153c32f864c832306440d08192a1a314ec86885c2a1eb122c06880fca1e715640fd50f18afa014c1f250ef83f243b603390eb8f2a1d6e43e875aa1d317ac30850e7816a021a872c7350dc9438e42d8796a1c3079412481faa1bf04c486ec81911161de286dc24903f1436635e85c2a1af00a405b8086a1ab1d243eb50d38a76434642b887b1081433e0f28033053207f2866c299219717f42ce85bea1930d7c0dd50c7879a170c862c7db10b721b442d50c38af242f62ff85908f4b42f43d250c1848607e285fc66b02420c3a3f7c7ef217b21ec3eb50bb8bfe16fa85cc5610072122c1e850b78906034c07e50b58ac607f2859c1c5033e148c3c5888b106542c607e90af8f321dce4308772a15b1dfc41e8876a15717a430850a9834a068c15887110621429e2f582b08c2b0e5c0878659060219fc3dd888b10dd043635484d0820f043400981068b8b1714146828b1ccd171672a82931d0d17062e2852d0b81183e30787030c29429681082531fd9427e06e80db03751e7e0f6825304011bbe84f879e887b17d421e42af87420aba376c6ed0dfe1bba842c1f32109428e28b843c8fd720c43f547e390f61fba3a4c7490fc5001600280010af60842850c7e3213f21ec426509d90f61e9284dc7e50fe1426635f85c29023213443390988ea31d44408484f8af20f8a3a6c74d109d42662c985310c791f963a687e48feb170c3f7887b10ad0aae1d082aa8eab1d543fa509790f61e7a84ac1ed0411424e2bd8592a1230384085411d823e047401241178232045c01243b387360eca847c05d0451423628984090879422e1c181d50765194606f82f08c9719442a0864aa1130a3414582751e053f7e7ef82931dd9421e1498279201540e630386032071421606f862905e1420e0d181ab031d152e2aa86750c79006e0f7801b0a9608aa840c1a5035a063a83fc303068907e60f281f8a0fb07bc2a482e9045541ee38386ff02a60d9a83cc05500b206ea735d0791cd600a40168ec09cd741e473580331ca541e60158031006e395283bc1cf074d) (q (ReplayFast.packedGroup 6 0x44e4889911495530b5c1688aa8a42b459c88986c2a4270bfc3e086fca4230ac410b821f068d483e05482b0a41b196c17f520b887a4544897440f881e056c269520988121bfc38184d3035a428a3e3c32d22061c0438191fe8f571f1c3d55207827a041a902c5570799480e0d684d2a40302d40bc51ff842a0ac40d98310a25f02a489751fd810e1dbc3f051fb8fc20f328fcc74d0fb147de105825aa397075c8e551f587ce10e28f9d11322cd46463549190a3e30fac21d4135838a03cc09a89dea3df17ac8f6c7350c2547ae29f854d0c9946c62b7820297ab1a4c1b4498d818a26325b5c56b21292c0e40e883684bf097c1b444c588aa13124c6c98d160626348d88b6b17a946c68d8898ca3d320644198526a23f1d0488f51e7829e054401251e582ae06ea892c1df2249478e0aa818ea3c3149c09ad1790269477e2b6864ca3bb198c38d51db8bc610ba316c62d0e3547660ea87410765475e01e8208a3ab00f484a51d38b2647463a68794a39f1f4441d8526a39b13a4391852486af052434d8356a3971cfc29451c98b5a09b28e3c28b1dfd47163a08612975f1cfc8874b03975e0b3458151c3820604040124b6b8e822dac58151c18ffa212a8dfc849103a1272280c7370a0146f627f81d7111546ee0aa9190a373149c8bc8132a36f082c12b51b585560ac42f78270a3671744307518d89fa1cdc8c651998a2a46628d8c2d1160546be1e491ad83f646ae3ce87e0a35306cc0a0519b8e6e466a8d3c6b309a92dae15b8b6aa34b076c19c9102a347196c08a849ca343046c187519f80260bc23c2c7850efa04c2443c6a3110d467608d8310a33707848a351998cd61c6a280c1d70a0214a28cbc56b040546562dc8424a32706b406144c98d3213228c8c40909a5463e2af8299219e438c2e1518d83c614a28c5c409087946260ae86b309a5461e1f3843aa30b027415741758f0605d28c1d0ff0a4946060f08528a28f13f4294514188aa131a89fc5eb055d44be2fa82aea2571d443ee51238d32131a444c8691111446e8b386c5222721a441a43b587360ed2887c1d709fe14a2880c7df0f1d43d63ab88328ea71d4c3c750f383b6440a86cc19f1095431e2b0916c8a77218429d50b58bd2184a859c5eb05592b460f78ad085530e8415450a9a27e089a83bc50921653d5e1db90c693bb0e848a34893876e444a408c5551021148e39485229123156c86c461586421852447c2c71ead0536285814c911b00bc8a0431d93ba0c72445c511225522061c9912287a30edc1e8487f8a2a440243ec3b7221d21ee01c912e90eb0a1c88d486d8e821842432c1a72151213e1dc884e907b00dc85a483183ca43ca413c03921e909960f4826484c707a413145258a1214921efc3b907bd0f961dc83e486030e5c180421383ce084a108c1e7042110161dd840485fb0e5c17e42a187320a820fdc1e503f507de0f281f683fb07940fe42e783d60b9a3eac39320ed0e9e1c983a6879b0edc1e643c9876e0f22231c3bd08c50f861dc83e087c70ee41f1445f877a117a233c3bd08cd11861de84608993142c264442f8a1e10ba262c50b09891e363ea878c8fa71f543e947c98faa1f223e0c7d50f811e063ea8780833f20f40cf4787907a1e1a3fec83d0ff91f2e41e88268eff20f43bf400d8f9600323dac7cb0f691e763e5879c8edf1f2c3b747638f961d8a3dcc7cb0f711d4e4188752900f20c4403476d90621db2431c86510c51fee43287fa902b21d440a481d90ea2072434c88110fd208e44088229027220440947c791021f1a423c88b108d1d5e44587569043222c4104819911620623fcc88b0ff11f1644587c48f77222c3dd486190c221a2417c861105d1f0e43087c2905b21b4416480390da200a3f9c86d0fe51ec643687b08ed321b43b4480190fa20023d7c87d0f5d210643d88408e8f21ec3a3480b90f6202a37ec8930df9222644686fc9097224437e4849911e1bf2423c8890df914ee423853a908b211429d4843908614ea420c8410a751e46425853a8f1f212429d419f8f1e067a3c6c791033d1e2e3c6819e8eaf1e2c0cf400d8eae00323a9c75300191d3e3a7800c8e971d2c00647478e8e00321aac39506a90d5e1ca8356898f142c26344978a1a125a24dc50d093512662868498893b143424e44318a1e10c2201c3bb0805101e1dd840688030eec2004465877a11928b3c5090a45147e284851e8a4314242904fef839e3fba5f6c39d17d90436289810c876b078c1da4a2183e228828adc39d22b544861e29166a217161c8855115839a4482878c633222942e61db90b8a19f157c86750a7877243c23cfc3a1214d133601e879e855b0e84156420183da0802101c1ed040509ae0f8826a84df07c4137426d83e209b2208c51309990f0e1e184108ca307cc328443b8a2e10ea21cc517087110fe28b843e861b0e7c1864311873e0c42189c39f062511be1e2846e86d70e741b54365873a0d921b1c39d06c508a60f78228844b07bc112422b83de08aa138c1f104e10bb60f982ec85e307cc1784477878a11da238c3c508e1088e0f7822289531454254430f873e0c3a845c39d21150bd60f982f485df07cc17742f383e60bca139c1f104e50fce1e083f288eb0f1423a43af87360eba1d8c39b07610eb61cd83aca11b17a484644d58a261352268c51309a1) (ReplayFast.packedGroup 6 0x18343ae8c7b1c8a331c05a898b0c063872693c0870ecf1d9c3ad80668ebb1c643838c970c1a06dc0d380c104a608b4693875d0b3e167469a8c6f8bfe31ba69acc9b255e32ca637c98b016a02e46374d278e321c1c30681b7034e030464b92a11be632046d38ccd0af2013405a80670ec6215469386071c45349e1cf839b0b2a268c18d89948ebb1d74690c553192e17fc2df827b052609ac64d4d15852616fa631c55321791d7664b822d2542217442c876d0e9a34543ae85530bfe0a4c6838c972542318c6b280b5255e021c03a8dda9a2b154c8618cac9a0f15e42c8475d90ba1db442b909d00e60a1c1318087073617fc1608bac8e1f081c38c870707420e6c69a8c911a72154c3878d070b3e0a1c30685ff15da2cac2df82c11a422172387c26b192d081e96a8207192e4a8438c81b70e0e069c8e480c11ac235cc6298d65193602d420a843f1ad6184c9518d68840f088c96a8c97254234541038dcb1bde31ec6638415016a09e40398e1d1c0e4ac421485a50eca1f8c2024207840e1054116870f0eb9081e64b8c5d040e329c05a827910a634863b692b08ebb06dc0d380c1192e4a843ae8c451a3732e405f92a48ebb1c643838613192e4a8463480b500ce1d743b4827925611c3e64b81b7034e03049508d1b082a1c3c622804d1959346e62e804d1b691c3e38c8707192e184c9508c69009a02d46f086071b6a325c950870f0e0e069c0d784190a52134c6f489c7139613645e14c69836e1c6421f8c6318de31a430380b9085226c268ad2d5192e4a8438c81b70e0e069c69a8d1b1a2a324420a843f1a4e3484214884f8c26031c30380b91361088e96a8c9725420e741cf83a10446089402280170a8e09cc6c48d351a36341c68a8c9100e6452420a8d271a4210a42d2884ea29336246268d350e3206dc38381a7256603043069148909f213c84dd09b08091e9e93d87a70eda4a026c4cd89192d45261d0839b049e452296acc97078e4b4e95083f6a5a3325c135828b04ea326a967c3a515e94b3688883cea56702d4648529b805e0f3c8888066a4fb16b41395273a4e607e2931c12513c941363f5878e9ba3094401787e10fb21d8c3a680690642452a103d2a11b6a15e411682070b2217fc6e84e4986420c9c5834d89873e0e84111800f1b112c661a78b189b5f25446d1cae305822bd26c4c39f07424134112426b873a0e7c1d0826d253609aa103d2cd1b96157472282071b1247246b9420783de0e7c1d08253040d36269668dcb0aba39142b08e49073a0e6c6d192b31b1249f49318daea59b154c2ab8dd19ba24b348e48d61036e069c65380c104f22542966cc5d016a329a965d2cb0ab2155c68a52cb9b96159469a52c995360b0455052c7822246e4962d0ad02614b0e265846e9eab122c7aa52c1809a01a295fc67513194af601b812d048a493a93ec39d07360d3c93e52bb8a9a192295cc00f0032042295bc6df0c9d4ad6026812d00d14ace1ce839f07420bbc1768549003208aa958c073010d4abe1ce83a10b6a020413952ad805a20c2955c59f108144661299118a3a715648e98830a5530e7c1cd8340a54f143c04d819ea54b1c643838613036e10fc6638cad19664a8e214860713614a861cf83a1253f161c02e822aa53b00dc09690aea537151c94cc01704554a5e3c9879b0f2e1f8c3b6885b080a021c22285bea52b159401d928e87bf15e41ef52938bfa16fa948c07501154a3e93981fca51b189c323528ba4f2021a944cb2d06322c528e4c39d07424722943c5ff16014a162a990baa5070dc45d1528180e6022a93fc07321cd49f61d28b9ca4f70d3c2cf9142a4f31da43cb52778dbe192a93ac1fb24e71e6c8b9c7df0799355636e864a9a9b45cc9244a6994d629a41b98a76992f355438c81b70e0e069c64b8d4d018e184c05c8607131549c60b580fca15f03ec8578830a4df15e402683e4a4db03ec85781faa4d715e48a5515d893e4572934c0e10211499e05b891aa4cb186c31f52638dbe0e3218bcabb062e2e92930c6272241497e2b78204a4bb0e5434d88468f9b1eec3e6525b8e82469292cc73b0c1918b6318862c8d8b1a6c36252578136476a90cc1cd01264864293525583a6063a929c1db0759494601682450ac6493e034924da1d607ea925c15d0d66134290ac723242907760ee91478e6e451a445c1e31115492632d81150601491e0ef923d867648f2922c38104c20d5a921c38106f22c7a920c1110cae126a91fc565079d48f639e91028f83149c91b87c1107d48ee27184e1184905d60e2814b09ba05d48b352398642053a91bc321021e1964180523585260a34774523385260a3476d52319fb60a2c7a2522f8b7a1b22916c121095148ae0e58132a373195c33d4b0d821e0444586414f821e46e2073c14f0311038e07380e3037546e63949139839646e2618c69909be44e2609c39d02a606ea206c155081a134a608c6ff0c2530066008443137926ce4d98c3113a2110c60949b39366111c2228c109367273422089b2a45317d4054843ea41b0454906522780224252912c40b0839488e2d6826ea443054c8ad521f8c52193210fc0a5043e0ac287ac509022243d4293521d8096084a907c5f5241d16ce2d98270a4371a6436247bf8efe1efa3c2c78502f1486621787fb8ff620e290bc4e50396485288ac4e50d36))) (q (q (ReplayFast.packedGroup 6 0x11dc71949d7941a10646e78ccb124e140c3718b451b6205a44eb49279c4206e428881a90a2e28ac5218443018e249a94bd0c30315493e28a85132231484e1ac838aa2e700fc08450fd81be042251bd0fd0c81283671e85110a26283c50684d91411282e8618d36921b282c38b87050a2214542899213121a38f451b924f184e28648a18e33097211e47058dcf082a182c8b9524f8a2a38f426c8513178d28de28885150a2628d426c8a36921b2434877928b1c41464e288851305320a547238db10dba438a5eec4b50c95243690991931b9e282c38b87050a22145428985171c4245cc30585d10b9e105c2828ccb1c1624345da8075006a057c22180850ede1f841e685651a6e475450c490d9b4a06d428885150e26144c28b890d180a10a46f890611aae0c445ee82f91b1643c4719848108fe33dc8428e4ca2e7388428a851722e5464e38b87050a2a145c20c8e210c1645ce8b99193249d4a2e28885150a2e289451b84411471484e28a8511182e06e40d48e210186484a93ec13d168a33da93dd12d01f1282e8778a0aa427145428b8bf9088626d25f5c7170e0a18325a2c48b0902393456ed1491c65282e50585110a2a484c5a28c2d05960b3c56e833917d5484e9098e210a2e1454927cc07037206a422180c71385484e7109193837214540d485170882111c06189aaa2e706e428885150352145c6028c2d088a030c4e048938096224a877c7170e0a184a505c5151415435e28a85130c2e186466080e108ed424e665855721de435c647803923260f3c3ec874d212619bc01c9193079e1f843b19165024a279400480691891435e66592130ace435c01d91d51929435e8a18cc121de155c8b990d70ec61f8442a83cf212611e43378d55198945ce87785570a22145425b866f212645cc4295213a286330466590ef0aae144428a8cd5242611fc1e787e10fb21d8c3a690d7212648fe33784b6a28714542899142a45b037c0825213805e31228c9c48b0902335466091498c4e458a8a1c0e108e144661e290f0a1df08b48cb82431929439e37190e3830e141263dc59118f6019a869d0d31961435e28a8517024a312496080691962012c869d0611931430e2b591d4a127155c28a851724d632c48309093193142f639186c8a1632a3c26d8a889c8b187c34d82e6867b076c19e91029c4707bc0f682549c3b1424272863b0a46285433d4e0786660c426f9d1f90b2137be12790bc9bd306848c94de1860641f41784ddb80a608426e5c0b9010d178610882130bc21964909483d853220f229bc53708c936d603a859d252d35ae14a8d6a9b4f0c0c1b34d89a1a64a4a6b9c169216d35ae0b490b103f935a61378547044d35962a98b7b23a207e26b0c125096d34e603a808680e30ef406b80710e8d34d609f81390375346e03a8d1a9a4315e402683e29a3716742024ccd8b3e0a1c8a14cc7860608a265cc6ab0dcd32ce2bd921c995b15e42c94ca78cd648b23fac0750b3a1fd42024ca184220b7c3d0c7b10f41326e01d923e992f1a348984c918aca00ec0fe4c8b8ace193a640c00b05cd31ee162821098df159401d83cc98d3167c2e14c6386e62bd23dcc68d0c991e46346864a80ef0b9c3dc8790809f079c03b804f001931763b987dd2171314e09689e4989b012c119924e988b03344f24b8189020f3a418c29903f109ce2cf889084d701d425c840683ef1e740fb4207a1c616fa0dbc83104e6081c1358559192e4a840db8c4503f22e043cb885b1a42167c2ce8d65255e376a622c26b0486081a5c0c26b0af206dc4188273040e15640fc87950e9a42f25bdc5790ebb17f42c841b7836e325c9508df3106209cc103826b0ab2090c0fc87950e9a388c21fc5790b4906de3ae826b192e4a8438c81b70e0e069c1d0839b082a10fc063861316f632b465c8cb3254a181c2148be305822e025bdc7190e0e1d7430981b7034e031c20a883104e6081c1358559192e4a841ce83a118d2092405a81f90f361db4958808716f601bc93e4b7b906209cc103826b0ab2325c9508c9b1aca314c6b5804d049202dc8774851a2aa1642418d2d1040d169630385908a5b09244184273840e00b40198c4484d731ec66388511c8a09ac2968c5c84d7331c13588511c8a081c63d802d189a16641398d730b4a381c20a8dcb03fa46ac5bd427384d6081c016839d074209cc0378241016a4a2c0fc426b840e325c13f826b1ae5317664b92a11bde013410381f50a564b2c20a8e1d1c0e10a403a909b07c531364288e45198e081c63d802d03fa325c9508def0f261e6c3f187df16f6372c20a8e1d1c0e10a403a840496f7081c01683cc90a3331c1038c7b05322144703807516f61e6c3b690d71c392dee867820690a3081c66382990abe31ec01692af1ae6214412081f890a301cc3cd876d21cd081e1038851198e00a463d4851840e21446268029192121461038c5d16f6325c950857118de00ac0148c8b195a44642bc8ca104a2318c428885b1a42167c2ce8d3498df31145bd85b90e3206dc38381a7018218346374b7b840e2dec6408c5d98ba00bc0148ca698bb317401a8c449903325c95087190e0e10548848613190231ec6348c449903325c95080291a352dee666802919011d769698c968e1f181c05f898a84470adc1668b7a840f088c38c81b70e0e069c103870f0182) (ReplayFast.packedGroup 6 0x141467b815f104d035e72685150a260f148788d8b0c3601e40928511247e18f2058ce4d0ac20f3c3ee88610fae202c03c81250c32117c23280d3016207f406b863d0ecb19bc8b241fd80f203fe09287050e260c54348916481af01e42888513183204440e5872322f6459a058ce4d0ac20f3c3eb880b0c32119406980d7001601e422f81110fba21843f0876f024a310c38285110a0e1c4c289851718322fec0e591650cde1a4431e831509d204c43bc87571996024c042407981fe01e46e7855d0b721c5c38285150a26388430581fd0162248c3b28e33228611c46228cf68ecb243422d8c7f01fe01e46e7855d0eca382c2ce83bb0a2a145c017887d0fae1f8c20284291be241846ab81e700961d1a491c1fd01fe1d94705851707fa180c5ff41fd81fe01e46e7855d0eca382c2ce8923121a49f45a280bd1b4a33dc72691431c66115463f802f10fa2f743eb87e10fc61d8c203800700d102f6245847f140e33da03cc71701fe16e4382860b1c4201e4719890d017a11540dc85110352145c0fe8bfd0eab3084222867d818626e20fec71701fe16e4382860b1c4201e4719890d017a11540dc81a903fa11041eec443018626ea0fec1b90352145c5ff8447018626a205ec0ff0b721d94705871703721c1428881a90a26145c1fa8df11c42182c2148c0d181e111c06189ac8163145c2898bfb0a22306438b87051c42182c0fe40798eca382c28a851308e2458c00c8549220e37c403c8a2301fe1d9462e8e0a80f3144c28a84710032458c2a491071be201e4726914319ee0efc8788d8b01a2186c0f580ff0ab61d94705859d077624343aa87f30f1e0f74665807500621d3a03ccadd0c6e03fc2dc87651c160eec491890d18861c5c38285110a0e145c63f8c2519ee2864069802b062a1a341fa8e210c1637c424a8493085201346b987f70fe21d8c3f2806507c602b405e80b10a6a26cc006867d00f221cc3c54d739c421d9470583f51be210a407f8c5d9a36332a612cc7f01fe248c09e8da507ea37c45ee8c250abe00b492692c097bb08b41228bdc984b475c69b4bdda2fe34da07fc0ff199507f62208c1a81ff391c3b280ff03fa10740fe8e3d0eca382c0dc81a90a26145c71091491c6612e41fa8c7f018637c4544c0b7085226b243dc1a90362144c076816b031612e423e8a8883fb1b745ee892281ff391c72680ff1c7a21ec8a18e330832373c23f90c31a6e158c01983cf0066158c8a18e330c32144428987e10fba1e7443081fd0c820a5435a90e31b6121ee7268cf7006230947198c5d0ee61f7443d4c5d81a61dac01885110a2603e46b9815f1b621b8c2824c258ed614542898471019a106407d8c5d1b9d1dae245876a90f742e43b5c4191b9d03fe72687651c1601d472392af10f6309467b816b01161dac3b980fe984b4abc43d87651c1639342898c251b9e12148a18e3309722cea957c031006a33dc6128dce90f7393443d8c250eca135c20e4c258eca39348a18e3308f6382c25c85130a2e2fec519ca331c4121ee67b887b1b9e15a4513828b1a6d21ee244816b10f642e46c587e1249e1ddc71980d301f1289e020909481ff00c40b5848901fd282e8a18cf684e70a1c13947658a2a144c3b28e330a2e282c1e1801d08e1282e3b28e330a9a458a3b2c76519951e9e2888513151e307c26e8c248ecb4a946ba8a2719ee282c7238765050e1e9c71e92af25654b2e00b90a8a567475c72686bd08f62d0a957ca2719ee282c3d387650e1a1c1484cd1d70dc91e9e4918a2719ee282c72392a51aea0a1c3b2859f077a1e9c0c390990d6a1b84726855b0826170c6e7885d08fe1f7c89a50998a22144c28247a79c8e4a9438681b11b620da495792a51aea0a1c039859f0a22144c282841302be04046e7803501161e9c3b78d8b10be0bcc84c86291c994abe386870523ae1b9a3b2c7651a6d49ee35f8b048ecb00cc5138cf71416391c14c855f254a35d4039859f24f61d943b7876d213a217c3cd82630b7e0afc0fc52a58a26145c951c0810b6a0f0a93dc033144e33dc5058e4705324ac463f80b71c41290e06f862905e5282e28985170b56105420b8e210786373c71e806f010200d423c8d7507961f843b78dcb04fe282a513c0d30062289c7238415082e373c71e848102d603e451dc7730fba0f2a513ca271476373c07681b9035206c463f84131c7a062c71080c308fa28fe05b8930947700c406983bd090249ec89a4a278a22144c0af816b02d238f46d88a271c9a28ae3708504944f05ac71e815f0906289c0b58e3d082628ac6e74a278a22144c493c6b50a09248e48681b90352144c4938e33199638840618c7f016e248c22a892093af275c51d4a2388523882506c5130a2e289c22a8a22923f02dc214891e924f332c28991630a9a145c28a8471003a0f0c70583bb0a9200648838df1228633dc2398d8b03d603342888a0d124e1ad4282815f006201d407b87710e8e013463f4a07a28638ca4ebc4411479249e4938a0d0e2e1c1428b89d719ee38843058a2f168a373c2098e0b140e28ce21483f51be128be2888517145e288c2208a308133025c04c874693af243428991431c66275c51f84551465275e5218a0c924f28344eb89271487140c08349d793ae33da515c5150a2600e42b090b90fc21f743bb886101f6190406680d30c2e)) (q (ReplayFast.packedGroup 6 0x30dc0c58d03077601d42aa807119c600d424283cf0fae1f843ec90970fc61d8c3b7874d00f2014420385390b42168c07a8ce520c23364625804b016608fc3a3914b00d2084c08986710cea19cc37e813081eb340c6798ce3090a155401a83cf0fae1f8c03a81a90362062c0288403085233b2028c079090a155401a83cf0fba21843eb8749077630dc28a85070a2612e425f8cef078a43c466e81eb0c3649943388673108216841fd884b103e03d424b849b00a20f8a07ac5110a2a145c60284dd150101e628a85170af615e466c906119c901c6027807119de12e467681b90352144c28b83f519ca312c0618a8880e30efc03a83bb0a2a144c8788cdd22c611c40f58549019a00648838c4b19ca33b40148429009a1d2c3f28d2080cb10ac0dc85110352144c28b8079083a450c03283f5018601c470b8de718ea10a405b89a9135e13644d64071885601e420e806500e211ec71581b903520fd46fd80c3191202f621480b7017901c62158079083a019425c80f5009e06e438285110a2a06a428387130a26145c60e8c19182a2fec4818691062a04f451683f5039604440618131136e1df42218093106e38ac6f28c4118e61e2c29383db0052018c03886b9102103d603c842b083a01943379143009e06e428885150352144c28b84b7027a0fd406180f51c7232247158dfb09722a2207ac5130a2e19d46cf8d9d1b2e11ec25c842917f501960278e1300ca03d424a86751b3210b609e916481eb384c8a18e0308f630fc0dc87050a2214540d485070e26144c28b8691027a37fc1fa8ddf18da030c05b89a9124226e44db89b5085a044434f84bd092603d224ace132286380c23d81b90a2206a428b8c231bfe030c6004065a286380c7098619009e155423d83bd02ce2b743c787eb0ec237fc61f81b90a2214540d485070a260fd463680c31bbe00a405b89b5009a348424a8493085a01944dc89b7097a12ec07a4add83ca3494861842082cf145428b857b0af2352c8308dde816700d40b380b301091bf63c086fc94a3145428b857b0af228de6a390611b7128ce28a85171ab641846fd4a23845a452a03cd1431c5e38140dc81a90a2e288c6e48e1b07ea030c03c4a23878e1072503c5150a2e15ec2bc89239aa641846f6442b924610ac20e490d806a022c28ec76f23f5146e2d685d4885710848a481b90a2214540d485070a2e0fd40618a07187e380c7028dff18da377c48680b7097a12ec51189b9135226d428d851d085610b4249849521b1288e288851508aa13644e04a07837206a406183f52292145c5038e2f1c3601e663c80791bd9281e0dc81a901860fd48a485110a2e243425c8e1718ea379c05b8429135213644d7490d835206c42898a07121a28cc511818f14a128ce0dc81a901861444289851717f630644db8443016a31ca486c51316761444289890c940f06e40d480c30a22144c5038083138a139c4db4a07a3ae06e40d480c30a22144c28b8a0717f630644db8443051634aa503d1d7037206a406185110362144c28b8a071446063c5418a95088634ac14a8dac9447144428986df179a144c505c4e5179d281e28881a90362144c49989c5031e139436f89c8924745240dc81a90362144c6798ce9031633bc25c8923140e312c67680c3016e24ca503cce919e6452467784b90a22144c0b7808319be281c60c84e9183e1b7c2104a07837214440d4851309ce030c4e24923897214442898b3b14a224362738b489053037c179476b90e6212207ac1cb0f1a1daa03cc0b7085202f44d4404f809e20a46e791491c660ef403c81250a2214544868cf7007e042406680df1b16332c0f58c7f005212dc1fa8e210d1a37c405b8da5009a2f7403387590e8e01d403980f4921b013c03c81250a22145425b8c7f0d1a04b46d24829921a34dc2b2803b009e4524719882908f238f45a28cf71996464c947490d809e20a45a291d719ed20a666581b9035231fc3e4c0c1016a260a3b5c42b0a361bf207ac7c91c1503c630c8a37216d013e665804f1b9e03c4726870d03721c140d48c7f01ea382c71080c30826105405b8e3d1c8e1b9435e89be81eb03d40278a331b9d1d3e28a851308e2458c00c84c78a92441a07ac04f1b9e03c463f8ccb037206a428b8e21018602dc4d440f1877e393403c85150a26131c67b80f5090612240788e331c7a43c43b58d8b07ea391c0f58413199638846f88c7f1c160ee4026807508521d3c3f98d1a898f39340dc81a9228638cc23d8e3d07ea332c71080c31be231fc05b80bd0852104c70540bd8a2a144c28b89ab08aa26b2027ce4d017a013c0178c7e809f39342b083cf0fba21840278619098e18fa3e4d2a51ae9131e03c8357824a1d920b1ca150cfd035e14392808163061c083404f816239342b083cf0fba21843eb80cb0fc201e462185150a0e144c71983c521e2362c505861b0eee15841db882701a2190431f81bf0296391417382e509c6131c1bc810f104a20a43de87c90f1a48dc0278356816339342b083cf0fba21843f087770fae032c1db80791886145428980b11c660f148788d8b03d6186c06b8e3d228633dc41380d10c7e06fc0b182e5121a13a4320490d8a22145428385130a2e309c6068115248202640fec81d0f15035e72687dd10c21f843bb856101ae1ad428a8513078a43c46c585112286) (ReplayFast.packedGroup 6 0x35ba263d2a50c32475c1ca8d78897b450c38681b11b8a18643108dd91af6084c1b48a4282cf450c2a992a502ce358c5288dc503d20a1c2cf83bd1b1237020b3c553254a00d41ca81670cde4594092813d079a31546ae87e10cea09443b18d79258201a42b7864d1ace01142634395806a154c039c3cd0b3e0a1c03980350979059e2a9816723ae35e2131d1f92295059e8a18d6f076e1444289847f226a1f74430863d0d6a1afc28281871abd04163c7804f0aa64a9408281671ae2358c1db91431ade11e489a87dd0fb221843a683950c32098a1cad2a5009e35e42c48a2322fd098e35e863c82cf0a1c0f4878f009e154c952914304c616241ca8dc5077a152c42b8166872b013c3c7914304c616242a9839509c6185c8eb8e3908f218843d28d8f069a20a22c4c04f0af615e48eb8a3289c700d41db859f050e07a4422884121a21da43eb928109d644d21cad1d71c85098e2cf81e90aa6098c1db8811140e38bc23f8619220244d2131c59f050e07a42a98dc514a2098c6e441058f1e013c2a992a52286475c0828d631b8a29446e48dd903d20a1c2cf8263877a1af430c90d0820b154c95283f9006a0f343f087db0ede216c1318d711af219d46ae813d0526144c28b88910b320f0c037801d0116057c0824263806a0a1c427878b0b3e0a1c03980350aa6144428385130a2e3d5c2c483cd0d761adc32a87d70fc21f6c84e876f10b63334131928125624a4c2df839509c613a404885fb181a47048ed478b8f16390a427c287006a450c4088e2f0c321622408c3b7090a09cc86291348f17167c33785531eae162435a8617226516262cf81e90aa60edc1e687d70fb6210442d85890b7d1ae6032804f19fa34ec35c85550f151ae635c802919091ae60278cfd00ca34ec35c83cd1baa1e3e2b891d48e9708b475c46b98fb21d3467e8d3b0b821ae42c9874b0f17475c728474b8cde19d42168da88d7300f411682008b83145428b857b0af20eea2a5c59f213a210466686210c320d346bd8a431bb103d614c827f1aed0196019804f0ab2014428985170516170c3cd876d0fbe01942d5841507860f340378dcb1b81019602785c30f2e216c145855900a24a940328cdb01ea33f2032d2a50e2e1c14306804f0b861e5c42d879b0eda0a2c019855900ca152c6bb874b2561152e28885130bfe42ec2e08b511696167c26d8d7082cf37546b180f58b3e42ea032c7170e0a183402791430826170c3cd87df006615642a54051809e014403280f500661ae414585c30f361db40b38e0f00ea021c3a5c0b91c4d059e027855900660a2c2e187950e9a090c2ff84bf02ce164225fc59d00ea12fa35cc4190066013c2ac91430b861e6c3ef90ef0a970f342a58dc48b8700cc2ac828b218103d6028806501ea00d42e190ef228610646e2804f0a9706e40d48dc1018e181c2a545c3805232148a18029009e1c5c382860d18ea00a40dc81a9018e31cc2fe854b8172125628a8513092903d60288065009e170c07a86b91a76152c7078075228638dc027874b037214540d48513190a030412780b5128a251c22a89428e9708b464280b50856349a2a5c03d228638dc30c85550a22144c1478db3030e42542b88dd508fe0f3c3ee8861240e14146d486b50a951ae602880650a22144c35c90c3051e439c68946b980a2019420c80f50d721bf68618d188d73430c0278555228634bc692847f00ea0f3c37e8d2a81eb1c5c382861300a201942e186b90f1e013c3c5874b01ea384a3c7c28f0f1e084c8eb8d128f1f430c69e474b8e961e2e20c8d1923ae37623a5c075009e155c07a8e2b079a1bf605c91fc81eb155c28e80f48d73450c0278e370d72181c71346b9837214540d48513190a030405a84948b871c5c38285b90c1a013c03291430526170c70185ff0bc306e428a81a90a2637fc06380b90929170e02785530b3a170c3b7885f2175170e38b87050b7218348a1804f1a7202d420344bd8a22144c3f087db0ede12f22d0c5531c5628cc86584290a73215c3f18d1a897f1444289879b0f2e1db425ec85b0116170c0af8926897715ec025823f042112564dd89c708aa270a203c5530a2214546368c7518e601d42ce85fd2196215c42e87e30eda346c2038d390886308422a8c2c88bb156486d442b8a2a145c026804b077737dc8308d588427061c28885131455044e2d6827081eb144428986dd0a0a057c045807523ae3492059c57b0af201c668290611a3d0196674806519da10a4676804f0e2e06e438281a90a2e213a032cce900a2013c672806500e2338c059841919f902ce28b851520c23364625804b047e00a43a78cef03ce01d41dd80790aa61674059884d0eba33b2059c74708ba2102038cce5009e155c01a83cd0fb21d3403c85170a2a418466c82390b2619bc8b28ced1896049405b889280cb01c4671804f189600d42ab85170a2a33948308cd903ce01d41dd8079186e141c11f804b00ca0f3468187d70fb2452484b87e30e8e1d346778213080e044c06c85930b2237442d187270bc101c6625804f0e2e06e438281a90a26106467680c319fa182c05b85fd138d01962aa804b047e00a403a83cd0fae1f843ec90970fc61d8c3a682130422101c20180670b26164432c809b0bbe168c05b8673238210c2028c04f0a2a06a40d885070a2e10ac0328cf319d2)))) (q (q (q (ReplayFast.packedGroup 6 0x15642ba848108fa14c41fa84568aeb1e9412481c1253a1da423b87a50492070401690ae85cb145428987a5005a011423891630032152488382e48a63145428b8a36897f037c08544579b7237b420984190d76377c6fb8299097e20c20e0c0d301a2115c4488633038111de0928078801309242ac929d00124af222bc5150a260334069847711210b9e28a85130c32186c44890f103810b966f281fd8ab2090c13991d103f5070628a851710b902ce03680690382012402381fd093901e628885150d1a12da022c5790af61e9442f85790af6115c5198573008a29441fa8d49077e01e448185770aea14ac29887170372145428385130056162c05990e10f261e6c3cc80cb10161dd443082e50b822244878847122c635f4066801d00321534173822b069a09c415745c181a6120c23180fb08ca18fc32081110ce61a648df458b808a29442bc857b00f20fd429ac5331a91115e0228a510af215ec03c852b0d1a45248b288910f4a04941fa80d30056352422b80fb0ee61e6487080b30a67094c75c4457808a170452840458af215ec46b8045012f122c24088751465011646b80390af215ec03c89030aee14ac29885330a6a15cc28a85070a2e21fc519868d079e1f5c3f0880b0eee162c8309107008a1e944498d41249e2244069846508c6279407e87470296044424e812b08ae025c0fe458b91ae00e429580790af215ec43f8a330d1a0f3c3f0879d0fae032c29885731a920b944498d7d0c520bc44c680190b1608a40fd82530165224e288851501a235844f242e585ee0c0c6be80d105c921fe46b8039112602cc2bc857b00f215dc2ba852b0a6215cc8b686730b1624246a4910710fe01143d280bf2535242601c83cf0fba2184320916d062a240c28a85070a2e4184129890910921ef44878d7d05fa0c0c55b490f80720f3c3eb80cb01a20b9491b89e49213094c2898699157d240e28a8517187a418461d48938a5614c444948d78af215ec03c852b0a62019403980b3228612f401d8891146611fc449d16d079e162c8d64875a292224242ecd7d20c2350203cc57b0af21da42958079249e1e9442e887501da04b450c88911126294450485c187ea1702449c0d30902314a448c5150a2e35448308de690eb15ec2bc885e90bb15ec2bc885d10bf014435d485d8e0a1c4c348884f8a2214540768a19096d115e28b8bb280f315ec2bc876908ae01e43d2812d1432213c382871322ca1a4450485c18af245246f3857b0f4a1c5c0dc87050352120423e8a51140e10646f28cb1018617043058394909f15ec29585730a2a144c28b9061220e350462883f5003203440968a5113ca12042388d5088af06d4389830f0af615e43b4852b0ae603b403280b3048e115c09287a5005a07ec3cd8761102235240348045108b09741144811a20e011403447a58a2a145c633906118a1115e2bd85790ed203b403280b3048e459433784570b821e9401d802d14a20fd463347a58af214ac0fd879b0f2a1f7c3a685970bfa1e9452883f51bc91e9629583cc8f171a4425b47698a2a145c6cb90611a851bf612492ac8d77145428b90d28d73012c03482110d6f425c3ac4655846a092462840b38a2a145c059463d80ca014422b8c948b4b159c95b44bd8d1a10b222bc0732286014422b84bd195633046628415197a32dc25c85a508520fd465845a58a26145c5db45898486162222bc457009e16262ac84e3807649d2263d0931955115e121804e84e7156412185a480cb01940288c8f23ae013c1398cb10af2115c25e8cd10aa6131c0c39206898f334466a84c721ae450c66083bd0e1a1c1428a8513194a1b9c8ac8c9d254a32dc2ce829121a224444878455121109ce22b84bd19a2450c660804f0e2e06e438285150352144c28b906104e6335410983b30c1a0ac406085ff17ca12541608b85170611545c342738a2e14548308c990aa6450c66083bd21ae138c1398867098e18f4337842c898f144428986b50d7e14140c38ca484e715ec0f3855304e5115e02781b50e0a1c4c6518457062232642638691257e3352139c84104e616742a5cc9d254a32da271c47f07ea32aa263d143198214542899085193e0be45c98b9108aa2e3a22bc5170a2a418465884bd19a2013c38b87050352440c30685ff0af2154c8a18cc1077a06e428a81a90a263124060804d1bde21343a483e508ae09cc64e8be5092a4a941668cb70b3a235c4204457a2863304289845908ae306a25ed093083232aa139c1e90aa64aaa032c70d0e0a0194039909900e60194028827323ae335466286bd19a109ce039806500a21c5c382860d009e47542b88423254a334464e85ff04f62d62082ce0f097238da039c051191d019602890c3191d01460278051254a0194039841504e612f408290c31a1112f601a86fc820b04148618d2a820b105402786fd020a4812139ccdb19da338c2ab8035079a04163f0876f04f202e4958407380a2013c35c810504e64a9466d85530826338c01a807284e7041402892a519b61ae467984bd1a0609cc42e876d19da21d462544bd809e1ae4082871703721c140d4914919de182c6768c4b01860e562fe80b70929041635c806500a2041402792a51a12167c14385531a564a4c42e876d10ea313a0b3c4e91831041602780510d721e3c0829143254a059c25e84c7072a) (ReplayFast.packedGroup 6 0xf961e787e10eee316c1f28c4882570704173807108ee155c03c803901a60f3c3f087770f3a07ec095447780a218f464a8ca519a200ec14b8d651979070628381c109260b9c2ab80790072034c1e787e10eee1e740fd84768a0f0f1c039863d04261092260c02f00e2155c03c92cd256907062498127062a0b9c0388557008a019403c803901a60f3c3f087d90eee1d8c3a692b50b263124337913124e20702249c24d024d11de07e84078a22144c0af8a2b080d049e093822d2362090c1278c4e880f32540b58d32862f316c6b58c48825732541f28d12824f155c093803b0256328c0288079079e1f843ce85c28257049c01d8557097a01cc03c91ae824f01c42ab8127192a019403c803918920f3c3f087d90ec61d3418b412780a201e4093812a87cb05a407e412b808a155c0288031079e1f643a685930cde213a093c071008a155c028803100f20f3c3ec874d0b26164439387e10ec61f5c405874905ce034c31b8507080e30e4627804d1a424b041f2929b0bba049c09584932372024c43788790f1a211c260861d08c9101e03880450aae01440188079079e1f643a685930b221f843b187d705ce034c31b80d70772094c18b8c35080e1c9c28a85070a2e2b5456c85dd09261dac8dc440790161874232869f1176210218bc0450b2619bc960812522c90b9e0388557229218dc0228cc100a200c403c83cf0fae1f843ec87490ec61d3417383170b2616443938c75009a4b041f2924123720eee40c886e862f45241278c7485cf014401880710aae01e41e787e10ec60b9c1288c7485cf00c495a8c7482eb1ca40ba426b849e316207ccbff1842110c4dd40d781ae014464c40d784d6356c03c8071080e351c07c8557079e1f643a687e10eee0b9c0da87050a2206a4389851313ca03f4092815f01ae45946a9866f0d1a1414370926b1a860c441d8822d062e2e3a06bc26b01ae356a135c079080e351c07c8557079e1f7443083bb1aa20b9c30c89e506ae18fa06bc079077635442038d4701f2155c1e787d70fc6202c3f0876f09ae0b9c2898517193205ac06b856704d6352c95285ab1a7e0f0c940801104fe4254682426b897214dc13540d79932356421192a501ae34fa203c3bb1aa20b9c03c80710a26145c6288d4f005611dc6a58429080e2fec2a984b91ab210646a944779a9e314407681b9035206c42098d5303163264061845782d628fa203c04d0772011428a85130a2e10a44808bf917f6348422c87ed0fca00341ff8842877701e40768071036a145438985130a2e0f1422990f10626353c8a4916308e202cc2a6801d062a0f0c6a5842917f22f6c32d81151a9a126a173c5150a26034c0688d512232350207cc03900760194682407980f203e403842e58ade094c10140f987ae0fda05ec56f0f7101e603c85410ada15c48b180bd1a7a120c69740bd80e201e42a091630ada0b9c2b48413017a120c7098cd51ca20a642d040bd8ab233047018e171c6e10a429c90cc80f303b403881b90352145c5138079082639ac05e914908322fac06183bb05ca32546928d3b01f234aa1ddc0ed1cd6313c6248c6d1912321463981e50ab20a646da883c817b03b473584130e2e1c1405e8c4f189210643058c850532101a05ec0ed1cd6104c0dc81a905ca32546928d2f018602f469542e58ab2092417292c10eb61e5487042e58492025e2ac8045024a07ec3ca874d0eca164a03cc2e505ce025c23e8d2f18ea385c2ac8249005a01341dd8069024a04b403c8d9e87771d643b1874910aa34845bd84291c6e1054701409785ce34cc63c8e1b0ab2092401683bb0ec621545bd8096877731e402681c108ee01a2173c2e71c86120c71742e7891211f471c42e58a2a144c28b914908e2458c00e854d07860b9c2448d3d1912384c1728e2a85cf34cc63c8e1b1c0a0b961248429255a081669087eb0f3507066d08c7900564ad2059c7050a22145438980b281f302dc21485fd136102ce50c878a812f06e40d48c791c5e390420a8cc51c0a386c06180bc80e30b9403880970aae14c42aa8a330aa60eec03283f508321aec20a8ded1bbe452443d8890812f0b940388065016603e40e080970a6107060328d4901da1e9438285110a2a1c4c2898de521de14cc3b48a19025a12dc94586912292224422a89d7141903e605982e500e201943d280ed01f243bc0e08535143107066f28a2f025a14d43b440f98a620edc3d2888d0fb21d3402285110a2a03e425b866f049e452a07cc2e500e201940e0926281670b9403880650f4a1d3c44883bd016628cc2b780f9040a003c02091070a62152444687d90e9a0b9c326420585ca01c403280b3146615bc07c874f11220ef43d2802b07ea14c444687e10fb21d8c3a682e722ca0494102864d045a152440842e78f4a0114337868d229609443b440f98e9e2244240845681671d3c44882e500e20194241874f11221e9412783c105ce0b94038806503821e9401589030a0e0ef42bb866f0ce2459409283f50a6222343eb87e110161ddc3b1846308ca03e40a580b28aef1e94022859310a61f7c446845787ea14c2038c5150a2e01c2172c7a50ab20924172889108ae28cc42f8619005a070424181fb24da1e6409288610eca18fa2bac02d0ab237bc14688550f3a11721ddc5150a2e0eea22bc85f05ca22443d2802d0492)) (q (ReplayFast.packedGroup 6 0x6446b8947136a08b42a8857104a6283414982911241251e3038947136b270c50640058af600124a3c3150aa21c2c38185710ade1b9c4f08a071601235e00c894711ae26d41488a0d8c0e2c024dac9c3136900162c8884d10a6425c3ef8005079926d63038aa7049e3a0246bc6070e161c0c2b786e7141a0a4455388d716b208e412788b31369283650682931446289c11c8ef0944f0a4c2b885511241288e45d914c941b181c553824f018a397405c8962928f181c4a38fcb141a09dc7da88bb1f5a08e45614a0d954e093c74349478c0e1c2c381856f0dce251c5038a0c94372b841be8ace941b1c2c381856f0dce2a9c46b8239049e3a3c459c5410a7e1c2c45d88b306d20c0c07282f0928f26bc2b785710c0e410c8298f7f0916251c56d49219e323bc44908e5c940f2f5c1be838114ea45ac5d649e1845a410c85289211d45275e6f983cc924315ec49049c393860a441478eea93873b741498fca917714fc29e88ba936b1afc74849af807a08024d6c1d30181251e1278ea291730b4c5954019803222e44a392871285251e12980c51d063f5c77280b50bfe258a4a2c86f0cf5235e5ac8b1f11ae0dcc8b58b2a928708b42a88ff31fae15ec2b890591d62248601789118b82240e02587d70fc21f6484b87630e9a31ea480d1f910b9006600c88b991720a441478f3a91733c74149904a803300643858703153a08e47f98fa91fd217fc2b786e71201006629f853d003222e445dc2a5044e0bd600b826e803314fc29e870b0e060bd41278903122222cc00c86e70ada15bc20f8fd71f7245442ff88bb1f652446663800f04023a0a459c70b06ca0d9c15284cd80fe09ba17acaa70bfe3f5c2b8856f099a41648378f9509162a8a00cc53f0e060064459890312120bd4487c2a504d924261d9916b11ae0b5c0ef892912aa0de44b342f585ea17fc5ac8b1f06e62caa17ad01720220d3c17a8b1e9207093c74f48b3954e2aac54f88b30bfe45ac8258373154124065ac86bf1fe9235e52a924316b10bd62ff82d51632405a00cc5410a7a0c0c663801905e922ee1a78b1e917322e41488277202122e6825827b200d22ce5228aa715562a7c2ff8379209503c624180f09127072c8f048918e163042446c1cb21e921fe052921090f700e45c0475d8aa61d7243ac0350799217e38f8e1c90bb154c6f7484f88864862421d23524611c86390922e907b1c8c90b4493838a124a418c55722ed07960f2883c902300d41e747d58aa62dea3dcc399254d1e9626e923a8a47142429147998e5218523c9c74122051176016845c8f1b08fc659478b8236381a206c4fb08191dae0e291cc8ed313e48c8476589f646ea3adc3b722691d2e1db888c8d3f1cc43ea467381da019206bc0d71aad19c605c80bf1ca918fe15e82b71165187630e82b5057622ca30ec8b9056623322f6c38d0bc30e440a9836a8b83155c43e45af8ac20f3a2d0c03d030e042a2c5d09f02150bfe32c82fe89ef13dc8e545778e221c2c31a8ac48aeb06ac0d1818a8a7316bc1e1453789f611d229ac057037514ce4a88af708862bfa283c517013e06ea260c1c9026112560f783c10b0e1a92249c4dd22cd11de416880e88af29ac5d280f31409101e22a84e11f310f961b88a6e87bb17b42a7433d89e61024904852903420694269870b21450c5e04984450bba10c2173c73d06790b960e9911684c707541d841fd838a05ca0e0c729237103ee129919680f31ca40e591e9248100c613183ce801300c400480791baa03ec31e41278c52192207dc03101f6002468c8037008a07f46e04079806200246e08031001201e40288caa80f300c407d80091a3201c40938037051a3592004c0fb024e01c438b87050a22145c0e0804d05ca01e401580090b72154c30582e716f617f44298bff18421d84221806685cf0114173400985ca0704015807901f6049c8a483171c2e34ac71380d30ab200246ce8cbd0d1a35ac93b8dac862f01e40768071037206a40d880c3062e10a41ee84130316105466884571c810f7638b87050a2232dc70180b71372110430985e0862f011428885171a422ff44d48749016e111c4268c950ab21642172c0510c7a334402881c101f6049c02282e505cf15d469542e58aa601c45bd884d10aa1d243ce8d210852325465b802d03f24a941408c9c83830704135c051189107068a48c7500f231cc1358c8517d617f40e0426b883210546248c7910f631b20e0cc73037214440d4851717fe0f7461040fb824e452406b81b90a2206a428b806501da01e407d8533143243bc8b281c104d631d463980c90c0e12545ff8443184109ae032812d1b3e36740dc81a90192181c05f8494838306e40d489e1146248f40648a1b05b2248207dc06500f2049c018914901ae01c46e280d318c200ac1728d95025a4ad43af877301f5049e01881270e96093c630412ba1622a2a093c1b9035206c409381c101da01e409580c3048634342038c951a56313c34680b72262062c49841c180e612f4135412b80f204ac2ac8249006e452463a80d3062d04ae0d481b101da06240dc8d13192a05a462780c3147e34aa093c24704a2313a018c55705ce049c0e0812b048e0f946898c9500a200c40b4807901a645d21f2c2510aae019403c803901a60f92095c1c1024e0b9c2ab812b00ca01e401c80d30982) (ReplayFast.packedGroup 6 0x28b6516898a95c32eb4166898a95372eb415a8b68945b0adc5b442238446268c15a89748a0f28b4447894883a700642b8831501761c0c16882b90a0e094c54d81d3075246941968a5115c225a429e8b1f87ee12ac3d14ae185720b445708968928f25ec48d8989131a043c32c92390e5a072c29388370efa1ef44398131246e19fc015894695c317d416582b905a215c457047a38bea1c6438b83f3221a005c3d14b198eb2019a570c97b123626244c68981021e196439681cb088244e429388370f7a21cc91b867f136a17fc82c41d3803202ec54d850705720b44167897f03a62d7a54dc50705a20b3c19d8a9a95ab0b3c1688a9b818a25fa518ca3714612a263858703163d074e129871103a528de30386031f3d28c67ca85ff1f25141e16582d1059e2ae41d48507127d1ff639481cb0a4d02ee05d8b008fd70b5457a461f85ae254215fc61f057e0b5c4a747cd953a0afc57147a380b646d486482aa8f431e8c3f590a68eff08443d082da8c3f24ec1628a9a817702ec3024615839e2b52302c6150c06181230aca311fb518162ff8fd48c0348dc3e683a68b370c6c4f442c386be01fc8da40bb81762c02067c1c915a902ee59b86050ade1c0c38880bb0d22033c8818acf0346076c5a286030e222a2c8178a3715c1033e05d8605166e15bc5a287110e061a443018b19205d02ee3028b3700320b0c5448b45065a0ce419d8253062a15c44c680bb1d1a279c0f38ea9076e154430085d712a22bc454581c70bea2bdc04980ce81772d1419c89e7062a2d1419d832d131a154430085d7118a23044a88af1151602bc05d85f515ee033e287810f0cb20e5c33f861510ee21bc3bf87fd033e1eec4238131062e033c17f859b06a7187c2be835300ed0b0e00c8605168a094c5c1866f0e22182457a82c303a62b8a5c1cb450c060db45c14b85a2f6149a5c1c315131a2bd419f89e703922b545c0c4b115fd2dee4f582d9122d2d2e1c282f295532aa44b24b45953a0b5415f82d715ea2b8c87c8950966f4a1c3024b1f89fa1b9256ed0df093918163028adc9633263457a82c3064e0c6c57189e714662bc2570c98d13ce0c845784add9e8a3aec05a8adb818a2542283c50703660302302c60516012b667f790ff0d3d2b5639891cf0d3d2a868aa80668c0b18145504acf83be440a550c7030ade1c44348860715422632552c2d912c92a86818867520dd2a7e0798af895172b8c162895095130ea4528c53f0a7a43e488b85f694872c144c68a1b8c762be24a1c07915f5074e431809d22e203041a281a303a6484c189492195c60b0c57a4785837e1e12484c909058a0b0c4ab490995ca0b644a74605803218141298607128522ce16c89668c132bd416c89508c0b0db429e8201001e18141d48909044e1824459490992120db430290f9153a0b5c2c68964921314f41b68201001e181419882290c122a72459c53f0a7a17dc54d82c5222e24ea304c24f2275181618a86050c0e26bc57a82c305aa2a6c04e80c1037a07841d391cf1549006600c86091212006430488b31242286c580416382c6149a51fc121146f08541884a1b94361c0c45983af259e3ef2519c2150f152486381870b0ade1b9c5808b050e0615bc49083af0d7e4b3c81d48b3916615bc7e48291160222cc2b78a368a0f14fc29e87191bd20304283809d0bed22ce38587030dce22cc5198291147e2d6435f8fdc947f22cc51b408d8cb219fa044c08d0006022251bc6031fa928ce4598fc8942b00bc50a4a2d859a0b245674a2b88862cda50dc6031f8d26be4d7895705aa24ea4d7c2d705b22a82459c70b0e061b9c2b888b3045a094c4d7829120823fac750804b005e0a442a89049017e28560338a07a22221f24d7c70b0e061b9c4d78b0124f6281a506ca150a4d281e301906c935f2c04490c603209122ce459890985260a4479048b39166281c54e82d5160122ce38183b303be248454e8909116626bc35f8a0d16b126be7fc82371d792486828857120821c0c1d981df135e402445d8feb1e423a8411b8920935f26bc7be90b90fc21dbc01c8f2124fe3a82506caab05ae259a503cb2b165e180c82486bf20d9182600c86090ade3f6a304c0190c12413a431c09d0555182638587030dce182475d8b0110c62bd416182d915c62c14506895090c71c0c1d981df1e8a20e605a89508c130a3c7a2424d9072218c3044019940e4a1c50d8a0700324a1c4e1870304f60a442ff83af0aa215c41268a2b175a0ad45b4825b045a0a94749900d200a19d44f1c59710a61f7c2e0424d8e221c0c348827b052217fc1d78a2b049a2b3c56f831b064e19d456589e3201a046c45d831094570a441498f08944f0b045764a07945a281c50dc56f1385281e51680190e221c0c348870b0dce0ebc51582771436281c16782b9144e2d7c152825a944f400495f9012943728ac13b870b0e061b9c1d78a331436093451388bb200128ce38183af059e0b2c55c4a2b8e221c0c3488a2a945b1c0c00c83af145a3f2c7df83a5165628c63038fd6945b1c44381856f0d220ebc5158b010c0e28b2517c2a50bed28b696790309457414c95f9020944f08e41268fe4944702744d64a0da1f2027457a80c106fe074c52549e1960a2bcc1b9837915ea45ac52549b5805e251e02584bb0d6e019a490c0b51275235e08891388033))) (q (q (ReplayFast.packedGroup 6 0x173c00c4aa7954e0b241598968954f24fc15b8aac94a347cc85e4a4992a22a7415e8ae2934724a415e8a488c3f259c15e8aee80332b5400c861f03b6294230fc61f15aa006438191a515d9006600c8a110c3f2b54559861e921f045424d461f8c3e0b4456a89a30e06469400c891a8c3f1c0c56a89a3234a00644f3424d8c3e243a00ccaa7049a12c44c6870300322b54126910f0956314263dca7501e62f0a628c3b5062a174c5eb8a7517962f0c38f81bf01e618ec9634aa7849a268c11687030032443c6288aa718a200642b582d1125a0494083898301e631ec3038f4f05163b4263dcecb05163d32553c5690ad61544092910f020e3174553895098bb2a7c5254aa7954e181c05c8ed0954f3d3401d8f8283a7074c5534c5396a60c84588424d98a22ffc6288ad5074600642b585670aa217d412685a315da2bac06a825c8a670b242218ad6849b17d414e824d18a22b5400c856b0ace268c575853313120b4457f4533931a1c9c11681250a660b4413d89810882251a299c533236e312a4d1cc5113450936628824d17ff0954545ca2d160109565ff8a8a849b00642b38ad5155231442b585f504aa09345764255865a085412a424d98a200642dc824c95531c0c388897586621a4245dcfb704f23bb2126c5d712ea22ec16582d7049a25842208958849b0b2c16b858d049a25824bacaa9059625d2628cab315a9312e57f87c115e11f363e682cb05722ab206ac0d5131531166228edb04ea3be2622c28b04f23eba621c7fb062d2bae381871106761a423d0c7a105a20b1457547a192e60ae44b0457d8f4215f2620c72309ca459a61fc455093504ce86e8132986f13a41bf8ad8849b072c126441189a610440ac915695ab2b540628ae1186d1a7e39891830d3d30f639487c09877195c24e4ad595aa30da438c86910e11f060e587c098731cb4293451f8e5a147a29dc53b0c8130de6168b00986b08541a24c2d818a1822612c4f509a5308e83083f69213088c4848963144f289c59545459536248458040198a8a031400c4c1d9542341a126c72d049a149a608c527106e20cc3de87f90862304459c4bbb87ce17da00ccb87003207d45dd90890a7e14f412b825d054a088c137832d25312eee00c8b8717762c025edc12106212eee5dd828d05162f6c7a24c11a46e2c225edc6071e752eee1168bbb045a2f6a5f1c60916012f6e2a883d317b600ee01d927297b7416430390629777154430185ff1d5e00b40fc879b0fbe0f4c43e90568afb15f46ed47af8f5e1e540fc46b78d6e12ea5c3c0c5135d2d160198b4525612e0e0198089168b49e40fc4b37858e0b2c5d64ab383be29420cacab309a505e68cd8b5882ef05dc0ca817895db074c48749a39346243a56fc19902e526be48789a303a7074c58049a38596187a487cac311772a74168893e857f223c15f8aa712c60af457648b98a0e26bc55388b912c5210e830910d0555168e5dd898b0b1f110c5e8427b8b8a0b445f140bb859e0b444cd408f859e0b444d24019811e02ec00c87031346440c56781a303b6163c12d87030e2209742b786910b4609ec4218be3042a28b2421c2d10572171410a89688b8b263448d832112f5168e29f853d0e321c441528c11121d163e38189a3159e223c14e8551170617143008843168a092c45d8b37097615ec84b884d0b1e25d433a8fdf0ada164416885ff0b4525d64a582d115bd163e3818acf0aa219bc4ba858e970715bc3888703159e440c0ed869117062f6c5c34b8392ea2e0c4a489d106522492608c359259609ba607cbcf15c109ee13d8f1504f240025eecf17052640f25a2d2331f7d268e1b689a284f70a4c13d8ef893471c0c2eb8711018a141c111825b0bea085415286010ae215bc34883f707ae418425784ab14262f745a289a309ae1092600ca2d17ff0b445f2c2b912d12f8e4c68b97064228424d1c9a315b2272a54dca9b17bf0b3c15c8b5e97bb0b3c15c8bdb142608545af4bdba07240c42ff902e80b3016411447a38f463a6411c8e888f47093c11b8fe28c0318043d1422384462f3e1678b9385a225fa59bcfad05263b5a58fcb8712eb0b44165893e911f25d416882b9059624f2283c507111e0b3c1688940811f031404749d380ba089a338ce7d04723a12302d11100d9168e4da8fce811f023c2d186051315168e05d808f0ce2168a3d1cfb504f23baa377c57b09761bbc2c84601852609ec76c45a39fae0a4c7724543896212cc1a243538e560724300408f818a023a161c111021e2f7a06ac3150e06175c4798bad131a23bc5e88bbb234a0cb428481cd0e52024c5088b97109e149c59b8397021e196441b88330f7a1d5c423923705fe03542d1835283a70b244c5408f83a600642b880bb0a7a0fdc57083a9011e12ac1618253163e28b2161c20112ea003c2fa83f2811f2b841d4857107ee0c543818b8704a607fc8d2832d0676023c2fa8a2c811f0f5c2a185410a7e14f438c87170bee0b0c3d184a7093e06ec047905d17262f3c4e589d1124a26ec4ca89d303962e425e7c5d7166d2e4e1c48385020e0bbc0754b918cb2217a59bc98d17a22eec39481cd08862cda5c3c98b17070b245614b45859a2fc45f18bf5039a024c2218729166f10c43fd8526858706b416182aa956705740aa838e92eb2acc4a482b312e92ace15b82c91565) (ReplayFast.packedGroup 6 0xba431a8453091a205c351878111a909362f385e5015a0064126863f158923461e283c1194e23420d5c7190e161c5c3888ac515a207c40f981aa9133133444c48db85d22b1208fc30f061a047c11344cd85d20d9426683669197337c59148c99196232456241ab83560c4a0bbc0c502ed236646c88db0a9d24862fb8b0082ef05dc4a841618e52072c2848ab30c2a2e1441981610ead05de0bb80ad1b4521961c28b0490731ca4625481f83420eca31fc63f117905de4c6870302ee0754881916b06da422c89380ad0bae2bfc4f38729062a27a419682bd107a187a0bbc98d15fe207c4f38a4b0e521c0c1d7836d220606f457c84e701e6277c5f78837106a06643be86a7025e20e40bb481f862a1f341968aff131a279c57c8a4b15e21ca40878cf28f9b02b452442bd857a2b9a2fbc0ad12421c0c05685f7103e1f322fbc5f713d91e260a190768bef02b42fb8865248e1f320d5c1ab06d517de056892110ca02b43c485490bf215342fb8a1b83be445a4f8c1cb10bd1e263c489ed815a24823c4c98d0f121c0c43286090f1221948cd80190c9200642fc88d3024a317408389ed13df286c58249ed9f46180c7cb48d38b4e17523c4c70310ca077c1d9836d159e0c5446985d70f12449c845898d0e4e2bfc4f4cb050a12286c41e8b0b148a2c6a3c4c70310ca077c1d9836d159e0c543c48b531682295c39684e701e625623c4caff14961c0c43281df07661c9c1b68acf062a1e2457c49d583de07cc1864959837e459c41b88350efa1a9c46acadf0261234e056870310ca1f3449088c7865a2b3a3c4c1cb153e33cc27389df03321e221eec5f107b9219605682548afb233c41b44318afa10c23f5c4fd0dd11ece18a8327076a2caa056c0ad0fd51dfe27380f30a4245e409741d382421dfc65340ad815a1edc0e9460989fe46020e9c1d3015a1ecc30481e32479130685684c08f6702b43db80ad03a61ecc43284b316f52196381881fa34a279a3d9c7b30c1202b40e985f500321c2c38187110f8e0ed40f19129161a0c544c68727118e21943038529192e2bc4046887710de207c3dd82ff05c618d4229924112ba1114599486583c61c0c4328af8919f21cc4ea86372371219643291470c95231e2f785f31133231c461854e90cb04948879147020e31747cb863b16091ece25580ac8eff18cc189451f842e017a261c8cd119e153a1edc1a301910c5e10a833504b50b6e7249288815b02b4616411583e60f14319854e815b1c0c0e991a50bd617bc2f985f50032235428f80ad247a075408a89f511a6294c5758b3d0c86041c07985d5146104560e98703234a1cb44f381d30f8e2c34381833b075e0db491e81d5037a491c2938837106a1df4353895114962be462e8898815b2bfc28f85f503a623543e38703234a0e8c116829d0bae142439680ad168e27e459c8b150222072c1cb865b0a4e20dc419881d0f7a211c24d849d08a60f6c1ec811512ca1dfc567831524910456284870b0bae024c427875707f2130c0a184d5169902b6396851f0bea074c46a87c70e0646941d1822d053a175c08a80ad159e0b6c18a87b30ec2279c0e58b0d22722e140158067008e01340258c10822b1cb428f85f503a623543e38703234a0a7408a8865062d0456284870b0bae27b44f4891713e20e5c08a8659039a024c293884f106e20cc1fc881d108e1d5c24d84c30286114c26a89f290cb1cb42fa81d311aa1f1c4328c4b15e121960e5872d0a4e20dc43981d30f8e08b42f785f3053a006418a8af10cb21f0433d857d118e230c31b89d50a9d1f1e19687c7042a219228fc4ad131a17d446a866f0a3d235646a8b35088a43e44b048d58882111c87c89588a3f2bfc46a81d30e2228fc2fa829d21f21c0c8d28727062e27b44f789171886147a18bc7270396149c41987f916120c5c625d1f70f810c5e116831515ee0c5c4a34b0992a60c5c58448d589220a740e9822d0afa1c440e98a3f0e0646944f387271895234e46988d50a9d28fe1968a3e93ab196c08a870b0e2220743de89d499ef0ba41b341d38bd6074c5804cf3839603cc8bd89de8fd717ac58041d3953a074c3f54ced822201e48dc8483170933a60f881ef10c5339662e89e683a743e40e949d58936483422982e30c69226e313864c8a3f30e428f89df039613944ea912713f522662739201025d093644d88990a9d074e2f581d30bd6093266cccd916fd337e15d8ae6993b0ccc1154aab993a0adc5bc4a458cb225124d1c9a314890af64ad82bd1545187e30f8aaa99bb01ec1374ab599ba2ad415a82b315a52ad65bf82c7156933765778aab05762cba66dc4d5035612a2556c1cb021e2ab2443c88702e533665be863b16e931fe666898c8d031c7c63f8680999b18ec5b14ccb931a2d7c1be83271101033e19380ce845f090c1178e8c998f1c8c89c4cb38d2e32961078076993f2bd419389e6846f093c11b82411f5518068448600907b072c42f863b0dee20f264ec9a119330ad44b9491992320ad448e4c8f81e605da438c8710cf531fe43886c8928b49744a24c51a58a19ea572c177110e1b22559c7290a4d2abe3c18520955b45ec290494f8b9e183a49ecaad127a253c16382b312d9253e4ab82bb129d24f6556893b127a0ad44a04aad955a0b2416982bd15c92ab696482cd056e2aba00cc0190c1e)) (q (ReplayFast.packedGroup 6 0x299452e8a63057707345c8425596c603545c4820d16e1078e05d801b0e06078c12a8aa7065a440c1d781d506da299441e8a6284ab25c453082c903aa2ac4196910283c702ec0af8b6301e602ec083864b03c60cb47b98c7f16d9078e05d8179954e006a06ac72901a9047e05d811f17be006a08fc98d02f202ec12a919b02f202ec12a912506da1c0c893801b05722b3c18a8a5b0e4e2d8c08f8b6682f326340f1801b057202ec167870304aa05e45bf91810c12135c2798b7519b2297c5bb81bf070203cc618814b110d078e0bc912906da1c0c05d8255159e0c5400c85f911a6006c15c918109ae325c5b682b90b7a333483786070d0105e62fc80bb00362a6c00d82b916ce0954381801b03be0ecc1b68acf062a0ae40bbcb6302e320f45b640d58396139c08f80f313be33cc147883503321a9c0b840bb803617ac06a81e3017605dc50f8a41059a1edc49241778176078c06a801b059e0b4450e87b7123902ee0bb87b70bd602ec0f1817882ef02ec0f180d50bd6006c5f882cd018a272a05dc0bb02ee466c00d82cf03c603545d5417783c62f3c00d4173a58a19fa05dc0bb1446006c0f182cf05a202ec06a8177134102ee062801b05a20b3c0f180d5011e26844d3892f017606fc1c080f30c7613ac3908883110a20543c3848d02e6114c0a4814b132e267c279924a83c703540f182bb0f6e283a15dc1e30bd628440f1801b05a2246a0f1c98d01aa078c161817705750b0e16187b701aa17ac0f18bd08587078c06a85eb00360aec16582c2841b1c7c10642c3876a0c54894836d111612ac26b82c3131629d463d80830f090b2e3e38aec857717ac5e84225851a0a2c769420d837e03cc31d82bc83c743e400d82d101aa1c0c0f1910f1311078e06a820d0bd6006c168892d03c6451c00d82d10032234c4c785bd131e260c083864b01e618ec7d1420d80360b444c441778e06443a0a1d0872299047e6798199023d035606280d4823f03cc5f740d5931a089406a811f0bd617d400d870b0e06175c394820d0286249450b8a29059a196450f9103075e06840ea836d13b2020c17e884f02ea20dc1fc8a3d103a13542298469121e28e20a1c2250bd6006c570820d0e52089406a811f0bd6006c381910303aa050c4ca89370642043c67989ba828714642f585f504f6050c5cb85a31071050e2f585f502ee050a106c2250bd6006c1068ae0844b0aec00d85eb04f60aec00d82cb04490aee00d8bcf041b17ac00d87c7163d03564c6820d068a0aec2f5898b015a0aec10685190bd617d42d181cd07461ca418a85190bd617d4559883710e62e5c32c808d0cf6155406a42bb80360834056822d062a089616885f5044a11044c0422585a2146414e8946841b02b43e3801b179e17ac0bccae1003505de39485eb0bea0a742eb82c905fa05dc2be8aca82ef1ca429982c905fa024c56588330f821fe4218414395ae0b244d8411f823e00646749145013a1c440a18519096d050e1e083c507b612a208fc5eb0036006408f9145003617ac47a82d11145047e47882d1113d02b62f58b1f0037031400c80ad0286248408f8daf0bce179419d923d03461c4438183af15d6388c0bb830f003648f40ea81a115d60cec38183af0c86096c1c7822b05ea44da00dce230a9e006c12d41778c52193c2a780231695047e0a184b5023e2e040a1411f93ce24840a187cd0c1e16e42f385e5015a006438587030e22072c08f8acf0d22187c0bb86370c52190c55a872309ca459c41a88690d920db44f08de906cd047e3e68315023e24843079197015a24840a185e7044a2b8c0bc820d095a2bea106caf1153a196c106823706021efc9154179828612b4586411f9242050c2f385e5015a0064381871102f22b3c348811f0c5205da0bcc0ad02860cc40bc41778576130a0a1c1770966050a15dc2bb0a9e187445e42bb917e0aec45a42fd839a110c293417782ee02b40628dae82f32bd457182bb153905de4c6814303b61c0c8818177224e27bc845892115f20ecc1b6832f062a17a405685d705fa2c14272817885fb2cd45888b55163a143c32c871f128905de0a1892115f2496c0ed8703220602b41d985e90bae292c197831515fe2b8c57b8a9d15e2142439489df038a0e6404d820d0cb220dc419885f0f7a1ea4423886505fa0a841a88af28287279c4c6817702862ebc49041798e3e2b8c57b8af315e20e64287869b0cb2222436141458cf615540a2414382f205dc8cd8143015a36ba0bcc177028605e42f385e5015a00643858703068d187e4658aa28bef2c8c57382c112b50d1e64f8391020e317432589ef1f023dcc4f08899068905e62fb80ad1656289c52a87b3167e258c0bc824d81e607241bf84eb11021f3c3e8877d0f0e23520a2c659021e0e6438f81bf0f761d5c423923705fe0514659414382ee4634062817722520e3c4f7864b18ba041c49083b5062a02b400c824d065a050c4948a59149a071c1a3414399fe34042f2870b0e2206fc30f863f12ce2bbc5a18b170122043c09887790ef61eec3ab881305fe050c0a582e306d62d3c31a826f0102134c22984d7091918fe0df871f057a2bc230fc5e70bca236446483478e3e0af6087865918a109360bb9129071e27bc3258c5d12420db41da8315015a1c2c388834713460af430f81bf0e3e13ac96388d1049a) (ReplayFast.packedGroup 6 0x16045174639852a3c0a319c559009a14ca30fc28705363ec224cc111093108de24f80ea845f08dc11786708c3b3d947b9847f1ed9091e069848113c908c630f82311d0a39f411e8e7e8463187412382311d19187630e8e988c3f187c128823b048a3eaa30fc61f1f4a08fc7de461f849208cc7f1461d846a3a22304c23523a5181601790c68bcb08fc4da45d78bae122c24090348baf40a424190248b8b17147388e7308fe39ea2e2c5c50916120475b45c59d56120c753457d846615f22dec6190c81166e12485328afb012c299453b854a05c2299c02d21da07ea296c87d005e1812266c0390916431a074c63301d1130e01785c1235614b216dc2db13d5125e3fd9256891b0b6c2cd89f8857b0c8415e44759e46402c13f8fca81c7038c23844319f3211fc7c343db881210ea1d3c27f16890dc632b849686b7159c09343558afe2eea1a8c729141a07021a3c63b09ca4852180cf0d016a3a5a17fc77710a90836395820c85eb11a41f942e390d21b0208fc11f15b1058e394865702c503a60748474859726344bf832712350b0e4bf898d063625ea01dc56500750aee0d0852885672d9c1628bd084c30fac02f4255a206068c188424d8c0e1e62107c70b0e22336a04dc09b0541083638f8bf283c71cbc1d341c78e560e9a0d5c49f07ed05e62bf83f2823f047c5d64177a152096a08fca7506e22e82056c7190e161c5c381811e803f007c06280ad018a007c0bc4175801e004405540e581ca0d6c17641718b6209ba05dc3f7095e0fca00fc01b0176031400f82cd059e262a00fc01b0e06007c8d280c51726006c05d8703003e46940628ae0823f458411540bb803e12cc8d985eb0e06007c8d2801b018a023405d85e900321c4408f878b04ba425425780411845047e05d85e70bd6006412d825d022b08ac06ac00f212902ee19983150bd61c0c8d2801b01aa045405d40d58e06469406a4115823e0b340e78114823f25b45bf8b6f05762dd208ac97912d62e444b840bb92e60b34555401f818a02ec00f801b056e246a05dc0bb003e27f2011c919056e0b344ff401f8176007c08a80231319045606a801b0446023408a896d12f20c9c1be811f12e62ebc495824d12e1047e193883d12e1045600d8223011a0b345bf871f022a2de45d78a5f0702020c30785b916fe33645ba80f309d62b9208ac01b011a0b345bf871f044617a45b981c705fa20fc3e98cca803f02ec00d801f022a047c1668b5e823f045405d8968822b007c06a40ef8ba22a2206ac01b056a0adc4bf408d811a25dc1668b7c811b0adc15a89a4803f26348c6801e8047007c08f80bb0036006401182b7145a0ed40b8831522520db4255888b09ae183c4c7889f114625ec4c289830b721c7c56288cf0c76220c3644023803e047c05d8b69175e02ec00f83b5003605c418a8b6d16ba296c1068b62803f031400d8115056e262401185e9003e449c35a801b022a0adc05d85d70a12072c39480ef02ea0e1449685c501aa02320bad12700360adc4968703075e0c540778729039614242f486b500360adc2eb80d502ea023644e88a1130225f44bd82610292043c04641758e060ecc0d085e90bca0e64385836922b626044bd826f010243ec04d810f09aa05144c340ef8bd2449c00d82b70566006438185d70e2203bc0b89103075e068c1b6830f06222604496897d05c6082c04d826102920a843d5835482e30cb455340ef8bca1c2c3818385075e133419688970355008e00f801b023e02ec0118bd10e062b3c18a912714ea03545e1408d8cb20e6404d87b90f5a21dc42582a1011a19ec34e86a1041e155429d401f822a007c062801b056e262200fc01f022a02ec062801b056e1c0c0778171062a2a9c196898f03960adc4bd8b91130505c688183af03aa0e3a077c2b70e06422c4964023945a006a00fc15f0e52006c08a82b3023e02ec00c870302e2077c56783b3062a0e3c06a80ef0bd205d400f861700462f120a2c4dd029641da011c15f071e0d3400d80d50bae072c39484e922ce20dc43988330a122e3c47588ed17661964046809b0289007e38585e90046179400f8ac480470e640f881f311c223dc0bb88e6803f0e6400f802311f2238c474826f05e205de274810f01361e241b54175865a2aea077c15f0e06077c1d9838f069a0db456783150e52072c28483990bae23cc4778bd7158613a4463916712b22e5c41b883301de196408787bd10e6211c33d923705fe1a5434b8639194905c60af801b056e047c05d80190e061c445168175062a17141d789d5154e228c1c78171158905d62f487290396142400d82b70032175c4c78aa7113e228c4c0889d114213a4562809b22ce185c41b883310e61f14922897d02e225ec32c8145011905c63818711065a0ba488181a3061d045605d8b6702e2449c05d8a5b023e02ec08a817506422d720bac0bb04a9045600d8703022a2b3c18a81e2822b1ca400d80190e161c0c2eb871116d217942f485e704aa0c5488183af12d22d840d081a306da020c427830f02ea0fe408a84d516c905c605d8b67017605c438181df07660db4567831502ed095600d81e381aa2d8a0b8c11f017605c418a83210e060ebc88181d50346006c00c8a2d16ba1c444ea830f11be236c1c741718176006c38181e304aa2d8c161916b06da05c45b342c39256))))) (q (q (q (ReplayFast.packedGroup 6 0x143428483c90fae1d2440583df11b637d471a849f03c223ac20d41e18a16143460a4003917622642aa850f0a16078420e844f0f5e13b422583df0fce1d243f987d7079a000c01a8403196913b644c855508fe2034287850907ae127c27685f9089220043ec83cd101321f401a8c4689db22642aa847f101a202444c848b04e613b467385d501c213e4238480d997e1544700444f9176078422787af995236ec45f87f11002203462f444f913215543d783c8889732bc2a88ddc83c322ec44c85550a1e14240f0844b118e0f22225c89911760784287850d1952113c6db8c5f101a1ffc40588db1b86127c47688e283c3105c4658dc708f6370c2448ce101c232a4287850d0a1202e422587ff0e920f7c6db849f22ba11c42a48409135630140f080c300ae0fca465c555090a330c01a83cd0fb2200446c48bb9176105446587ff0e921f8c46788bf11d1233e28688cf18d5232e46587f10fca23a440683f507be3192474c50d188e49bc1fa8cae91b3330c4068c769197232c40688bf18d5232e28785091196311a467d26f07ea3772406c50f0a122032464c82f09dd22ee287850919060fd46fa88cf07bd213640187e6901b02dc22548098aaa143c28488c90a1e142c2848003080622ec3f848058fca0f7a3d7c50f0a12231a2a8c035117e1fbc1e644ed891611fc2a685ab1c0237748ae8ce6889f0f7c3f388030a1e142430380b9089d10062fe850f0a121124404879d0df909ce1e9840109da154413984171b7509ce2b58d1704e637322a8c4ed1952373428785091ba617f4224880710a6200442c8293250a14bc42e8c5e880313b46e684ed1132371c287850b0a1a14242008dc30c3211ec22f88bb101910066e387af08021504287850d0aa20f7c6db849f11da11ba2a8c5410aa2374c654850b0a121fa441784ef02d6201467044018a82371c2a88dd30ad6345c6dd82738a1e142c284860708921ffc40387e310a6100429782728f5f15046e385511ba615ac68b848919c245746db85790f5d20162a0915d1b6e15e42b58d170f5f0f7c3a4884d04e5154628785090bfa11dc2248dc30ffe20143a4882f07be23646db848922ba3382276c8990a82154427687af11d223cc01c88f5090a0f243eb88ef1016236a47ac5410aa238fc67888a10ffe20043a487d907be0f246f5847f22ba38b2479c8e90a82154446f83cd11df1f5c3ec874910020f7c4508e3f1c6a37d4242849f08de106e287850d083623b62048bf89143143c28488a091d315ac2a8850f0a12231c63783c9090a34c23d7c4ed113215042a8850f0a121ebc474803511be0f343eb87d90e921f8c40083df117e11242fe88ef0ad634b468e88ed1a4523be71a8df51c1a23b6265849f08dd23a644c84ed0f5e23a2475c4f3182d23a62a085510a1e1424649856b199e17f422487ff10021d243ec83df21720f2423f88e88f5f13b430387ae917f143c28588be89db13b444c48e9997e32348ae8cae89db154463e88e91c76121405f84ec91d3154401788df1c621504473912119ea122c47148e78a1e142c2658e0910fa1f5c3f1840300ea3322471c50b0a1a1424470cc150956306246cc50b0a12236246fc47f079e44ac46dc50b0a1a186422f44ed8a1e142422587cf079111de285850d0c3211ec276847708bd13b628585090d7a11ec27648d58a16143423f861911aa0f4246cc6bd09d92356895845e87c31d241f048d180ce1d8c40448cf8fce200c465c0bf08950f7e287850d07bd23261e688c78fb222ee40088ba917f01d420148bd82d613ba230c50b0a1a034c23048999132392a450c5fd0891226644c8e1111421ffc28785091177181c22448a18a1e142c3f1840300ea334a44cc8a11c9e22646eb850f0a1a142472585fd07ea11246438df90ffe1d2493748b58956300a451c04d07c1228644c84151bad1ebe28785090f5d226644c8c86913b18842334899817e143c284844b10021f642e08e4a912f1ce41d748898af6012c3eb8dd1212e48722b8c0410ae2425224ecc3916061272292c72d0a49221e223844517711a7e0e7869e91030e7c330871a90cb17ac397484b91760a2c13a8f04907f41e411545b386c216ca3edc5eb0f3e1f6c156483d8c5a0bba40bc5410cd9205631d898c8c5718bc315871a8ff71d048be47db814209c23d7cc6f0f9e112216ec7af05b91f3e40187da8c4b1894311871a8f9b1aac1b546c18d32137c36047c586ce03ac35986af08dd1f0628a85130a2e2ed45db845517651efe32f865d0a9d1ef632b867e866f0cdc8ce47bb8e7e184a17fc2ff01f91ee60888c3a80db1cb403647b787ce48a2036c1cd088e149a035c6e303150006036800100d51ece2d583c28f5b160c38d4151820604041d0905d037605448e147ab8ace4aec2ea479993a20b345ab4789965a023c5fa47878a7a151c2ea478595e6318c58247818b5217523bcc70b0dfe18323abc009009d1cbe39d86128e432f0c5d282d913051a8e02685ff0aa6093c60e46a1890e120479f469d89ce136453e46978aae21d22c0c5b10b010836394820c8d2b1aa461241d38cd6074a340c66b17b5187e2c389d2881b1ac42064387870e488203bc1eb00ed11d623a82858c3e0a6c14282971db1187e30f8edd05023bea30fc2990c3d19c6276863f905a1f6a13fc27f200d138e2b284e28b03) (q (ReplayFast.packedGroup 6 0x30ba1bcc379176123e678e904702d63de2475c65b11d523d639d869091e71c2c37448ef8e46459a46cc02f11b1126e22a849b0332448a476c65911d91b1636291131fdd23b619089f086e71a6c0e7837288b73c9c22d8f3491d711544874753a14232b222dc47f1e790f661ec845b0ea523a639c91a491cf072c5c248e38aae20c42bc910091bf1ce456748a786522632078c02b0aaa03c2171c2e31069228634c87250d850d8e0a9836288cf1434285846686570e5c1c9832a840f229c45041f9805a157c10381f891b71cf41d748d9940e01a2467c6910e121b9a465c38311952036179880c903f075491e480d83b60cbc08d880d061d0f0639c8385103e456a1dfc3bf07820fda465d07b22d5231e1988661061e068c882462f8c5e11ba45dc657064e49041dd867a916b423c90748a983a2304a453c37f14d122869418a6886e70dcc1a348998a6e062a368c6d90da21c6a43cc56710111f3e3e7844c8d8b0dcc362486b8b4e16a438d410f821e0c84915448d85620ab40d2848d0d291a8e35183b285a72bd44a882d31539218e2b3861c90bb141416d485985464794089481386f624e2406c701220520268a2854f0b5a0aba403c9a512960b1c4b2480398f628423ffc96314562d423e9c5b307561c6a3d7c60f12111e665cb8a1106322eb23c4c01d0211190e32186450a9d1da60d282ae811f1e243cc808f15491d9e39c8cb88df7408c05c8f0a8deb1cec0ad46b385621e7c00c88d28d2b16b434a46b18ac23d52356c1b305611a8e0d282b0800b155c00244018aae02e4200434f8e021c443094265869e32041324695822609b403d82b08cd71d0400f86128267044409987b88c9f17a40bc4647813a0ac231fc815174903a626580e888d340f42348f16874f00a41d34637842a0ac219bc661066d0e7619c9252835f2e8c5d8836f160901ae1ce81a7035e0e6c1c5806b07191876313864e8c23121440845d78996498228ec51523b913de2b5825c89eb048433590bf062608541a544ed8aca2042247d167091e204c41a44c18e820eba246c3850765016604e8863055e06ec2f9805888d30a1c80142638e7a098a120c55f0481112e2eb861c886f03a465344359e8a19d47a442db883a1ecc212419d833a0b6a20dc55d0aae158483a44018a3a0222120c0330532112a0cec3a30919032663c82411a6601940158401033a013c0228e1b0e2e06e438281a90a26145c30980c90c0e093c05f89b1114e22a403389c70eb21d8c3a387e110aa0ff42e0885d083638121d3c0b50d4509061208c7884e747f443e4241998a00cc1398241016a0e9c7028075010e10043b343a7a54a35c41d385650abe106e6e484151c81100628a8517009601344914273851633120f1c47f102221ac2de419d81a603446c3924f1c5d065e3918a50831b208c40d415b958a184a001c50f000609cc285815b0a1a22d2001c15b04e6000c31b86fb0a1e065c0ce86f50a1a13cc44584ab096212cc5fc8be118122894193840118a219ec54080ed10f2075c27b8155031a1f4c603836d03c5100e27a810c82b714242878273177105660ad8158880303cc62843f18c7e13ba1e2c73b0e6a191a19ec3e702e5098e198826284e70f14139850b0a1a0cf45e3415d82ba1acc1b3427384e60f1620183c5081247d21e2c4ad0e220f140d984370952000c31381ad0ed2191c2b683f6878b100c1f383da84e714342848bc882b30564012420f835a10d426a40038a1614242008003179905ce21c843b0e2206cc254400382e6000c44c83f1041e106c21c843b0e1606b426a420f87e205cc107843902e60fc4107844f09f209ca107c20f000622641fa8dcd18fa158424288e71c7509ce1f8820f080209cc44c850d0a122f241e28469095a0f74489863b1229113e21c843b0e16480a225cdb5219d11260ae91a687e31004284850f1771083e200817304e61124287850b0a122ff44828c19120e0f9c1f8820f08d20f72224c4010a1a142460b4401896212ac285850d178e12ac0b9889905760cf4287850d08910aee39b84f505761a521f8c4392146127c1f881ad09aa078635686b10a9d05ce287850d0a120784204844b180a05cc2588c0882e710040018e3b03c21024286844b0a1e1424602888b17c222645fc850d0a12143c602863b0912302c0ee8a25064e05ca225c1e10812143c28484ab17710786200840303c105ce37d8197033a1bd40b941e18a1a142c2848c2711162fa40018899089630a40f0850b0a12143461386fb033a1bd431d8c2b03ba140451a8a9101e60c9c260867e8897142c284850d0962309a200c8990a16143428484010896309c27e8c15185618ec2588c288897143c286850909e61024602444997f2302431d8c0a88370fd463e8dcd1c6200bc2b088de88031004201c50b0a1212ac5e644018a1e1424279840917710f2639a86108007100444c8003079232a4200889900060f242fe85550a1e14242248801100e21644298c5f10ba14bc68a440187ea226400183c90bfa143c2848401080636da200c0030bfa143c28484490ffe1d241ef8c65080215c468e440387be1f9c40184488793155445088010fb2202488e40039132155445d80031ba60f24242848b08fe38fc67d8e350806127c6fa83df0e921f5c1e68035199d100e07084710996107a1e4c5551ba6) (ReplayFast.packedGroup 6 0x8ce016804b046601a2304c9030e95163e2ab887a8a97014465143118ade1c4c0da83110c520bc4009909485030a0463444dd8bfe3752263c0d3007228ec07e4445888a2bf225ec5110a2e168a222caff09b62c1219bca8b0a22145c4438be512a108ee30c861b1a5e493c68541b1888a2ff207ac20b0caa08fc62740c78362031c263823b08fa03d4442807300ca00fc083810b003a1d5c1058713036a15b401f83370626144c28b84bd07ea12d412c82310c9a15341e184dd0a960be46cc8d9d0852365a2a5cd7f1b0610a46be44dd8a2a144c56384551591131e11d847908fa031c0da871319c612f46ca8c61009e1d5c032823f04160c4412c90851af60be455b423b818e45242638dc5090e33bc25e8d9f18ea013c3ab823b0b81131e0639149098e03d444284dd0e2e14441fa8c75009e47b40328e171bce34bc2c7831889bb031c07a914918ea385c66081b90a2206a4289816b016e030c49a84d91265031e26384d70e1a1c1428a85130a2e1b942a587b3082a007423880c709ba38e423c8dd889bb11ec46140c78e0a1c3426b84c70dca17440dc81a90a26137459d8c1b05a2031c4db44dd81ea1c1438684d7098e1b942e885170c1206e428881a909ba2ff459e8755037214440d48cbd010619f2304c1b903522a3452782d1018e24c2263c0f50c12131c3d346098a22144c482860909b2137c54c46098a2614444828a9709ca2a522a5c0f50362152c304889f110b221427089288c13384c23d86089253144428985171506139c606489f8852227c23d84791bf60fd46ec46099c06450c304489f913e121430491431bce0fd46e2489f9c721d3c6fd48858a22144c28b8a8509b22a0a2a5c54b1c2e450c7158609891201ca2a5c47b1c5506c607a85110a262f045df84dd14d903d626b81b1035203d40c544c78a222f04289823589b62efa01bc0370c11041630b86190c36458c6c240f58a9619cc082914301da014411a8885098e03d2442c5130a2e2fec0dc81a9197a030c22189b6846b450c076805119823254027851309b211ec66a8757097a082c11a8259157d041628881051781131e028888509ae01442638415196d04168a1810501da152c2888513113e19cc0288cc108f6335436f80f51799227e288889f17a5230e2428dc4913f1444289888389be2f322a5c54b0a222bfa2a5caf90a26136457e44b9936e13944e4410589ae06a40d8818e81eb12e408292a501ea34ec1438d08820b041414c88828973334464a8cc1050212e42a5488589723302441cd25097234ba263c1a90362062c26387cb81da01423a9c11111cd01c6025804d00e1126e44287cb1106207424d45b58b92173c2a74445888611146104337a43e037c84283370211094693782510ea5118e069848108c5163e222858e8a6b227c46182b705ad016e02d853484df02042da826e9247074419181889243029c012443f84861564016804d017e2a8421f4847a09a0f8a232c0d308c9178e35486e68137178c04d47ad8d32136c423883311dd1bd638887030d21165e01f92688b2b165c29585948aff15fc3d6418d831a23aa1dfc3bf0de920261df880890f30efc43c4643877e190a0f0c3bf03c105661df815882b70efc0ad491d877e479a3dfc3bf0f7d05461df815087bb0efc1ee4577877e15da48cc3bf238524561df914492270efc83848fd877e2b1247dc3bf15a123de1df89dc83270efc0c946a5877e1a9208ec3bf0239045e1df8116804b0efc012454f877e153a478c8f104ea471a478cfb304f23b92392c7251fbd2226088873122711c96145828d1e911b1639d90aa8a3f1c9436242078746081a11dc23b11110296052851e91cb17ac31b46118ac21842001c00319d523760018dbe9163000c63848ad8006387a455c0031c3122960018d80912b000c6cd4843800635b23dec0031a511dfe0018cba8de3000c7124639800637f2319c0031c2911d60018e2886eb000c6f1436f877e0a7416b905c82c30e4c0b04363839633b21a9c1bf0efd0c66124863284c3029c130428586320d4a0f9d12f108507b646186f103e607b41b185031bd249520f9c1f3050a0dbc461428586ea23920f9c1f303e20d8c5f688a5050a23ec16082d6850b0a148ec81ec86eb0d8c89381ec850b0b5c44f82c511e107b60f688c304ee09d448941ed918607cc0f8836317da07b414287bd11f50a160f981f106c62fb416b88dd056e22920f6c363050a44940f881ed08ea0dd47d8836305ae0ad415c828d11fa17448054475850a0b5c23a82b9116111d616b911f056a22b2142c1f106c60b5c0f682851156225416288b108ea17440f681f10c723ed223ac36303da07c42e8847491570dd437847bd856a0b5a1b1c3630de2230a1b1c8f7118622ac0f981f106fa0e043de83631159244e16b81ed03de07c47d8829f1f4d23fe0018daa915722ac46ed11f118623c415c82d6915723dc455889f058a0b5a455c8f123b222ac46183810de122de0ea91e285af0b5c45b81ef03da095a16bc8dd03de07c485982d6919b1f341c542d791ba33a447882d7113d1ef646688ff06ee23ea0c6c18d029909fe13f8f1c8de307b40f886c70d933b7413c8fb08d8f09d41458efa8d131b2437886c687771ef41dd87b88d071a0c344871a921f15ec2ac82350b25241e5e084471305241627084eb09ce))) (q (q (ReplayFast.packedGroup 6 0x9b40628e5d127a242421f825705f23c6c309929f0dfe369a17dc0c505f50c6633a8f248623014c11542fb84ba0a0217cc1ed0e16006447e8cf701590aa61d2829792fe0adc5af4281927a1304447426b923a0112122ca7d0d3a115412084b514fd09062918b0306e108fe2b6861c847b260c48d80f3125908ee89e92b08473255c4a9831b12c908ce0ac84d084270b341688bac83f701cc17841f7954e29220f5c12d049614b20f4c4970ed5079e0d291a883c717841b241bb867623d4575865f0cba16d492c41b9944216b420f41b58916209c89685ae835306a40da8f9b090a3e120dac47908f63e2a0d4c4311f3905462f490a3087a33720a0c0c900fe0112099c66112e9016e0ea815307060622004c00900b50416004857e81ff002434140fd801220f207bc00910b103d6004886a81c7002445440d780121b42064c0090fa5031e0048d3480b3002402c40c38012038a060c00902a102ce004862a812f00243124095801220fa045c00911010226004858a80e7002431640718012304a034c0090551019600488fa80a700248b040518012427a027c0090e35011600481ba806f03cc15e403188520134468844c805b14bc202400b86fe1a7a004c009005a002c18a916518921f2c50c4009805a002406380c90cde00dc018821301da013c3ab80b30c7a316c2ac890f190a215414b81f6806f002c18a87050e261a42016c00b00120914271802d1b820024005824509c600b401b8dd90ac6011405b8caa808b14cc2be804d0a6100b601b80090016031c064841908260fd407f80950012002c122802d0ac607ec3cd876124a20194960842b0d7637941208dde806f00240058245005a013c04b8052806306a40da800b062a05040049165009e1d5c039866f008a00da004c009189e002c18a80c7019206e40da81a90a2e00c4076812d028201441fa84131a3e32540618d25123e34aa028c0d7009d00c600480511929002e004800b0062346402783f51a3e32546278655074e34ea018c00900163254627803100d219bc34680511a7a08ec245860480d300240058031009e10b466b83c70a2214546b080d6801703f406080fd005a00c4005804f00e60114124813d01ea4592005c0fd001619546558dc1016e013c2ac80708017002c6558cd107ea013c6588cbd04921bf48e887d48017002c6ea83f5009e37dc0348e26801700b42888515219e0a643cd87750eda04140af80890116002c07b812500c612dc337804f008a474a082d0cf0f2a1d3406380c90a22144c0828413009e141402282490d6a1d748c7859d1bfd041606380c90a22144c49390cf0f2e216c2af8281231e358c2ce92a51b7903f606380c9189203f4630841318da1954642824118e503f61358c4901fa13b43f0879d0516324207ec48b090232248a48c7481eb19bc8e940d79a32155c1238d2f2292493c69e86b11a150306261804e80e300246308d1900e2166a05ec7950e9a341a059c009009e03d43ab40959c56384c66a82411ca100c62a58c590012343404a8d9501da013c01880b2812b0fd40278d971b3a328c034c0b7063101960168c4c80a7013c3ab82330df90026339800900a602ca004c04f00a601943398031018e03248a4871703721c140d480bd0012367c6ca841919463674061860b072a36a2004c1a9036a014c339814100ca02f48a481b9025a002466080c324ce385a004c009047e01940968071005601a43ac90970f1a0be43af87730416031c06485110a26034c07b809502be154c28286dd0622363204ac0d3077a04b4004823f00e200ac0f38045018e032438285110352144c03487590ebe1d8c84b87470ee61f0c42a878d0976025407b832b0b260bec18d815f028e19dc28290770dc20ec450e40bd80a601943398031018e03240dc81a918c210645f580c318e603f46424031835206d40a08009008a452428885150072155c05e8c5918ea08f42408031096d02f601c81a9036a050402285110a2a01c411f84b70cde452c42987610fbe01a43a5812d0902367a029c053229202f4116806504a6035c060804f0aae00e41db81e7008a06e438b82b10a2a144c0828c7509021f045df8bbd16c6116414f8c55254a31b41fd9101079d04162ab8039008a2442029c0bd045a019412980d70182013c2ab8039008a244411683151912122c0298c890aae166430d8f5506ae1332029c61901a6155c01c804504720f3c02989e5099a1f5c3f0880b0eee118c85b81bf026503062b880c081fb17f425e40c1817a06e438b825305621c140d480c11b82184c19b40bd817a465c75c8c611956013c38b81b90e0a06a4060860d09ba02d44c540bd876e465c032804f0cfa321462480fd18da4a9405e8c55191207a4143859f020a186430440fd8aae00e406380c90a22144c2ce810501a612042c787e10eee03f40af81690a0a316c35a86e103c63222082c3b718ea16648a4924f0e9e07ac644810518ce122c471467da32e19f48cb870d19a201940dc81a9017a394424587c88e1b013c02289010b8102f6289851724be02f4008854d078519f61e3841e8cab031c20c80c88c13154c022884110ae4a1211cc2390c11166628a851318ae446463a405380a6079c06980450772144c28b883111c61f5c481859910161d1c232806f07fe0f0c6364233a1d608ca018c66f0061) (ReplayFast.packedGroup 6 0xa4c7f640399ebe4024802857b007104b614081f6811f3f8413c8ef0810b17cc04240839d2609e472e40498c0e0be2011c023009203140188083028608041018011007a14fc138805b129e141a041c031232e008e02480c50062094c8a780230f5e00c41298023084e050c024914f018a08541528083124610fc92c8a12810700c4011821504a601248a780c523ae47544a78427010610fc25a808e8047071c018856b0092094c8a780c5025a430c84a8279051e004491183c105c2248c01141c78062094c0248219038e1744024803104a6086410a8217038e17ac0f6856b02e220242a6913f053a453c0af88650c2615c486190950322004420b864b0226054483d843121f612541478226850302e405a8e9e844f3b147858f0f0896131a0e3c1ed006205c404282af048a140c861819082e306b40d290c30311012606280310092071c4478281127a465c0a1886d044e005c0b841c7809203140e387fb163d09162b5851a838f012406285070c1e00c48cb8049806215c40248143038e09bc20f41c78062094c0248427018a08540e384c124a60ebc39e827a838f01240a182a5042a00c41298427018a071c3078083884e00c421f808305263a8c05a84b50585020e2b8808323ae15bc25a87210c9a189c56640838632020a0e3c45921d2496439a864b011f10d44c64083896a023a024c03104a6082c0db856b212a003c00980490982225c1d683af11a6146c2ea87810f0e06840d181a50e0215341b482af05e642a2024c0310ad6425400890c30ae2094c062804924460f041548082825b031401890c30ad64254008922304a60f04154820b036e3974763812d004612d400f808d06321934146864a810710b413c8f211cba3c647638497085501260e380490bd6085410c829d006215ac84a800f0ae2094c062849510ca0fdc30984310586284c1eb873f0f6e462c1668bab039a125c0418a79048a29ea24bce5d03ef02fc78e41c7809200c42b590950026003c861857104a6031414785eb042a08642e888650c2607dc39f8a13074a10c4257843d2316192c0e3841708e206a45d586a10d3a3ca2024c29d006215c41298049092a01240f682190062094c0428215218615ac062820b036e10fc0f384b5055e202404782c30a360a3418c82cd010629aa24acf091d2a407c6c98d912032011c80d4049842a086401890c30ae2094c062804908b310fc25a82130585012614781ed010a00c42b583c11e26396c7858ec5054616b428d855710fa202402486b50fba185c78b886109161902228c1c3059a0adc5bf838114bd07de1478f0d1732070e0fb81c2886b0a441478434884f109c148828f1e290c6618c8f20889b0fdc25681f287830f0413b828f1df110fe5e7879888630fdc05d9061095a284a216d007200a3a4c8048f5f017e10ae2ab81ea884f3c24149902087833c2413c8ffa85c33a4c0968f5e844f094c1138d690a7a489a15ec7330dcd0ad638486ff0d21071e0e3837d06f62a3a144c587078107de1be8812838f2f9c1c08a78838724bc1c089a6833f241c5e14165893e4182042c7110e06006400f85a711a6190c348403980720be2018c0c5006101261d0804880630a24018828f1dca395405f8ee90c0e270c0b283f5010a3b7c1118ed682cb39547728ee91dc20fdc20a8ee308523484426844c810b0a2415a81f700620a3c7728e55017e3ba4127860707ea3b7c04284270f9e1702042d0610b0e01741528ee5078e02ec25584ad093e3b9c04291ef238a059461a825c82cb25341be8940810b26ec4e58949124a26cc23f8481042a072c39482bd132901262b38879051a1752018c28903ee3b744e18e8100923f0401480b51f92093c7e38607082a3f1401883f51f8501267408fc9053a34446878fc7008f155c01480b5049e181c43a852d142a1f843ec80070092011c3b787b50e9a200404282e10b2a11440e18327038e2b643e88165033d10163a09168879f088c16885e48783017483080bb093e192c31a82e920fe2112002c60700090b3e55c82cf15850e5684783f68657045c07142fb8baa12542a787390a390a3636a809685171ce4325428985120a2c790828d1e323974144828b1e3a10fc1fa8f1a851b16247904211809600bc03387590ec6425c3f082110a5621f20fbc28d03ee270a17cc55713ad07de06281f6856b1b2413b828f1db1088e025857b049e00bc2ab832a83ef088c12b81f68447088c1478277051a3b64911801705f20bec15a888f07820cb429e822a85f324f44848223051e09dc14682fb04ae0ad676c92230b5a005c00e807f04da0be430986ff1bc20d9a111c223056a0bec8e2801f06762a9a15ac223051a3b7413c8fb10b5a09b4911807f00f624f414682791f6209bc17d8fc701720ad412b929f1122369a15ac28d1f8e3f147e1843b0852266415a896e84470a3476e82791f6216b41369223003a005c17d8223111e0e5419687870456095a1e0c5ad04da488c00e888f0a360e5619d832d003e0dc61cd873903f60f02195c6ef0b220adc550428d86560bec146832d05160a2478e8f2104ae397494f843f1e350a36195828b051a0a243638f231e3a3c84911801700f643dc4478e5d238a10fc00f85e90bce3c6c1abc4ad07e50cde181929e86570a2c146828905f61b1c7918f1d1e42488c2d6801700fe)) (q (ReplayFast.packedGroup 6 0x1efc0278361071906d60238865008e183c02380fb000a0e341ac82690386096c10a820b0722057c2b8836d0ad6430c84a80c5004e192c50981db17321bec80a9033036a3daa0edc97f131a25ec142891a8387094c1a2879f05f206cc2b583130e0243a207dc0470bd6471407d40fd931a2e3c61e8bc081f7011c8f7800504ae085c12e8215008e21941a2821907220e3411183d504250346905906081132b6403bc4b909b2136c4df404781fa03ec0238089144603443e38291103e449c12d82170386192c00f82af03ce01da0e1c01f055e028414e82d723ae2464126827b08d103460448a23181d022602380fb01fa0a7416b800501121f1c148825b0432070c91e81a1034a0abc00c86f5122a034489b838e8387070c002801f055e06b40d291030dfe1ce41c7836b03b6079c01e84be83b748b416841c3a30a1c0c5674089808e00141c8808904b608640689185181d045e89b919f0411034614e82d7003e17bc32186f4811300141c8838b0d5603f42b88047225e03ec14e82d704a60ab41558703003e17cc2f780a10c861b9427c8539083d011e07e8237008e00141c1915101f615c420f407784f609345ee404783ee096c15280fd046e07dc3e380fb0742001487c804723ae15bc84a80110b6603fc168828b2349011e07e823721f215c407d829d000a0db403b82930112034417381c3062e39e47c48cf919f6011c7ca40d1852603f40fb8571046e1f1c07d82d1234a1ce41268bdd20ca3afc7d1841b016a07aa03bc0fd046e43e42b880fb045a01dc33782e70386041c76a8ed11da6394c764855b0bfe278a03bc08901fa08dc87c82a3043207dc1da85710f8e03ec14e82d7000a0b4409291a503b61ce4257838f049a0d341ac8269022e3cbc7a48f471e0e3b540ff83b7083617fc068854f178629d45e58bd1131a2f5c1238617090e071412085bb0af201da168c27b03860b42044c0fd046e0a8c1d0803d020e076c04442e1a2a2108a0fbc2370676007c07e82530c8e0ce407d82fb052615c408381c305c20c5c73c81f71f110bee07e80fb046e094c19d8339003e191c083857103860bec1704319935211044dc43179da20a4c7cf42fb9ca63b240fb8ed085f30a7416b8317044a007c356831285c33b0c1498f5885a33b141498f70857348a495140fb846e03f42b5829d05ae0014062909500220ae407d86db052202143b491028523094c19d801f055903ee002856b212a004415c87c72186234c2ea82ad055e153407d81a503ce48f413d8649049a0a4215cc245070a044a154cf0b04f23ff2148cf1704f2400a147cec504f23d72112c6690cca153a08bc29d05ae0e84133835f022e011207ec25d046e0cec06280fd044a449c325824d0e49089607e823706720314112428183c2056426942258386041c1128ec105263d4213bc6850d16013a111c29d05ae0a8c133832a84231a5415641418b5a153a07ec14104ba031407e833b181d03f60628257042a086412e83a1000a007c13b86d30db61b8c11182af181e0ce41c2912701fa041c10842238ad20a7416b83a10b5a0a8c03f854f0a3a088c09d888b096d09de2b4851b04ed08460d981ad04220f54075836e84ef1eac126884a8283097411b833b018a095c10a821902810936126898305a22f0a0a0c01f000a0eac14e82d707420fdc0a082a3221a23c425584a501ea013c17d86d30ace212c0cf824d902a2f5c168898e82830fdc1d082af0282418421e920b01020e1406488170a3505061fb83a9011e12940a04237818a303a111c3a1055e031c03fc35f00fe044a109c3a10176050c09f81390152482c1af804484230a7416b83a10db6172c2e980b30a9d08060d681b306de08dc88641c7849a30f20e1c23d05a2200a0b8c6d30db6013a0a1d12f089a02ec1a2413b818e0d14096c6870d1e013a041c24f05f100e603d80aa80631efc3484023826e04ec02240058062001475c82030ad600e2002c005004600c42b880390ad6430c84a8191002204b49118082825b05c428186b2811f129c1fb404987ee127c25b4005800a008c12d80310ae2008c196833b003e00e402480838422023c041822304f240240fb9004809315ac84a801300221a5491183710d461d0412240398046080402481c704460a4c82781f720850016062822d0046096c01c80050f5d012675182931cb9001601885710072183c0118143241e0a7420f84252546481c27c84cb0e4201240e3812d159a00a400240498426070a01cc0310ae215ac86190950022009c02492230071088e79081f71e31084613b828f1dde3c0472c81f71df900e648485f900461744228808f025a0a7c01c4049806215ac2b8802303da012447b82ad0a92113400f4049806215ac84a829d004e15c40118049025b088c002812d0421089e1408f1c8423012c10880670d6e4102002cea11d3a001474f422391fe35147458ef11fd23fac0238fe6809300c42b59095004e15c4011828f044617440e18227009202fc79c81f71e4d089e77980bf1cad088e14780310ad642540088113004e15c401182450d56084c1d0829d07ee088c34686dd0daa007c20e8105051a2882111c223044e01267328e5f1cc215ec024422784223cbc7938f2b0aaa181c37742239de6395c3878ef484030a441478e671e8a3bdc79681f7879e0ae411141c79de2) (ReplayFast.packedGroup 6 0x1eaa032c39f00c905a68238f3702d23e42149c8b5245101fe2a3853f00fd0a460ae83c2851f15042ea428b922a0ac2144c61f0b0e07ca123c5590486091a0dfcb3d12b6110c5984037837e00da142c4df09350a06134880881830744060427b8e5622ea114c035045109e613488f684eb001416f41d98c62076202cc72700b1046613985b4814b04640524273818a14d2134cce90a69014e1058052849b00bc13940c9873603220abc1570f89091e00282dc82c30c9c0b042418e520d8a11bc005194108a600284008443001457c421f8e8243ca106c20d0e462fda109c47d0426417a107c3791739080e94f825682873fc40a18ff7035107fe64f898c83ef07dc02741b7960a06dc57a41eb800a2a720ecc35d05dd06ee57f898d1286279a00dc005003506e639d80050036184a0dbc37f149506d639a91ed0ba21c2c3754131961a04c20cac111039633cc07986f315b905e62458483207d056e466839080a706dc029415187da0fbc140413394d60df453b41178e46446a08ac73b069e0efc2b38690813b2634194832514090236012815908da0432044c4d9152d00064288000810b09a41ac8225062501fe2a681b880e707543c9406b8e4e19fa02cc7290e3e30ca023c0f50ba9005e2e985cb04490016039860f000a005c0628aa6800b01cc00280c50a6a005c2e7874102b6184c2a4801f067606ec02c8629118d001603985d1000a0e3400b80890ad642540089223001e15c4062853500e6011c12d889107ee078c2c3907d0b69011e0448253000a0e341c880170ad6425400892230026003c861806b0ae216e4062853500e617245d7889107ee078c042801f06b6184c380807f0f16011c2a783ed096d01fe17890fb0a9201fa042c72f0bd2048a03fc073002e03140028391175e01fc1fb8891062a0e340a9836d003e02341a2813b041a12bc04e80bb041e135c04281eb056e08245ba408984ba0c54062853500e6005c00285d107220e344488baf00fe022420a8419032a021414b409d827e04f40c54089912217242e8825d04ae0fdc2c38337253e16d40f1833506120a241378150810b00141b682cd011101fe55582cd193101ce06280171801016612e825b0ad60452013c73d0265006612b929f07ed005e00b87fb004e005c87c8b1e802f02142f5872f010a183c00b8085227e06cc0d28019216617ac10f829d05ae00140398059071a0e44060915f0606045a039c5eb053a0b5c1d085c70e6a17343698065844a013a02cc027010a005c89f81b3003242cc110829d05ae00141a5838d00b21c241ae830e80b316d4023c38d05d2078a00cc019008e0b9c00f91c5004e006400b8059163d011e01380170032016414e82d70a0e42cc89f8055045214f42a483bf000a009c00c801700b2141c89f90b300aa08a429e82030b0a15241d0860100ca009c0028017003201640238507216644fc02a82290bd61eec2a4853d035a0db41ca8eb9083210544788613078a01cc37f884b100e134c31d81b503fd01661d081d900b1006600c87fb004e005c00c8b1f0742077c02ccde900b1006600b8027053a0b5c00c8507216644fc02a82290a7a15241df8017004e006428390b3211e0d2418e807f1889019636980648033005c013829d05ae001404e91850e221c0c00c801f122a05e44d6838a82f337a489b83410d21005e013823702f2005c12082a710da2c7a120c241004e08dc3cf8b1e8247048c1fb424182f2005c01382a510da2c7c11bd0f902f1011e02382c70592269a0bcc085002e183a091c4ad02f10216013824080ff3ae41fb4017800a08dc36f86d30db601fc2d68027053a0b5c1d085d10ba6091c1c28113002e0074050824d0e22007c042891515520ea417680450c6a128c1738122849b0a7416b83a1009e0ac411285850451091e01382370ba2090659b82ce846f09043fd8236848309040138b1e848343e411bc0050722288c11b82c7059225fa11bc027000a0e4451182371571043e05f810e846f0b3449f422380a608a2023cad3059a2532013c0470bd64714023860f008e009c00285d10719084e24381a8828706a42458ff081f706940d6929680e702e405f8e5504ea3962013c04701f642cc10c913f035a17ac14e82d70742009c39a87cd21d201cc4894027808e183c013804701f644fc859805501420a7416b8005072224640f381a5042a08640d6814303f710640c541179122078a013c04701f642cc10a802704ba21941a24027808e03ec8598215043244fc0d685eb053a0b5c1d0856b2186094c109836b21f6045c2b890950026009c17881fb0c2e1cec50983f708960aa414781f3079612443eb880b08c63ffc13c8f0e842716a4357854e83ef1474333854e83b707340cb41c38892105c92540fb808e1fec02391ef008e03ec30741b583b6266a07dc005008e03ec0e181b50b7215ac861807f0ae20e4484a81d1001e004c013818b082e10f40fb42098b8a02fc05a845a83ff266c04489b883ef011c2f586130e0228cc38e8005072207440c584fb09ae192c14e8a230f760494116836d017615242b98219095e226412d831503d60b345d285c50d723c7a0f5c1eb0112273c4e089cd138a26e440a8657093622820f5c991134e26744d2899f1336196424d921a83b726f418d8992838717ac14e82d70742496439d856b0b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x10c02c42db8ba20b6a169c00505a50bbe0a1822085b70b6c1fb813d095e04e48cb82f305de161c847861f01a20cbc1c8910d01c50bce8cb84050686055c177c22f03d5055e181861f00ba0a24068804302ad0b8e4aa896112ae259c1b9896485b70d2c100c01b238905fe100817e858f15dc24f864e81eb16a417180f484fb2bd430a8afe82eb05d413e83f68457014c11542a787ea10ea148c42717550a2e0258236850724b44c4897f186e263a13fc283079509f60f98018848b2db41608bb0846b47142f5820284471eec255864e81b7042493480da842739bc7be82491e9503e607c837911062f4a0fbc2690515029e05391f083ab0e143b341b18b620a9a0a0c1f10281063e1de83d88257142c3d640f78772211a00ec01d01ed02160f88084810700bc0414089825602241b541838bb2176c420417d839a123a07cc2351781037607c80dd0631044e8c486a9081e044a0bbcb2f11662d620bac3f70b0e095a0b4c41d02770fd421c4121800a2bbc4b382c516b1039e7678f4309063cfa06ec447036101163c381ed050100de4d7803722520c3a01bc0372186011420c83f522e6165c25b81072102420c06e84a9194e063c38487110e2a075409d825c808b00dc0838045224e0c3a02cc1690839011601b8059240e011206bcb05149613a457f4059808a07b401b822d061e0cb4328837f096e039c06b805881cf22dc07382da80b307b4861841709f64484090827d00b1035e4658112808b00dc083804503da00dc861841d0b5612dc1bf8175048a035a0bad15104de10b43db8651052105a68a8808104de492c3d9802507d648a206bc27d04460bbc0ff88b7088901160f68037218608b420b818309f612dc1bf9121008a194406b8121867a090a06bc05904fa044c83d83b114260c5a02ccb0515f220541634045896e0e7c85f80df020e12dc084817d030613ec2168121008a084c0ba403781ae10641fa8415032200dc1c0843902d100de06b8419032212dc20a83f50ae215a429a81ed11a61e0428d828f02ee05b4196898d0486016413e803682ef1d140b68345073e46620b6c57104b9035e29a830f01ae05b42e987390dd21a9425b83ed07ed05b606b830f02da0cb44c680590322001401bc98d160a279c5258af915e2205401b40e787ce0fda06bc30f073614d425b80e70b96174c36c81f701ad039e26b830f02da0cb418a81ed01ce05dc122c005086105de002827f13cd039e0ea80e7079a14dc002820915f105b6187839b112e0ebc1d687010dfe06840d181a502da09720b4c24302d20014525416d83da1e1c2b59095048a0a04007801306d20bcc0bb416982da05a2218cb0112a2111c57f4283817e02e473140db81b612a2063c96116a20b6459440a98152031a13fcc5d086109f6141827d04fd0a9e1538cdc886720a4328811b01c510c64f38aff155a2bc2216c2150d0109f614a827d1dfd0a0e7728fb305063f1a215c70103ed084e25b83e70425109e0e6897e87d30fa42f88438863f0c7c244847b1f1d10061298333087a0e5421c843b00aa02b20b6c16d11f10f9618f906709063e421e7cb9f07ca2e9a0c6cb9d17522e340c68ba6863f3e5c834847d20d506a618f8f3c80ef01dc1e7415982b206a216fc3ab0e8900ee200803b05bd10067528fcd1e4e416c2b180b51705074e25b81d3068905b60b6816f1d950fbe539892d088e29d21e7c9b9139e137c4e24203865a080a1e6c98d1306263c4bd891b11da26221e5cf37016a3ab21e2c7290cf50f0688682b0830b06141fb424d800e09321dfc257066a4a7a1dbc28903e632721cac25706664a7a189c13d21f9083e12b834a823b0dfc084811d01be0c4a103c207041e29a2051c0a312410e0638188f286ff00443c4437b8d5218ba11ac23517890de626c8a0a86e30554267436b9532137c54a432b883a10cc16d41f78e121c4438a81f684b30cac2df4231931a2bfc578883913cd087e58188ea8353078426a409d8c1e0274861823104b207aa04ec21f013a079c062825b03510d8e14286c086bf1c1c309421f843e02721aec98d17560c6c5ca435b8e5228343948678869b26345d2831b171d0d2603d8022863f02d47594227844e02e405f8e5c844b08948ce42fb953a263418f8af085c7129417d41b589fa06d204ec1b90139045608a860e84ab1c8c17188ee813b0d2412a825b013909563a0825b06920d3c12a43498f46096c0628301000a24ea195d0c507990c9e4ab8965064e245a192c6ab07150c764378678862f408c2718fba855302cc237425584aa0aa2187c00517c50c065cc830085f7013c082866c85f3172c2a740d181a2187a168c2d115390a3e1ee843881132414272808883db1534147415783da099c012811d02ad0bbe82a92951fa50b7e7e8847f1fb1061621e906082ff06140bf804485532634154898d156e0c844ed4213886e12da0d4c8b90f3e24f20a1c1430352122410942a986520aa216ec56701ea1b2c2ea4017802e1b2c00d804e80a3014408442d78e661a42168c8a713cd0b3e36f886285270a4c15f42c9899611c211dc59f04750b1e82d803b1fb10ade0028b008487168c443898108822622111d023205e3eec121803a81af006c06b409d813a276c55c83271319022e045822285570e041bd8bb085530c7c50042a38ffe221c4a842978dba) (ReplayFast.packedGroup 6 0x140ff40fb81f644241d0839b121103ee38c835e81ef26345cd831b176103d610e822481e300f42b790fd096a487a072c1af0d6a1e141bb837d17390376209813a81a710e40d8843a817b0e5c1c98b06801b263457f800d15f502ee0e284e9032d02be2b3878111a609dc3d540998746080c14e82468127156412480bd08b9020e33082d6805f00bc2ff8553000a020c297825880cf167c2ce900e80c3013c07f91eb032500ae15a86e4801b279c0e587290a3219bc46288c10922195c08880611602024c05787fd037612741a888d702c6239c41985790aaa120c30c804d0b1a00ac06987f9104202643ac877110ce019c85b85bd09d202ec69080f70fda1fa40068751028e11941ff84c88177114c28488c10bba213c92e83f915e6112457e83fd07f6063a04cc0d3005615e43a4880b03062104690846507f6026421740af888e11044a88af70c0e027c32b8729077619fc1eb887705ca0f6c41d8a4b09262bf2049c061160219bc0ff8093088e11044a88a1b15ed024e0308b010cde0b440ff89e706422bc43e38ae30bbe0e6418a86570922072c39485190a121ff40dd883308a60b144a881df075a237c582925d02562bcc57e83830892292c1fc81e908122bda030c7290cde018418a82d1012607fa030c0af018a25442fc89e70e52018446b8af500c6039454e40af818a254428c844301ba2bda030c111111202bc0b080610175039639489e70cde03144a88741216a2bdc22182fd106e21cc049831504822be2049c0c512a2279c0888741216a2bdc17e88330ff2146424884430376114c04980730462292c3e38ae30732495c446814507f2052457e844915e503762f491c50bd22bfc4f391ed160a195c0e58c9f10be2be2064c38f00e60e32061c14b228101e633091fe80c3044406187230396149c41b881d0f7221cc03c865711ae058c3a981c110be01842aa8d0701a60bfa061c0630652331a05dc731039601e41a88163111203c43a940b18cae1a6422a92411036207441188490336448a010c6990989005600a80210211023e62989f48117040c08081f1004a24741a4405980b2283c0e48baa80d3013c184831080cb0c7c1f240598396073c502403b94e603cc507401f8e061c2c373401d8dca0c94376401995ee2bfc2208b00802f04640db401396a22d5c4fb814f1625004600f87ba80130044045800906760c3a004c00900221eac36a82970a6a004c44585290a86069c00b4013801200443d586cb0daa159c29a8013095e193490f854d0c46189c00c8345018613d41aa80648033004400485670c9a1eac1cd801b0519004e045801d002200243d586d50d96159c326862301a9002600c8011011612ac25980370026150c00487370dc614a40d2801b0c6e2422004c0190022022c25584b3006e004c1c8910f0dfe075c27f87870a860e341c88153073e0fdc00483f3244a00ec91181e320fe0c1412b80fb00e100ee10a920e8027222c3a186e30025006605d80190022022c19c9127006e00ec90386e30736006c02c82208077022c00ec339096d006605d8019011600441cd832d067200dc16f80c9096e08b41fb8257093e0f9c105801d0286041c0af8005054600ea00eca0901ba03f200cc08b00220e6c1968339006e0b7c06483a9096e02c41fb808f0032095c252801d03b2039403440c983da15ac2ea88d301ea0fda009c78703da0e6c196866d008e15ac12b817507ee006400982a50192102c8304119855604ca06ac01b12120e8402740c383a612dc1a28307095102ee008830e81530f9c1474059828612840b8401d87421e1c00e804302fd007620b838f0a0a06ac22440138032061412b40118116004439d90b5129e0fdc3978865024603541df40118ba2192c04583f7003a095c4a79095001e088c0098011218617242e880590176030c25783ed093e0d1408c82e90fb602a2061c64f096e0ccc17885490782065205dc5d1065a1d0487d82ed216a422c0e1885c80b3022c1fb801d04ae253c84a800f0446004c00890c311220d3c2e885f9045a0c5429a82c700b2471405d920f2446030c2f6836508e21d941038227050502ee25b80bb0a9215cc8ab80c3053a084415881ad06ce0db4002827d037e3c7c104828b0b89030e91185ed06ca02a6002815704120b8a02cc3ed093e18d408c401d87ee253c2e88535003a192c0f5401d845e022c1fb8587023201741118253046a4a84448834f0ba214d4309864b02ca0f9c90484b7015204f409f8139072a0edc0d6801d018601620b2c3f70b0e01740b280bb051108be04583f70b0e046402e822304a608d4448834f082e08bc257849f1aaa0a2683f8634845f0fdc8308401096d07ae2f5833700ba0b1a068c95312ca034448b40a984ae017425b83f301520e520cac0051b5d055e00285f681a330f44b0408b85b612d416d815725520fdc25681950682022c08381eb232e08bc068910b070d022e0f587330115065616d83f7096212b40ab831505e6449c1eb8abb13b62b0455e8195148d055e0f5815706fe0a4c16d868f095a0fdc8cb822f051214ec30988b882af0b6c256829307ee1a3c0f583412552022e8cb822f20c20a24068805d0c3e055c2fa836101150a4e16d8331095a0fdc847820105261e1c1f980570d660afa179c3f705b60cc48479197045d0b6e16d89ae80b3)) (q (ReplayFast.packedGroup 6 0x1fcc41687dd0eb61bc42858509117e18e420b88bd11550186065877f11ba000c030808d115605ac019856d0a1e142c286850907aa027c54288af152a2a4c2048151089d027e45580330ada1434258801d251a18cc23e84ab150d0236001850f0a1202345dc8413006615b4053918707ce027c21c81730a6a189c1ee40a78826029c1f483d5006615b4285850d0a12309c48581590c4e0f7406e408d8a16143427984ab182a2a4407984b3146901860af800301b222ac458808d10561d240308146811b00cc285850909e213bc35a847d01190366019841309f6140c1fa823f09fe143c285850d0a1230340b98c2681971dfc06583f511b903368eb87bc81970dd4019850b0a1a142446e88ad07be1fa43f38751105e1fcc08688bf0de218e42a984131156032c0af84f10d6a192c3c8866f112a094445840cb807e142c2868105097e042c31988a5019a2272046c23f0c65020631080d908cd00ce3bf847501ce1bc401988ab0d7a023446e80810ae21ef2040c6bd011a23740a3850f115a052c458403388ea039c37880810f7a0a64019929511b900ce20980330c71020623a80e70de2143c065808111ba104c1fa863906ea346c45688050fe102060ad86330a16143428483c70916020426588e0819711d407386f102b618cc2ad850f000603840a788ff05361afc3fa863901d20b24452849f01960474421414f81c21682019c50f1a361fdc3ce876f02b618cc019829903ca4a440a7800282b7056c46e815d0c7211dc20988aa82bb056c46e850f1a361fc43f288ad07ea0f7c1ba415b806a23520a7c15f0209052e102829908b901d603a911c81cf11d40a588dd0ac21dfc2a88639082e22ac07388ac82970fd43bf88ad06ea0f7c3f387f3021b105445f863881df1f740b588c881031dfc31c88dd0ac2122c04040e78a16142430884850fc21f743ce882f09de05ac00190c30167170c3de408d8a16142430884850ce1020645f87ef102101d686a83de80c3143c28688a280bf1de48724025804a11ac119401d803a0f4c27e873700be174429481a1096206d4855889b00c20434951842080bf02cc02f91470342018600e8501231a039c89b838a80a7014c115854f122a16da02fc01d01661b3c1e9919b0a6a1cdc03080b301de007436f83d3233614d427e81b107aa451c1fa81a300be01d421092a304de020404681f681df03bc0d8853b0b02020415340ef8e6e007436780530dbe0f4c27e809714421082059c4fd0e6e03bc05986eb0d56454421040efa33613f48c687370a52069403240eb8036025a073c01d07a612c4326406580360abc48440299ece3dac0148f68803b03bc28084fd231a1cdc8a381a109560074239837b0dd21b94059815a803b140400e81dd020e13f403291470342043407584ab2336052c05b80e681df03bc8f6401d803a17448c6919b0e41007628084fd231a1cdc00e40eb9d6a00b40758e74829708f44c28987080e24b209dc4e503b503ee07d813a80c303ec03040af81f602ba034c0fb00d1022e07d808a808f03ec023402381f6008a096c0fb025903fe07d80fe812f03ec04b409581f60252055c0fb2151013e07d804e811302243d2890502ce307a028c0fb257202ac02840d381f60744135400b89d2002a043c13d24d101d6914826f01a500be7be8f79005e3d2c73786fd005e084c03a8f7f1cde3d2c2fe87950e9a1d74297800503f100be73785711eea01d47bf802f1ef901d67bc814b000a105c20c8ec71eee3dd401a80b900ea021c3b787e10d2e3df20a5c0c502963dec7bc8e6f000a02fc20a81911496256c27084e709d6257c4b082bb12cd052e73780c5000a3de405f80991ec6092c00d8f751efa155c303852d12c604948e2872f064d05263718896828f0fd41ba4145817e06a20a1c17917b104fe20c8190823b4544137815d0571032e35f855b0b3e31a442b909d0196186c1324029809a00a2061c4e10185044e2728112802b005408e412b8e4604aa09dc5e9018a1cec09d80970061044e0e588ee820b00fc84840b38e6e472406284b1096602cc38482dd0da600da059c4fd11161cdc2e985010166041439b91c903e2006c030410587161ba2073c0e7020a00b423e8f40820b11ec2448ecc81d711ec73940b38e6e174c8e480eb082a0fdc08281410226006c05941138ba6472439b80eb082a0fdc08281410102451c0d084fd09661404201832b051a041c17740eb89fa222c062890909fa031420e83f507aa451c0d281a3111607c413380eb004a017c10b88b881d713f408991470346068439b84b3095612c42e985012392041c09f80eb00360aa209fc0c506b20bac3268036827717a43628009082a10640b44139930a468c4bd4099818a0022025c557013100b60258e7a805301d401480b7005a2c62025ced51f4202d4002804b1f2e031430389628097012c3074099849a2852025c04b1cf6093c7d0409387ea0022025ced51cf603140498f53000a02d449d804b04a63dcc00d8005018a1cbc8e28239042a0652025c56b1f4239ec2fc8f5b009615ec11b829d053e3d849139222812739ec7d081f5005203142fc8005016a170c049893b0f2e3e3412e87b1013209d414e8194826709144c741178d32136c08b4123835a06940c541198322292a016c7e30e920134214802d07c50426830830c81fb) (ReplayFast.packedGroup 6 0x2e9402686bf0d7a2b62032c815009b40ac74d903b074e3c5a01ac05f00ae031409b80870265000612d805f018a01ec10a8133018a14d412d807b04362464081807500fa01bc045821500ae017c32584b300020134041898d018a14d40808103043601d40518215006a18fc06280050a6a086c48c806f01da057c0328b2312ae13940be40658b72106c002890c806b031401a898105822d8201ac1cf041603b40628067130625a440a84e506e631042478833006a1ea4032809a80cf0b341608ae2809b031403d825b042a12cc025c98917560b045b340018c9612cc0008bc1102a012a000c64b045a12cc0628125010601344c188151e623d1c73485790aa617fc000404d8c9603b40e6804d16c60b045d2404b80ce3cc47a38e691e66454c025404d902a13947988f471cd2123c026855311b101ee02b805f01da12cc06282c3069a0d740e6808301ee2054272848f078e0fda02bc4af026e025c03d808101260c2c8ce83f30cca015c21940818202040c062853500ba02048304097826e096c04b929e8103028c0404097818a14d405840938202040c0628535014609840694087818a14d405280c081071cc41064025818a009203fc335010501ee19980dc8007137c0014065850e08ea030c81f061d00f61c6805f071500b620c803e802b097406c400d835a37a4032400b99ca00b2004c98d000a2bfc002800910ee20ec3fe89e68013001418a806100f6002c0048a4a8017002c57a400980c2006c06c8345042a0ab40048005062a014c47281a5035a00540c4838d06b213d4006401581b208540028a43078a194c00a803d04ad01ee39480d900c20d14004805311ca0c540028b2f13f6033c1b68017000a03144b389fb034a06b40c480ed1126192c521814480c30804029c0d915aa002419d8339065a001457c8b0515fe0014578898d009f23b44f34043800a021c4a94025800a2dec4fb4009818a00248f7830e80270014063400981b2006c19d832d06720024009820b10da00144f38af1131a2bfc0e38b008027006c0098009055a0ac403d81d504e201fc06c857104ad002639c801b091a031400485690e720364134801b04321a9402782f901b20ce419d80050cc60032009c73901b2006c04b80130dbe159c1d986a3034a086414040138036036419c833b0e720cb418a80250d46094c00d80c5000a017c4368061008602e405a8ce5020e004c73b85ff1cf1010e1d1805f053a001467281071da23b4c7608e6b0bfe091a012c6e100360e1439c809701b20cec01291df05c1009600d8739012e1b3c37080d906720cec43f832d04d20ab4012805307a6108a012c0d900360ab412983390e72025c19d887f065a006c05980d9055a086433682af014244bc02f86e10d9e09a4083864d23d60f4c1e180430049021e58382d9162501a6002817680a31c7c43886c2808f03b426b816b023100fe0628009007e0c4c09e8093018a00242b484150a6a021c0f6828f0f02234c28d878f007e041c93480af06fe4ae41b8812d006e06042f6805111160eac13c80eb008e01a4105830911e20344222827e810f031400485690126036c01f8087027a02a206dd1cb0021021e09e834f112214d406d808681c3111413f80e0810f04f407584b711fa1a34043863481d704f409684b68127031404940e987ee061494f402999ca041c01440e7833204a40fe40e185c6256a06fc30112a102de11e845705b2200a054c0df22e501a60f780c5001207b43c08419082a02a40348045034a14a412140118012106405b888b002102de00280d70012106413f8006802312c400884b30f560e4401b402980523daa025d09b1a4100a60148ec51ede39b405b8005049e012a014c0291ec9037606285350a7a151c07a40299cda00a43078f6f1ed602fc3038005018a258a014cf6f049e105476283f5005100b6083802c81b32e1c10080c505a5035685f83f30b060422018c315006201cc07e4031862a031429a873b01aa15342a080eb006103560628535062a0452066c111187d032e84685048163085c060408da0fe083a02fc05f011a159c36586d5018a14d489385d10b96064c06a4003800602c2059c6d70d9e013a046c01b07920232053c13d04b9027e0e883230315017e281808d00be1744046402b8e6600aa046d12715a9020608180d280eb046c0694061800a2542019c00515fd001e0028ada8007018404686f10aba001c03a80030efe00d4019911d0aa21f5c31c880b014e2294040809e814f22b404686f10efe018401a911d0fc21e7403a8003006603c4059409f8bae18ca046c007013e22b2003c07500060184019850b0a1a02343788007014e23fc36f90c3059e1ef43198c9b0fae202c22f86171915029e00388ab00c201d4001877f0066142c284816f09de20bc3ee8c9b0199001e04686f11156018401984790c66189c2d288ab00c211e43198075000600cc313915d06ea1dfc47f816f23ae1ef4030877f0a1e14342b2829518de24343eb800707c1023603083c7232901d63bf8061006a142c28480a70de201d4455848701de0f4203ac0a70de222b403a83750066023431980610c4e0f1c24f92c3083d01d63bf8061006a01d2053c8ad00c21dfc28585090aae027c455848702d60fc4408409f80c2155c3bf84170aa218e2046c77f00c21204230880f0ea2))) (q (q (ReplayFast.packedGroup 6 0xc54903872f00b2009403980130112063401386150e6201441e787531405009603b818d0026022451b811e803700543998057056a1fac003401580361a3400a401b8c8a4254000801b0082109200dc01b0049009e03e8a6714de29c4539821f0a41009636680fe80330cd403c400980160022001c71f0005002e005800d0c1e0364005833915a9002e25a800f0032002c56a4019800a2b5456d8b05131a0ed49298aff06da073400c838315e61a6c1a38af88033263400280d900322b543e38af10cb22c0456d83b515fe111c0e6925306da2c1452580d70ed620d44348a4306b617fc344401981b2021492d8082802f111c58040018002003400383b515a9002e39c90f2800f00040028b010442005c003800b00be292c57f844709ce009c0128ce50031009e00080051602017c52584e7088e03cc00c80808047139c07380388033017c0068149020e3e42005c001000a2c0400382c5002e088406c800d0b7213dc0058445003212dc3d5803706da008c0458ae915de073408b4023800207b43c38141000a2c0406c800d0b7210b413c820b00462d545a98b49011e012c5884023800a01b40e688370efa008c013803d161e045c58b4027969a045c5ad402393f6045c4f94019800207b43c380d9001a13dc0a0800516020b64256825b0032011410a912f034a48f4009805900d22c945908043164e02f42ee865b02550066000800516020b1400685b90a8a022c5748aef11b607341b68116801700043c381ed01b2003427b802f0b56006c03a800b095a096c07f84110832061407480270a89002e000878703da036400684f7005e103400280170f56002a00bc2210002001458080d9001a16e425a84af09ee0064018803b002e1c9c32b808d0baa011c31d8091081a0d8c011409181b200142dc8a4b010202ec1b6839c811b0364474808080330064040c00115a90066000800501b212d4110839d234a1ce43d58a430002036400684f70a361e1c1b68005160216e400c80810276022a00cc4af000a00040f99229003206a201fc0c5007d0136062804c811703143d04013818a004a021c0c5008501a606280688113031405b4087818a04e2042c0c50329020e0628bfe806f031401b4081818a048203ec0c507dd01ee062824280ef03140cf407584e60782039c0c50e4101c606282ca80df03144c14067818a25f2032c0c5131d0186062897a80bb03144c2405b818a2622029c0c512350126062893e808f03144b3403b818a2582018c0c512c900be139854e804703144af4017818a2572008c0c5130d003e30780018046465c011834f006217242e885cf018a14d4006800f096612d4257925b04b60fdc83085870a9e0044074841708120004044827f001a0e4416180172039004692d85d1018a00348d0811b21860ba400881e7211a032c017400f806217242e7800d013a0fdc2c3805d0092088c007403181b200340b6402f800a0382007c00f083200ec1fb400f801a097412d85c90ba2173c06285350ae2425486183f7001e161c2a78031005e13043fd805320fa0322017c391002e00bc11382cb203a3c240028046806317242e780c50a6a003412d825d0ae20fdc2c3854f212a003c20e90c30ba20644039838d0062102417a924a8063003412e857102be00c402d83010ba2031403b405b9e2240b48138229206d012606285350a9e03ec1ab403b81b212dc2538049001a02742e485d10b9e031412e803b042a1fec002819d01bd00ee0628535085602742c3854f00ba02ac09391d520fa032426080e50076055a01fc00500c2339201ec10f187900ee0a1802e805b00ec5e04023801a0052000c001013d0046000915e801b0264008805f0832036401681910aea048c006833901c600f2006c0110132008c006805f083200b40c8803f0ae22244335808d0bd900fe0dc800c8047008c00685c904da004402f80c5013200b402d81948047026401180d9002200040e88339007e00f40a981fa807f000409f4023804615a400685eb0022017c06c803f068a239410a81a503660844859802d010a45ba01fc7fb0019008e432800c8023008c062801080471744006c0c50046031404c801d0832222c2b4851b007e01940eb800d0315019604c801d0021015e39988ce80ab0014005ca430015014e02e87410c2642d48be80d50159014682287831fdd01361598988809718ec34c865900a100e601c80b5017e2abc647403981e60d4c09780b90ef61a9c64740358706098a011c05317fd000606c813d0202040c0e8800100460dbc1ce9103030e0e0c38182af04ba45442b88b6b0845008e000839d004604040008383014e47542a0880c804707440bd80a723aa14f40114001896a0002011c09504b5000625980c500be015c12d8001026e021c4c680350096082c25980c500462e944bf829116be20542728c410122065c12a883306da1a4c37c86990d361ea45d48b9d0542055412f4023818a073c011803916c60b044c14039902a139442f86f704a9008e0e781010206031429a831b004606b40518055007201344c1881509ca0dcc0cb825512fa0db45ea404d809a0b045b1404d839e205427283a5032d008e09b81030966074406285350046034c038815504362e2c07c851e800300d4000805700be192c026806509662f02026c0350002015c02f864b00ca) (ReplayFast.packedGroup 4 0x2f241108455001e0f5c9148016800f000c0068447003e10245e683f90002263400384ad17a62f2411080f90041003e5e48499141d00360378001131a0034032801b000d0036000898d09620034008801f2316009a006c001131a12d4001805b09be1a64000898d001e044c41b8833103a208400684ad00ba030c475814d004a018401a8066801b000c02d800f022620dc40e801f0002263400a82d50092021491485f500321edc1eb808680070004258898c800300b4017805d001a006c03287270cde12cc037864b00a62054001801109e60004445801500e2072413d92c70c0611f4839402f89560032016c02d001b0014006402d85b2006c3378015237a12cc325801d803612c402a401b803a13f40008424801f283c029844700350036007800c8057003c15b4027801e020a012c00f00f9007e007807a8037003c5084017801e0132001c71f0cae033400182850d8220642fd831c802b001457a4013801e2b52003c00f000e0014006caff002e2b6a003c0d90026003c110800d071212d4256800706da0054399807f067600ac26b9103037a006c2908837106a1df43538005007e279c56d81310046292a00dc107000e00b45188bd0802706e456a400d80be005400d800d057a12b406c833b066a150c37684d70d56007c39985e3067e)) (q (ReplayFast.packedGroup 3 0x140018ae30002292c0198007002a207c89387c7131a2c141ce804f15e1001e015800505b22b6a001c29d004d0006009800100062634173800515b6000c4c6815f006600ac396802913ce0cec09a8063153900060098003131a0b9c18a800706da001456d8033038a00ac00084e70a4a20d4353802313cd001e00188db1319000e001800515e2036400987c7004d000e17b80330cde0714015800109ce149441b8873000a009c003800b0005001e32c82f70cde00ac00282fb153a16340354003801208c2000c00d0006111c00f8001087a005a000c001131a000c00f800d088e10240038825103a2f3400f84ad096a) (ReplayFast.packedGroup 1 0x8007002a222c00d84b10c9613fc005801c8003088406c800515b60004525802b0066000c1b682d9002a0e2440f8383160a290c88a8af28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27650 : (runProg 6 (evenMask 217) (s27650,get4 s27650 0) p27650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h70 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,Z7432,(R u1 Z3 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4966 u26 26) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1892 u38 38),(R Z5821 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2874 24),Z6607,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1083,Z5166,Z1083,Z1083⟩,⟨Z2145,(R Z6022 u68 68),Z2145,Z2145⟩,⟨(R Z3097 u44 44),(R Z6753 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z486,(R Z4621 u106 106),Z486,Z486⟩,⟨Z1366,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1366,Z1366⟩,⟨Z2390,Z6167,Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,(R (R Z4818 u26 26) u90 90),Z709,Z709⟩,⟨Z1520,Z5485,Z1520,Z1520⟩,⟨(R u113 Z2633 113),(R Z6423 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,Z7127,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7641,(R u65 Z31 65)⟩,⟨Z961,Z5010,Z961,Z961⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R Z5847 u106 106),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3995 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1155,(R Z5197 u86 86),Z1155,Z1155⟩,⟨(R u108 Z2218 108),(R Z6054 u70 70),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3139 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4744 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R Z5365 u86 86),Z1404,Z1404⟩,⟨(R Z2476 u44 44),Z6202,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z6989 u70 70) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4855,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5529 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2712 49),Z6480,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3501,(R Z7171 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7694 u116 116),(R u65 Z71 65)⟩,⟨(R u24 Z982 24),Z5051,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2038,(R Z5926 u104 104),Z2038,Z2038⟩,⟨(R Z2990 u26 26),Z6696,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z4257 u26 26) u86 86) u90 90),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R u24 Z1190 24),(R (R Z5231 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2314,(R Z6080 u70 70),Z2314,Z2314⟩,⟨Z3198,(R Z6884 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z612 u68 68),Z4773,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1441 u90 90),(R (R Z5401 u86 86) u106 106),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2527 113),Z6244,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R Z7026 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4890,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2777 u38 38),(R Z6544 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3579,Z7238,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z7765,Z152⟩,⟨Z1025,(R Z5095 u106 106),Z1025,Z1025⟩,⟨Z2105,(R Z5992 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R (R (R Z6724 u68 68) u70 70) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4370 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1207 24),Z5311,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2355,Z6131,Z2355,Z2355⟩,⟨Z3222,(R Z6908 u70 70),Z3222,Z3222⟩⟩,⟨⟨Z677,(R Z4795 u86 86),Z677,Z677⟩,⟨Z1482,(R (R Z5423 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2549 49),Z6310,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7081,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z793 79),(R Z4930 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1787 u36 36),Z5726,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2821 63),(R Z6574 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3641,Z7296,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R Z7441 u116 116),(R u1 Z9 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4972 u26 26) u90 90) u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u102 Z1899 102),Z5826,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2880,(R Z6619 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R Z271 u38 38),Z3880,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1087 24),(R Z5173 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2155,(R Z6028 u68 68),Z2155,Z2155⟩,⟨(R u108 Z3109 108),(R Z6767 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4669 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1376,(R Z5344 u86 86),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6176,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6971 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4822 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1542,Z5505,Z1542,Z1542⟩,⟨Z2652,(R Z6438 u116 116),Z2652,Z2652⟩,⟨Z3458,Z7135,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7651,(R u1 Z36 1)⟩,⟨Z967,Z5033,Z967,Z967⟩,⟨Z1978,Z5855,Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R Z6651 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4039,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1174,(R Z5206 u86 86),Z1174,Z1174⟩,⟨Z2241,(R Z6063 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z568,(R Z4752 u86 86),Z568,Z568⟩,⟨Z1414,(R Z5369 u86 86),Z1414,Z1414⟩,⟨(R Z2504 u104 104),(R Z6207 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),(R Z6997 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4876 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1644,(R (R Z5537 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2731 113),Z6488,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7181 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R (R Z7715 u104 104) u116 116),(R u1 Z90 1)⟩,⟨Z986,(R Z5073 u86 86),Z986,Z986⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5956 u68 68) u70 70),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z3013 u90 90),(R Z6706 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4262 u86 86),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u24 Z1194 24),Z5242,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2319,(R (R Z6091 u70 70) u116 116),Z2319,Z2319⟩,⟨Z3203,(R Z6891 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),Z4781,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1445,(R Z5408 u86 86),Z1445,Z1445⟩,⟨(R u113 Z2531 113),Z6260,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7036 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z764 15),Z4897,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5573 u26 26) u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),Z6556,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3596,(R Z7245 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3847,(R Z7822 u104 104),(R Z165 u36 36)⟩,⟨Z1064,(R (R Z5103 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2121,(R Z5998 u68 68),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R Z6730 u68 68) u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4392 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1274,(R Z5322 u86 86),Z1274,Z1274⟩,⟨Z2364,Z6140,Z2364,Z2364⟩,⟨Z3226,(R (R Z6914 u70 70) u116 116),Z3226,Z3226⟩⟩,⟨⟨Z688,(R (R Z4799 u26 26) u90 90),Z688,Z688⟩,⟨Z1497,(R (R Z5428 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u113 Z2573 113),Z6318,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4939 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1797 100),Z5738,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2840 127),Z6586,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,(R Z7346 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R Z7472 u104 104),(R u65 Z20 65)⟩,⟨Z940,(R (R Z4976 u26 26) u90 90),Z940,Z940⟩,⟨Z1923,Z5833,Z1923,Z1923⟩,⟨(R (R Z2909 u88 88) u104 104),Z6627,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1091 24),Z5178,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2189,(R Z6034 u70 70),Z2189,Z2189⟩,⟨(R Z3119 u116 116),(R Z6778 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4705,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,(R Z5348 u86 86),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6191,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6978 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4827,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5515 u26 26) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2670 u36 36),Z6449,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3467,(R Z7154 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7671 u104 104),(R u1 Z40 1)⟩,⟨Z972,(R Z5039 u106 106),Z972,Z972⟩,⟨Z2002,Z5869,Z2002,Z2002⟩,⟨(R u113 Z2956 113),(R Z6663 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z360,Z4178,Z360,Z360⟩,⟨(R Z1180 u88 88),(R Z5215 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6068 u70 70),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3164 127),(R (R Z6867 u68 68) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4761 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1427,(R (R Z5390 u86 86) u106 106),Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z6219,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z7008 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4880,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1655,(R (R Z5541 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2739 113),(R Z6524 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3547,Z7191,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R Z7731 u116 116),(R u1 Z103 1)⟩,⟨Z990,(R Z5083 u86 86),Z990,Z990⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5968 u68 68),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6712,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4292 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1198 24),Z5266,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2344,(R Z6096 u70 70),Z2344,Z2344⟩,⟨Z3211,(R (R Z6898 u70 70) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,(R Z5412 u86 86),Z1465,Z1465⟩,⟨Z2541,Z6272,Z2541,Z2541⟩,⟨Z3324,Z7051,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z785 79),Z4901,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1737 u38 38),(R (R Z5581 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2793 102),Z6562,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R Z7272 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3859,Z7839,(R u1 Z199 1)⟩,⟨(R Z1074 u86 86),(R (R Z5110 u26 26) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),(R (R Z6003 u68 68) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3073,(R Z6738 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z463,(R (R Z4410 u26 26) u90 90),Z463,Z463⟩,⟨(R Z1285 u90 90),(R (R (R Z5327 u26 26) u86 86) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2372 u38 38),Z6155,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3232 63),(R Z6921 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R Z4806 u106 106),Z693,Z693⟩,⟨Z1503,Z5439,Z1503,Z1503⟩,⟨(R u113 Z2577 113),Z6336,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,Z7116,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4946 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5747,Z1808,Z1808⟩,⟨(R u127 Z2849 127),(R Z6592 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,Z7361,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7633,(R u65 Z25 65)⟩,⟨Z950,Z4989,Z950,Z950⟩,⟨(R u102 Z1967 102),(R Z5843 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2920 49),(R Z6639 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3986 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨(R Z2211 u44 44),(R Z6040 u70 70),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3127 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4736,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1400,(R Z5352 u86 86),Z1400,Z1400⟩,⟨Z2454,Z6196,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z6982 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4851,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5519 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,Z6464,Z2700,Z2700⟩,⟨Z3493,Z7159,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7685 u116 116),(R u1 Z44 1)⟩,⟨(R u24 Z977 24),Z5044,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2024 u104 104),Z5886,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2976,Z6672,Z2976,Z2976⟩⟩,⟨⟨(R u24 Z369 24),Z4210,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1186 24),(R (R Z5224 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2300,(R (R Z6074 u70 70) u104 104),Z2300,Z2300⟩,⟨Z3189,(R Z6880 u68 68),Z3189,Z3189⟩⟩,⟨⟨(R u108 Z601 108),Z4767,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1437,(R Z5395 u86 86),Z1437,Z1437⟩,⟨(R u49 Z2520 49),Z6226,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4885 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5562 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z6536,Z2753,Z2753⟩,⟨Z3561,(R Z7220 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R Z7752 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z5087 u86 86),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2095,(R Z5984 u68 68),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R (R Z6716 u68 68) u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4310 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1202 24),(R Z5292 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2349,Z6108,Z2349,Z2349⟩,⟨Z3217,(R Z6902 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),(R Z4791 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R Z5416 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2545 49),Z6288,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,Z7066,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z789 79),Z4918,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1782,Z5606,Z1782,Z1782⟩,⟨(R u63 Z2808 63),Z6568,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3633,(R Z7277 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3864,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1079 24),(R Z5141 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2141,(R Z6016 u68 68),Z2141,Z2141⟩,⟨(R Z3092 u44 44),(R Z6746 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z481,(R (R Z4420 u26 26) u90 90),Z481,Z481⟩,⟨Z1343,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z1343,Z1343⟩,⟨(R u102 Z2382 102),Z6161,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R Z6934 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,Z4812,Z697,Z697⟩,⟨Z1510,Z5460,Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6348,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7121 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z887,(R Z4950 u86 86),Z887,Z887⟩,⟨Z1871,(R Z5817 u106 106),Z1871,Z1871⟩,⟨Z2859,Z6599,Z2859,Z2859⟩,⟨Z3680,(R Z7396 u116 116),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,Z7433,(R u1 Z4 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4967 u26 26) u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1893 u38 38),Z5823,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2875 24),Z6608,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z1084,Z5167,Z1084,Z1084⟩,⟨Z2146,(R Z6023 u68 68),Z2146,Z2146⟩,⟨(R u108 Z3100 108),(R (R Z6757 u68 68) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z496,(R Z4653 u106 106),Z496,Z496⟩,⟨Z1369,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1369,Z1369⟩,⟨(R u102 Z2394 102),Z6168,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3250 127),(R Z6944 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R (R (R Z4819 u26 26) u90 90) u106 106),Z710,Z710⟩,⟨Z1529,(R Z5491 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2634 113),(R Z6424 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z7130 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7645 u104 104),(R u65 Z32 65)⟩,⟨Z964,(R Z5029 u106 106),Z964,Z964⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z5848 u106 106),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u113 Z2940 113),(R Z6646 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3996 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1167,(R (R Z5201 u86 86) u106 106),Z1167,Z1167⟩,⟨(R u108 Z2219 108),(R Z6056 u70 70),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),(R Z6837 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z562,Z4746,Z562,Z562⟩,⟨Z1411,(R (R Z5366 u86 86) u106 106),Z1411,Z1411⟩,⟨(R Z2477 u44 44),Z6203,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6990 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4856,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,(R (R Z5531 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2717 49),(R Z6482 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,Z7172,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3767,Z7695,(R (R Z87 u68 68) u70 70)⟩,⟨(R u24 Z983 24),Z5053,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2039,(R Z5942 u116 116),Z2039,Z2039⟩,⟨Z2992,Z6700,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z4258 u26 26) u86 86) u90 90),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u24 Z1191 24),(R (R Z5232 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2315,(R Z6087 u70 70),Z2315,Z2315⟩,⟨Z3200,(R Z6885 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z618,(R Z4777 u106 106),Z618,Z618⟩,⟨(R Z1442 u90 90),(R (R Z5402 u86 86) u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2528 113),Z6248,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),(R Z7033 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4891,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2778 u38 38),Z6547,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3585,Z7239,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R Z7766 u116 116),Z158⟩,⟨Z1046,Z5098,Z1046,Z1046⟩,⟨Z2107,(R Z5994 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R (R Z6727 u68 68) u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4372 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1235,Z1235⟩,⟨Z2358,Z6132,Z2358,Z2358⟩,⟨Z3223,(R Z6909 u70 70),Z3223,Z3223⟩⟩,⟨⟨Z678,(R Z4796 u86 86),Z678,Z678⟩,⟨Z1494,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z6312,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,Z7107,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z794 79),Z4934,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1788 u36 36),Z5729,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R Z6575 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,(R Z7340 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,Z7442,(R u1 Z12 1)⟩,⟨Z917,(R (R Z4973 u26 26) u90 90),Z917,Z917⟩,⟨(R u102 Z1901 102),Z5827,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6620 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1088 24),(R Z5174 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2156,(R Z6030 u70 70),Z2156,Z2156⟩,⟨Z3110,(R Z6768 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4678,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,(R (R Z5345 u86 86) u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6184,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6972 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4823 u26 26) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5509 u26 26) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2656,(R Z6440 u116 116),Z2656,Z2656⟩,⟨Z3460,Z7136,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,Z7659,(R u1 Z37 1)⟩,⟨Z969,Z5035,Z969,Z969⟩,⟨Z1983,Z5856,Z1983,Z1983⟩,⟨(R u113 Z2952 113),(R Z6652 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R (R Z4134 u26 26) u90 90),Z349,Z349⟩,⟨(R Z1176 u88 88),(R Z5207 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6064 u70 70),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6847 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,Z4753,Z576,Z576⟩,⟨(R Z1415 u26 26),(R Z5370 u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2509 49),(R Z6208 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R (R Z6998 u70 70) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4877,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1645,(R (R Z5538 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2732 113),(R Z6507 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R Z7185 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7716 u104 104),(R u1 Z91 1)⟩,⟨(R u24 Z987 24),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5960 u68 68),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6707 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R Z4264 u86 86),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1195 24),Z5244,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2326,(R (R Z6092 u70 70) u116 116),Z2326,Z2326⟩,⟨Z3208,(R (R Z6894 u70 70) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),Z4782,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1446 u90 90),(R Z5409 u86 86),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2532 113),Z6264,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z765 15),Z4898,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5574 u26 26) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),(R Z6558 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3613,Z7246,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3848,(R Z7829 u104 104),(R Z166 u36 36)⟩,⟨(R Z1070 u86 86),(R (R Z5104 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2122,(R Z5999 u68 68),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z6731 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R (R (R Z4393 u26 26) u90 90) u106 106),Z455,Z455⟩,⟨Z1280,(R Z5323 u86 86),Z1280,Z1280⟩,⟨Z2367,(R Z6143 u104 104),Z2367,Z2367⟩,⟨Z3227,(R Z6915 u70 70),Z3227,Z3227⟩⟩,⟨⟨Z689,Z4800,Z689,Z689⟩,⟨Z1499,(R (R Z5429 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2574 113),(R Z6322 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3376,(R Z7111 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4941 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1798 100),Z5739,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2841 127),Z6587,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,(R Z7350 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7488,(R u65 Z21 65)⟩,⟨Z941,(R (R Z4977 u26 26) u90 90),Z941,Z941⟩,⟨(R u102 Z1955 102),Z5835,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6628,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1092 24),Z5179,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2203,(R Z6035 u70 70),Z2203,Z2203⟩,⟨Z3124,(R Z6782 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),Z4714,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1393,(R Z5349 u86 86),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6192,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z6979 u70 70) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4831 u106 106),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5516 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u36 36),Z6451,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3488,(R (R Z7155 u104 104) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z7672 u104 104),(R u1 Z41 1)⟩,⟨Z973,(R Z5041 u106 106),Z973,Z973⟩,⟨Z2015,Z5870,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z6664 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z364,(R Z4190 u86 86),Z364,Z364⟩,⟨(R u24 Z1183 24),Z5219,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6070 u70 70),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3166 127),(R (R Z6868 u68 68) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4763,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1428,(R Z5391 u86 86),Z1428,Z1428⟩,⟨(R u49 Z2516 49),Z6220,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),(R Z7015 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),Z6528,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3550,(R Z7195 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7732,(R u1 Z104 1)⟩,⟨Z998,(R Z5084 u86 86),Z998,Z998⟩,⟨Z2083,(R Z5970 u68 68),Z2083,Z2083⟩,⟨Z3018,(R (R Z6713 u68 68) u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R Z4298 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1199 24),Z5267,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2345,(R Z6099 u70 70),Z2345,Z2345⟩,⟨Z3212,(R Z6899 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z647 79),(R Z4786 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1466,(R Z5413 u86 86),Z1466,Z1466⟩,⟨(R u49 Z2542 49),Z6280,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7052,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),Z4902,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5583 u26 26) u90 90),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2796 102),Z6563,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3619,(R Z7274 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,Z7851,(R u1 Z200 1)⟩,⟨Z1075,(R (R Z5111 u26 26) u90 90),Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R (R Z6004 u68 68) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3082,(R Z6742 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z472,(R (R Z4411 u26 26) u90 90),Z472,Z472⟩,⟨(R Z1286 u90 90),(R (R (R Z5328 u26 26) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2376 102),Z6156,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3233 63),(R (R Z6925 u70 70) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,Z4809,Z694,Z694⟩,⟨Z1504,Z5456,Z1504,Z1504⟩,⟨Z2594,(R Z6338 u116 116),Z2594,Z2594⟩,⟨Z3417,Z7117,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4947 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨(R u127 Z2850 127),Z6594,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,(R Z7381 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R Z7636 u104 104),(R u65 Z27 65)⟩,⟨Z951,(R Z5005 u106 106),Z951,Z951⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5844 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z6640 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3988 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1096,(R Z5193 u86 86),Z1096,Z1096⟩,⟨(R Z2212 u44 44),(R Z6042 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6828 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4737 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1401,(R (R Z5356 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2468,Z6198,Z2468,Z2468⟩,⟨(R u127 Z3263 127),(R Z6983 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4852 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5520 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6467 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,Z7162,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7686 u116 116),(R u1 Z45 1)⟩,⟨Z978,Z5047,Z978,Z978⟩,⟨(R Z2025 u104 104),Z5890,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2977,(R Z6691 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u24 Z370 24),(R Z4225 u106 106),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1187 24),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2301,(R (R Z6075 u70 70) u104 104),Z2301,Z2301⟩,⟨Z3191,(R (R Z6881 u68 68) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u108 Z604 108),(R Z4768 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1438,(R (R Z5398 u86 86) u106 106),Z1438,Z1438⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R (R Z7020 u70 70) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4886 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5563 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2762,Z6539,Z2762,Z2762⟩,⟨Z3572,(R Z7231 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7753 u104 104),(R u65 Z129 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z5088 u26 26) u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2096,(R Z5988 u68 68),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R (R Z6719 u68 68) u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4312 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1203 24),(R Z5295 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2351,Z6112,Z2351,Z2351⟩,⟨Z3218,(R Z6905 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4792 u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,(R Z5417 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2546 49),Z6292,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z7067,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4923 u26 26) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1783,(R Z5625 u106 106),Z1783,Z1783⟩,⟨(R u63 Z2811 63),Z6570,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3635,(R Z7290 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),Z5142,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2142,(R (R Z6018 u68 68) u116 116),Z2142,Z2142⟩,⟨(R Z3094 u44 44),(R Z6747 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4470,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1349,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1349,Z1349⟩,⟨(R u102 Z2383 102),Z6163,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R Z6935 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z703,(R (R Z4813 u26 26) u90 90),Z703,Z703⟩,⟨Z1514,Z5461,Z1514,Z1514⟩,⟨(R u49 Z2598 49),Z6412,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,Z7124,Z3433,Z3433⟩⟩,⟨⟨(R Z888 u26 26),(R Z4951 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1885,(R Z5818 u106 106),Z1885,Z1885⟩,⟨Z2860,Z6600,Z2860,Z2860⟩,⟨Z3684,Z7423,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,Z7434,(R u1 Z6 1)⟩,⟨(R Z913 u86 86),(R (R Z4968 u26 26) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1894 u38 38),Z5824,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2877 24),Z6616,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1085,Z5168,Z1085,Z1085⟩,⟨Z2153,(R Z6024 u68 68),Z2153,Z2153⟩,⟨Z3101,(R (R Z6761 u68 68) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z506 u90 90),(R Z4658 u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1370,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1370,Z1370⟩,⟨(R Z2397 u106 106),Z6172,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),(R Z6945 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z713,(R (R Z4820 u26 26) u90 90),Z713,Z713⟩,⟨Z1530,Z5496,Z1530,Z1530⟩,⟨(R u113 Z2635 113),Z6428,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z7131,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7646,(R u65 Z34 65)⟩,⟨Z965,Z5030,Z965,Z965⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R Z5849 u106 106),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u113 Z2943 113),(R Z6647 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1168,(R Z5204 u86 86),Z1168,Z1168⟩,⟨(R u108 Z2223 108),(R Z6060 u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),(R (R Z6841 u68 68) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z565,Z4748,Z565,Z565⟩,⟨Z1412,(R Z5367 u86 86),Z1412,Z1412⟩,⟨Z2478,Z6204,Z2478,Z2478⟩,⟨(R u63 Z3268 63),(R Z6991 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4857,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u24 Z1617 24),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2719 49),(R Z6484 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z7176,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3769,Z7696,Z88⟩,⟨Z984,(R Z5057 u86 86),Z984,Z984⟩,⟨Z2040,(R (R Z5954 u68 68) u70 70),Z2040,Z2040⟩,⟨Z3002,(R Z6702 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R Z4259 u26 26) u86 86) u90 90),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1192 24),Z5236,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2316,(R Z6088 u70 70),Z2316,Z2316⟩,⟨Z3201,(R Z6889 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z619 15),Z4778,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1443 u90 90),(R Z5404 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2529 113),Z6249,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,(R (R Z7034 u70 70) u116 116),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z762 15),Z4894,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2779 u38 38),Z6548,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3589,Z7240,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,Z7768,(R Z163 u36 36)⟩,⟨Z1048,Z5101,Z1048,Z1048⟩,⟨Z2108,(R Z5995 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4378 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1259 u26 26),(R Z5316 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2360,Z6136,Z2360,Z2360⟩,⟨Z3224,(R (R Z6910 u70 70) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z680,(R Z4797 u86 86),Z680,Z680⟩,⟨Z1495,(R (R Z5426 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2551 49),Z6314,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,Z7108,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4935,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5735 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6576 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,Z7341,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,Z7443,(R u1 Z18 1)⟩,⟨Z922,(R (R Z4974 u26 26) u90 90),Z922,Z922⟩,⟨(R u102 Z1905 102),Z5828,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6623,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3882,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1089 24),(R Z5175 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2159 u44 44),(R Z6031 u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3113 108),(R (R Z6776 u68 68) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4680,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1389,(R Z5346 u86 86),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6188,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z6975 u70 70) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z720,(R (R Z4824 u26 26) u90 90),Z720,Z720⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5510 u26 26) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2665,Z6444,Z2665,Z2665⟩,⟨Z3463,Z7144,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,(R Z7669 u104 104),(R u1 Z38 1)⟩,⟨Z970,(R Z5037 u106 106),Z970,Z970⟩,⟨Z1984,Z5857,Z1984,Z1984⟩,⟨(R u113 Z2953 113),Z6659,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨(R Z1177 u88 88),(R (R Z5208 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6066 u70 70),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3162 127),(R (R Z6865 u68 68) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R (R Z4754 u26 26) u90 90),Z579,Z579⟩,⟨Z1425,(R Z5371 u86 86),Z1425,Z1425⟩,⟨(R u49 Z2510 49),Z6211,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z6999 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4878,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),(R (R Z5539 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2733 113),(R Z6508 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,Z7186,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z7722,(R u1 Z92 1)⟩,⟨(R u24 Z988 24),(R Z5075 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5962 u68 68),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6708 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z406,(R Z4270 u86 86),Z406,Z406⟩,⟨(R u24 Z1196 24),Z5245,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2342,(R Z6094 u70 70),Z2342,Z2342⟩,⟨Z3209,(R Z6895 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4783,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R Z5410 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z6266 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7046 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z767 15),Z4899,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5577 u26 26) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2790,(R Z6559 u116 116),Z2790,Z2790⟩,⟨Z3614,(R Z7250 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3854,(R (R Z7831 u104 104) u116 116),(R Z167 u36 36)⟩,⟨(R Z1071 u86 86),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,(R Z6000 u68 68),Z2128,Z2128⟩,⟨Z3068,(R Z6736 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z459,(R (R (R Z4395 u26 26) u90 90) u106 106),Z459,Z459⟩,⟨(R Z1282 u90 90),(R Z5324 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2369 u38 38),(R Z6144 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3228,(R Z6916 u70 70),Z3228,Z3228⟩⟩,⟨⟨Z690,Z4802,Z690,Z690⟩,⟨Z1500,(R (R Z5430 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2575 113),(R Z6323 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4944 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1799 100),Z5740,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z7351,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R Z7571 u104 104),(R u65 Z22 65)⟩,⟨Z948,Z4980,Z948,Z948⟩,⟨(R u102 Z1956 102),(R Z5838 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6631 u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z314 15),Z3978,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1093,Z5183,Z1093,Z1093⟩,⟨Z2204,(R Z6036 u70 70),Z2204,Z2204⟩,⟨(R u63 Z3125 63),(R Z6818 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4718,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R Z5350 u86 86),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6194,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6980 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4835,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5517 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2672 u36 36),Z6456,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3489,(R Z7156 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z7677,(R u1 Z42 1)⟩,⟨Z974,Z5042,Z974,Z974⟩,⟨Z2016,(R Z5874 u68 68),Z2016,Z2016⟩,⟨Z2961,Z6667,Z2961,Z2961⟩⟩,⟨⟨(R u24 Z365 24),(R Z4192 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1184 24),Z5221,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6071 u70 70),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3177,(R Z6870 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R Z591 u44 44),Z4764,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1429,(R Z5393 u86 86),Z1429,Z1429⟩,⟨(R u49 Z2517 49),(R Z6222 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),(R (R Z7016 u70 70) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4883 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),(R (R Z5560 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),Z6534,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3551,Z7200,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R Z7750 u104 104),(R u65 Z126 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5085 u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2084,(R Z5972 u68 68),Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R (R Z6714 u68 68) u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4300 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 Z1200 24),(R Z5285 u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2347,(R Z6100 u70 70),Z2347,Z2347⟩,⟨Z3214,(R Z6900 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),(R Z4787 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1468,(R Z5414 u86 86),Z1468,Z1468⟩,⟨(R u49 Z2543 49),(R Z6282 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7058,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R Z4905 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5584 u26 26) u90 90),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2801 u86 86),Z6564,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,(R (R Z7275 u104 104) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R Z7852 u116 116),(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),(R (R Z5112 u26 26) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2134 u106 106),(R Z6008 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3086,(R Z6744 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z474,(R (R Z4412 u26 26) u90 90),Z474,Z474⟩,⟨Z1287,(R (R (R Z5329 u26 26) u86 86) u90 90),Z1287,Z1287⟩,⟨Z2377,(R Z6159 u116 116),Z2377,Z2377⟩,⟨(R u63 Z3235 63),(R (R Z6929 u70 70) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,Z4810,Z695,Z695⟩,⟨Z1508,(R Z5457 u106 106),Z1508,Z1508⟩,⟨(R u49 Z2595 49),(R Z6340 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,Z7118,Z3418,Z3418⟩⟩,⟨⟨Z864,(R Z4948 u86 86),Z864,Z864⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5750,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2852 127),Z6595,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3668,(R Z7382 u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7639,(R u65 Z28 65)⟩,⟨Z952,Z5008,Z952,Z952⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z5845 u106 106),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u49 Z2929 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z3993 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1129,(R (R (R Z5194 u26 26) u86 86) u90 90),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z6044 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6829 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4740,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R Z5359 u86 86),Z1402,Z1402⟩,⟨Z2469,Z6199,Z2469,Z2469⟩,⟨Z3264,(R (R Z6985 u70 70) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),Z4853,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5521 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6468 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,Z7169,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7687,(R u65 Z69 65)⟩,⟨Z979,Z5048,Z979,Z979⟩,⟨(R Z2027 u104 104),Z5918,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2986,(R Z6692 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z371,(R Z4254 u86 86),Z371,Z371⟩,⟨(R u24 Z1188 24),(R (R Z5229 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2302,(R (R Z6076 u70 70) u104 104),Z2302,Z2302⟩,⟨Z3194,(R (R Z6882 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z607 108),Z4769,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1439,(R (R Z5399 u86 86) u106 106),Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6232,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z758,(R Z4887 u106 106),Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z6540,Z2768,Z2768⟩,⟨Z3575,(R Z7235 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,Z7755,(R u65 Z130 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z5089,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2102,(R Z5990 u68 68),Z2102,Z2102⟩,⟨(R u127 Z3045 127),(R (R Z6720 u68 68) u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4314 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1204 24),Z5299,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2352,Z6120,Z2352,Z2352⟩,⟨Z3220,(R Z6906 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),(R Z4793 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,(R (R Z5418 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2547 49),Z6304,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,Z7070,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z791 79),Z4924,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1785,Z5639,Z1785,Z1785⟩,⟨(R u63 Z2814 63),Z6571,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,(R Z7291 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1081,Z5143,Z1081,Z1081⟩,⟨Z2143,(R (R Z6019 u68 68) u116 116),Z2143,Z2143⟩,⟨(R Z3095 u44 44),(R Z6748 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4542,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1363,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1363,Z1363⟩,⟨(R u102 Z2388 102),Z6164,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3247 63),(R Z6936 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z704,(R (R Z4814 u26 26) u90 90),Z704,Z704⟩,⟨Z1515,Z5462,Z1515,Z1515⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R Z7125 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4952 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1886,(R Z5819 u106 106),Z1886,Z1886⟩,⟨Z2871,(R Z6603 u104 104),Z2871,Z2871⟩,⟨Z3686,Z7424,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3694,(R Z7437 u104 104),(R u1 Z8 1)⟩,⟨(R Z914 u90 90),(R (R Z4971 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1896 u38 38),Z5825,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2878 24),(R Z6618 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3879,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1086,(R Z5172 u106 106),Z1086,Z1086⟩,⟨Z2154,(R Z6027 u68 68),Z2154,Z2154⟩,⟨(R u108 Z3107 108),(R Z6762 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4660 u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1375,(R Z5341 u86 86),Z1375,Z1375⟩,⟨Z2401,Z6174,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z6970 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,(R (R Z4821 u26 26) u90 90),Z716,Z716⟩,⟨Z1536,Z5500,Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6436,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z7133,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7648,Z35⟩,⟨Z966,Z5031,Z966,Z966⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6648 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4037,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1171,(R Z5205 u86 86),Z1171,Z1171⟩,⟨(R u108 Z2224 108),(R Z6062 u70 70),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),(R Z6842 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4750,Z567,Z567⟩,⟨Z1413,(R Z5368 u86 86),Z1413,Z1413⟩,⟨(R Z2479 u44 44),(R Z6206 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3269 63),(R (R Z6994 u70 70) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4858,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R (R Z5536 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2727 113),Z6486,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,Z7177,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R Z7714 u104 104),(R u1 Z89 1)⟩,⟨Z985,(R (R Z5059 u26 26) u90 90),Z985,Z985⟩,⟨Z2050,(R (R Z5955 u68 68) u70 70),Z2050,Z2050⟩,⟨(R Z3012 u106 106),(R Z6704 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z4260 u26 26) u86 86) u90 90),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1193 24),Z5241,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2318,(R (R Z6090 u70 70) u116 116),Z2318,Z2318⟩,⟨Z3202,(R Z6890 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z620 15),Z4779,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1444 u90 90),(R Z5406 u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2530 113),Z6256,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7035 u70 70) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),Z4895,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1712,(R (R Z5572 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2781,Z6555,Z2781,Z2781⟩,⟨Z3591,(R Z7241 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3842,(R Z7819 u104 104),(R Z164 u36 36)⟩,⟨Z1063,(R (R Z5102 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2109,(R Z5996 u68 68),Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R (R Z6729 u68 68) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4390 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1260 u26 26),(R (R Z5320 u86 86) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2361,Z6139,Z2361,Z2361⟩,⟨Z3225,(R Z6911 u70 70),Z3225,Z3225⟩⟩,⟨⟨Z686,(R Z4798 u86 86),Z686,Z686⟩,⟨Z1496,(R (R Z5427 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z6316,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,Z7109,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4938 u26 26) u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5737 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,Z7343,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,Z7467,(R u65 Z19 65)⟩,⟨Z935,(R (R Z4975 u26 26) u90 90),Z935,Z935⟩,⟨(R u102 Z1906 102),Z5829,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6624,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u24 Z1090 24),(R Z5177 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2162 u44 44),(R Z6032 u70 70),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3116 108),(R Z6777 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4689,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,(R Z5347 u86 86),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6189,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6976 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4825 u26 26) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5514 u26 26) u90 90) u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2669,Z6448,Z2669,Z2669⟩,⟨Z3465,(R Z7152 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R (R Z7670 u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u24 Z971 24),(R Z5038 u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2001,Z5865,Z2001,Z2001⟩,⟨(R u113 Z2955 113),Z6660,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4174,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1179 u88 88),Z5211,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6067 u70 70),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4757,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1426,(R Z5372 u86 86),Z1426,Z1426⟩,⟨(R u49 Z2514 49),Z6212,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7000 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4879,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1654 u88 88),(R (R Z5540 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2738 113),(R Z6522 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3546,Z7190,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z7730 u116 116),(R u1 Z100 1)⟩,⟨(R u24 Z989 24),(R (R Z5081 u86 86) u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2055 u36 36),(R Z5964 u68 68),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6711,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4272 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1197 24),Z5265,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2343,(R Z6095 u70 70),Z2343,Z2343⟩,⟨Z3210,(R Z6897 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R Z4784 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,(R Z5411 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2540 113),(R Z6268 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R Z7050 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z768 15),Z4900,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1736 u36 36),(R (R Z5580 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2791 102),(R Z6560 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3616,Z7255,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3858,(R Z7832 u104 104),Z194⟩,⟨(R Z1072 u86 86),(R (R Z5109 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z6002 u68 68) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R Z6737 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z460,(R (R Z4409 u26 26) u90 90),Z460,Z460⟩,⟨(R Z1283 u90 90),(R Z5326 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2370 u38 38),Z6148,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3229,(R Z6917 u70 70),Z3229,Z3229⟩⟩,⟨⟨Z691,Z4805,Z691,Z691⟩,⟨Z1502,Z5432,Z1502,Z1502⟩,⟨(R u113 Z2576 113),Z6328,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3380,(R Z7115 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4945 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1800 100),Z5744,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),(R Z6590 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,Z7356,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R Z7616 u104 104),(R u65 Z24 65)⟩,⟨Z949,Z4988,Z949,Z949⟩,⟨(R u102 Z1958 102),(R Z5839 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2912,(R Z6632 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z3984,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1094,Z5186,Z1094,Z1094⟩,⟨(R Z2210 u44 44),(R Z6038 u70 70),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3126 63),(R (R Z6822 u68 68) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4735 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1399,(R Z5351 u86 86),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6195,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6981 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4838,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5518 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2673 u36 36),Z6460,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3491,(R Z7157 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z7682 u116 116),(R u1 Z43 1)⟩,⟨(R u24 Z976 24),Z5043,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2022,Z5882,Z2022,Z2022⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨Z366,(R (R Z4198 u26 26) u90 90),Z366,Z366⟩,⟨(R u24 Z1185 24),(R (R Z5222 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6072 u70 70),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3185,(R Z6873 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u108 Z595 108),Z4765,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1430,(R Z5394 u86 86),Z1430,Z1430⟩,⟨(R u49 Z2518 49),(R Z6224 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R (R Z7018 u70 70) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4884 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5561 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z6535,Z2750,Z2750⟩,⟨Z3553,Z7201,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R (R Z7751 u104 104) u116 116),(R u65 Z127 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5086 u86 86),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2086,(R Z5980 u68 68),Z2086,Z2086⟩,⟨(R u63 Z3024 63),(R (R Z6715 u68 68) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4301 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 Z1201 24),Z5289,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨Z3216,(R Z6901 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z656 79),(R Z4788 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,(R Z5415 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z6284 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7062,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z788 79),(R Z4914 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,(R (R Z5585 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2806,Z6567,Z2806,Z2806⟩,⟨Z3632,(R Z7276 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3863,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1078 24),(R (R Z5114 u26 26) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2135,(R Z6015 u68 68),Z2135,Z2135⟩,⟨Z3089,(R (R Z6745 u68 68) u116 116),Z3089,Z3089⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4418 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1341,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1341,Z1341⟩,⟨Z2378,(R Z6160 u116 116),Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R Z6930 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,Z4811,Z696,Z696⟩,⟨Z1509,Z5459,Z1509,Z1509⟩,⟨(R u49 Z2596 49),Z6344,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z7120,Z3420,Z3420⟩⟩,⟨⟨(R Z886 u26 26),(R Z4949 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z5752,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,⟨Z2855,Z6596,Z2855,Z2855⟩,⟨Z3670,Z7387,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7640 u116 116),(R u65 Z30 65)⟩,⟨Z960,Z5009,Z960,Z960⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5846 u106 106),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3994 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1130 24),(R Z5196 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2217 108),(R Z6052 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3138 63),(R (R Z6832 u68 68) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4743,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,(R Z5360 u86 86),Z1403,Z1403⟩,⟨(R Z2475 u44 44),Z6200,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3265 63),(R Z6986 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4854,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5526 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),Z6472,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7170 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z7691,(R u65 Z70 65)⟩,⟨Z980,Z5050,Z980,Z980⟩,⟨(R Z2028 u104 104),Z5922,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u26 26),Z6695,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4256 u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1189 24),(R (R Z5230 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2303,(R Z6079 u70 70),Z2303,Z2303⟩,⟨Z3195,(R Z6883 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4770 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1440,(R (R Z5400 u86 86) u106 106),Z1440,Z1440⟩,⟨(R u113 Z2526 113),Z6236,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z7023 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4888 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u38 38),(R Z6543 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3578,Z7236,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3817,Z7758,(R Z139 u68 68)⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨Z2104,(R Z5991 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R (R Z6721 u68 68) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4316 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1205 24),Z5310,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2354,Z6128,Z2354,Z2354⟩,⟨Z3221,(R Z6907 u70 70),Z3221,Z3221⟩⟩,⟨⟨Z671,(R Z4794 u86 86),Z671,Z671⟩,⟨Z1481,(R (R Z5420 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2548 49),Z6308,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z792 79),Z4926,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1786 u36 36),Z5640,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),Z6572,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,Z7292,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1082,Z5146,Z1082,Z1082⟩,⟨Z2144,(R (R Z6020 u68 68) u116 116),Z2144,Z2144⟩,⟨(R Z3096 u44 44),(R Z6752 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4550,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1364,(R (R (R Z5336 u26 26) u86 86) u90 90),Z1364,Z1364⟩,⟨(R u102 Z2389 102),Z6165,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3248 127),(R (R Z6939 u70 70) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,(R (R Z4815 u26 26) u90 90),Z707,Z707⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6420,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z7126,Z3437,Z3437⟩⟩,⟨⟨Z906,Z4955,Z906,Z906⟩,⟨Z1891,(R Z5820 u106 106),Z1891,Z1891⟩,⟨(R u24 Z2872 24),(R Z6604 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3689,Z7428,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27650 ok27650)
