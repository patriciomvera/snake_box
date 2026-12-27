import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 11745419407) (lf 95663149137960) (lf 11745419407) (lf 11745419407)) (node (lf 103366625961301253300994070) (lf 1008908577555447866) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641320629) (lf 738671711876186120) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624369291) (lf 1008911876090257472) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 123151745450024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034196186) (lf 963883583377424462) (lf 15034196186) (lf 15034196186)) (node (lf 16980598971) (lf 990883188493221926) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376969) (lf 1008911876090232848) (lf 12416376969) (lf 12416376969)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 12819136607) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 1044926379995103270) (lf 17249050865) (lf 17249050865))) (node (node (lf 1351843) (lf 1116992771199516700) (lf 1351843) (lf 1351843)) (node (lf 1495254455082893380) (lf 136351522422860) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 139104127639725) (lf 91265841168422) (lf 139104127639725) (lf 139104127639725)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 32439284424723) (lf 837769590141796392) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769429) (lf 1008916280579457088) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 8117333079141820743688) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 12079923216) (lf 11745222791) (lf 11745222791)) (node (lf 12953526453) (lf 1135039055815114792) (lf 12953526453) (lf 12953526453)) (node (lf 106390194929471084095537184) (lf 1117012567778066522) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658288700) (lf 101166076100664) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 138546787287056) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 1080959575597416494) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454227497) (lf 122605479100436) (lf 62129454227497) (lf 62129454227497)) (node (lf 3318163) (lf 990893079266000952) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 1008911876090232860) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079625) (lf 1117015864970772576) (lf 16175079625) (lf 16175079625)) (node (lf 16175194287) (lf 1099000916973879352) (lf 16175194287) (lf 16175194287)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273753084066) (lf 105558217064488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733373595) (lf 8855365002464456196160) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077753) (lf 90169886310420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 109962840096784) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 7896071249239915102252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 981902372551442508) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 129753378816060) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 109962705862684) (lf 221207) (lf 221207)) (node (lf 128106595147973) (lf 1135007173736103990) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465800) (lf 93469494992938) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277077) (lf 1062970465587003452) (lf 3277077) (lf 3277077))) (node (node (lf 90068884532267570048622626) (lf 123151745384476) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102158438020456222074355730) (lf 9298023804341949300790) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175177961) (lf 1044957722250641476) (lf 16175177961) (lf 16175177961)) (lf 3408207))) (node (node (node (lf 1122313) (lf 105557411520528) (lf 1122313) (lf 1122313)) (node (lf 1098979476296204436) (lf 136352864600104) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718605901) (lf 9298140903429819285568) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812360888) (lf 9002956945263654748180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147925125) (lf 131953475846160) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 98967724130350) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1008926169741606996) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 990902979702521930) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 105565196386332) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 981890283963367488) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 12819136600) (lf 16846250187) (lf 16846250187)) (node (lf 3195179) (lf 1062960569982320714) (lf 3195179) (lf 3195179))) (node (node (lf 59927477723179) (lf 1135030259721961500) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734814781461) (lf 7600923351756606799930) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1044957723190165586) (lf 16846315731) (lf 16846315731)) (lf 3277145)))) (node (node (node (node (lf 548869) (lf 3309923) (lf 548869) (lf 548869)) (node (lf 131403384971407) (lf 1116988373152940072) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 9150512904345811009594) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 801730902752641032) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11543855236) (lf 131948912214083) (lf 11543855236) (lf 11543855236)) (node (lf 9076653868811560468630) (lf 1008923970718318632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16913268957) (lf 1117005970708299854) (lf 16913268957) (lf 16913268957)) (node (lf 16846250171) (lf 828755800930844714) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458889) (lf 13422395408) (lf 12416458889) (lf 12416458889)) (node (lf 1613893) (lf 927851486078681134) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 882780300131205128) (lf 15638257831) (lf 15638257831)) (node (lf 17249018081) (lf 1044936275599523896) (lf 17249018081) (lf 17249018081))) (node (node (lf 125906229502117) (lf 927843783054671900) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322848423038629232654) (lf 1080977172347093070) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080994218402152620) (lf 93464864194602) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3326269))) (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (node (lf 11289920815357227327522) (lf 100061195714600) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1549304248956297302) (lf 927847081589702720) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577880247) (lf 8117450172732132589576) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 13422100496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1531963) (lf 864790096044884012) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 1135030264822464608) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245789) (lf 101166076330040) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 981886983751221386) (lf 100059182333980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768159698950) (lf 9150593962542034059310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004648) (lf 945837291984273428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3383707) (lf 9003002001051137835064) (lf 3383707) (lf 3383707))) (node (node (lf 1035923583015338118) (lf 13422395420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16107962568) (lf 1135043457619820664) (lf 16107962568) (lf 16107962568)) (node (lf 16040911023) (lf 127558314950716) (lf 16040911023) (lf 16040911023)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740181) (lf 981890277923356712) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 981890277923520576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445950943288) (lf 1098968478964940820) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 963865983540641808) (lf 12013756563) (lf 12013756563)) (node (lf 33539064438813) (lf 963880282963492908) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 1135026961187029068) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 945863684893851716) (lf 974959) (lf 974959))) (node (node (lf 778255) (lf 98967723819036) (lf 778255) (lf 778255)) (node (lf 128106595147913) (lf 102266661666874) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 12819136572) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 8117513256112264724548) (lf 3391773) (lf 3391773))) (node (node (lf 96218878664843) (lf 113255335444508) (lf 96218878664843) (lf 96218878664843)) (node (lf 981902380672499858) (lf 1135017069474971702) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105585) (lf 945864779774967878) (lf 2105585) (lf 2105585)) (lf 3162451))) (node (node (node (lf 1188972292462395396) (lf 10939367452) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 30239992635415) (lf 117653516156968) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 9150666030031676768320) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410180968632) (lf 9003001981259928535060) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 100061195714576) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1135006073821823022) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1080987063388209236) (lf 15906676933) (lf 15906676933)) (node (lf 9445859000902036996286) (lf 990907377749033042) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 12080283676) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1135012671294242880) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 122610311790684) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 9003002015344788996178) (lf 3391789) (lf 3391789))) (node (node (lf 15906218155) (lf 864785690750451752) (lf 15906218155) (lf 15906218155)) (node (lf 51133264076821) (lf 8855301948771138011194) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306159701) (lf 127550328922200) (lf 66528306159701) (lf 66528306159701)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817455) (lf 105565196386344) (lf 16174817455) (lf 16174817455)) (node (lf 1108007568553951430) (lf 1135009369000935482) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004498612) (lf 909817293809729544) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171471) (lf 102258473926672) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 1008926169741606952) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 123158724870228) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 909820594223661098) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101165137297544) (lf 131954818023440) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681115943859833552900) (lf 95663149383726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 74773166751752) (lf 16577781927) (lf 16577781927)) (node (lf 17248821441) (lf 7748515317645549535288) (lf 17248821441) (lf 17248821441))) (node (node (lf 8412526040113556504708) (lf 1116994970222805020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714443) (lf 119858847760468) (lf 16040714443) (lf 16040714443)) (node (lf 7584211047) (lf 882810542271004722) (lf 7584211047) (lf 7584211047)) (lf 3440961))) (node (node (node (lf 1122437) (lf 3228021) (lf 1122437) (lf 1122437)) (node (lf 100617462112403) (lf 864793387331960872) (lf 100617462112403) (lf 100617462112403)) (node (lf 104575551798932480008470554) (lf 1008911876090331200) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9150697582724241866934) (lf 1044909887320686600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 149535729000456) (lf 123151745089552) (lf 149535729000456) (lf 149535729000456)) (node (lf 94905178124558541550600218) (lf 1008905284121002028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 113255335444556) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 1098979475154960440) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 5100601372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 837769598329110582) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 1044916484390510612) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 107758045659196) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999399) (lf 123158724870172) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026200147) (lf 9150422830154240180278) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856946281) (lf 909834883244310596) (lf 62129856946281) (lf 62129856946281)) (lf 3162443))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 1135012667535654952) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 1135012667535818816) (lf 1810525) (lf 1810525)) (node (lf 113643749955257345633878072) (lf 8117450179329202356244) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46731190509587) (lf 1135002771930857488) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723839311917) (lf 1080958476085788716) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1135043453861691468) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 1062957275205697604) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 927837185984806940) (lf 1319055) (lf 1319055)) (node (lf 15638012041) (lf 1080966177230815290) (lf 15638012041) (lf 15638012041)) (node (lf 8255266859) (lf 122608701177924) (lf 8255266859) (lf 8255266859)) (node (lf 3440927) (lf 990899676335767620) (lf 3440927) (lf 3440927))) (node (node (lf 129204227498123) (lf 119852807913500) (lf 129204227498123) (lf 129204227498123)) (node (lf 51133264076883) (lf 1008906378532257846) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 111057050468426) (lf 7852679219) (lf 7852679219)) (lf 3293523))) (node (node (node (lf 1138699) (lf 105557613084712) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 136347495530536) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 13422461004) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 801732004143317030) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 102260219002896) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705601568) (lf 837765193303277614) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369543845) (lf 1135039055815114836) (lf 15369543845) (lf 15369543845)) (node (lf 8658067521) (lf 127554355527768) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830161) (lf 131953475846172) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 131954818580592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930637) (lf 129755191214188) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 1062970465587003480) (lf 3162419) (lf 3162419))) (node (node (lf 1941677) (lf 1135001672419213352) (lf 1941677) (lf 1941677)) (node (lf 64327672045637) (lf 927851486883987514) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 1044957723861254236) (lf 66528306045013) (lf 66528306045013)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1335429) (lf 1335429)) (node (lf 131954281660588) (lf 123157382692904) (lf 131954281660588) (lf 131954281660588)) (node (lf 9076798001593970114710) (lf 109964048302144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1044925282631090184) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 123151744991248) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297269) (lf 1080987063388209192) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827023) (lf 1008923977697722454) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 1098971778573565994) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 138546787221520) (lf 3959660571) (lf 3959660571)) (node (lf 1026930679425286276) (lf 1135002771931103278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 105014367518740) (lf 66528037642343) (lf 66528037642343)) (node (lf 3219847) (lf 8560181064089500958776) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 927847081589604380) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 138550545711188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 1044957721042681906) (lf 7449731119) (lf 7449731119)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 102816619585683) (lf 1080966172666970152) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 927847081992372288) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440295481) (lf 90169886081044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422773267) (lf 98967589584912) (lf 3422773267) (lf 3422773267)) (node (lf 855786745484361882) (lf 837764093791649836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942187) (lf 123151745450060) (lf 942187) (lf 942187)) (node (lf 1139548161054703836) (lf 115459727441980) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270363) (lf 123151745089564) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 100067638411318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 1099000914557960212) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457297) (lf 1062960569982206012) (lf 3457297) (lf 3457297))) (node (node (lf 1333122667058085896) (lf 113254932774940) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 102158438020456222141603906) (lf 864791189650931766) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723048) (lf 990899676537126980) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 117661166649384) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555816989) (lf 9298122889031309770816) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283625) (lf 945837291514511380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243039678052057092) (lf 13423247376) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564735) (lf 837768498414829614) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 981902372551442516) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 1044943976207810630) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1116988373152940060) (lf 1269903) (lf 1269903)) (node (lf 43435877294091) (lf 105565196484672) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726091) (lf 111061681037386) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 9003002007648207601732) (lf 3211559) (lf 3211559))) (node (node (lf 8633913991695816810658) (lf 138546787287068) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995625029) (lf 9150593966940080570422) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547)) (lf 3424599))) (node (node (node (lf 1400971) (lf 105558217089088) (lf 1400971) (lf 1400971)) (node (lf 135802102669479) (lf 1080977167783411752) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718491165) (lf 131954818023500) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255135803) (lf 891803996690890790) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 927847081589604368) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 900825490267832366) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 9298276025712291807322) (lf 7986815079) (lf 7986815079)) (node (lf 8657969249) (lf 1062970469345230940) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 864791188308672540) (lf 15101075617) (lf 15101075617)) (node (lf 59928551710789) (lf 12080283724) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 134151425392735) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359031) (lf 9003056064037875679324) (lf 3359031) (lf 3359031))) (node (node (lf 11142328850567594852366) (lf 864786790262095912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974708232082422267924) (lf 1135017069743407162) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724918087124272316500) (lf 1062977070374420584) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 16040452263) (lf 981880382318559272) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1080966172667117626) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 7231790284410349322248) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624500363) (lf 1116998268757737507) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 131948912214056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295962) (lf 981897981886939214) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846315739) (lf 1044926384021766182) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805747849) (lf 1080969471201902608) (lf 10805747849) (lf 10805747849)) (node (lf 1630403) (lf 8855301942174068244526) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 666607518017028104) (lf 16040927463) (lf 16040927463)) (node (lf 17249050849) (lf 7453313361573549899818) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 864793387331960860) (lf 1368227) (lf 1368227)) (node (lf 1495254456089550922) (lf 138550545711180) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 139104396091621) (lf 1004423674323501094) (lf 139104396091621) (lf 139104396091621)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 63225878470707) (lf 864791188308672552) (lf 63225878470707) (lf 63225878470707)) (node (lf 12691900407449987498068) (lf 1080973874617516096) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712130775) (lf 8117369107938839773192) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 100059182333968) (lf 13892706439) (lf 13892706439)) (node (lf 16711622837) (lf 1135043453861691432) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695200) (lf 1135026966287581274) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672121417788) (lf 882806693040783416) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 94560953106460) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 1116988373153251374) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 882786897200971796) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326211) (lf 1098979471933505592) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 1080969471201902620) (lf 127005338427527) (lf 127005338427527)) (node (lf 15034073288) (lf 1135030263480287328) (lf 15034073288) (lf 15034073288)) (node (lf 16040943823) (lf 111057050353724) (lf 16040943823) (lf 16040943823)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 927847081589604392) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139035) (lf 9150512907644345892928) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528305946681) (lf 990882087907852308) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161191059) (lf 95662612267024) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026797) (lf 8265006130714777223212) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 1008923970718318668) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 134151425392700) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 94563100622876) (lf 221199) (lf 221199)) (node (lf 110514274869385) (lf 864793395116638266) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621449416) (lf 105015307173938) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293461) (lf 1099005860212703292) (lf 3293461) (lf 3293461))) (node (node (lf 90068884478223274941366282) (lf 131948912148508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 109963377279030) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974509) (lf 1062957271447494724) (lf 1974509) (lf 1974509)) (lf 3457359))) (node (node (node (lf 22541129293831) (lf 105557613084688) (lf 22541129293831) (lf 22541129293831)) (node (lf 1499191) (lf 138551887888424) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 8855446067257749012544) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410315284664) (lf 990873288056700948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98966046916740) (lf 136351522422800) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581247) (lf 1008905284255219758) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 1080983764853276756) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 1044946175231066186) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 13423247388) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 1008911881727639616) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 11006632024) (lf 16846250155) (lf 16846250155)) (node (lf 3244331) (lf 990907372917162066) (lf 3244331) (lf 3244331))) (node (node (lf 164933992415277) (lf 1135039055815114780) (lf 164933992415277) (lf 164933992415277)) (node (lf 64327135158293) (lf 864793388674187322) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699)) (lf 3359067)))) (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 8781505959233624260750) (lf 1135002771930857512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 9298086856935755857978) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 828752500516913160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1409162) (lf 2684583952) (lf 1409162) (lf 1409162)) (node (lf 1515577) (lf 1080981565829988392) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1135020369217814606) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 93469494706218) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302433935496) (lf 13422460944) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11953940565911115702338) (lf 109962840408110) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 891787499385962504) (lf 16040911047) (lf 16040911047)) (node (lf 17249018049) (lf 1062950674377441336) (lf 17249018049) (lf 17249018049))) (node (node (lf 810742502000967812) (lf 102260219002908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12322920488879339945998) (lf 1117005969366122574) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598572) (lf 882798991828877354) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 11289920813158002606098) (lf 1008906378532012072) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 105558754033728) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 8117477194329896861704) (lf 16577781975) (lf 16577781975))) (node (node (lf 149534722342920) (lf 5100601360) (lf 149534722342920) (lf 149534722342920)) (node (lf 33539064487979) (lf 109963243782188) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 1117024662405972080) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719085) (lf 990893084097871928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 102258474024988) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393167559) (lf 9298167915131978907694) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 81370236518420) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 8707908139066776682552) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981061849222) (lf 113263120072732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 7084387493895012302902) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 129757338239036) (lf 16040714415) (lf 16040714415)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025331) (lf 1008911876090232872) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 1008911876090396736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950812216) (lf 81369766526996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 1008901980485435408) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 1008916279237279788) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 1117015860944044108) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 107763146096708) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 864786790262095900) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012101) (lf 963872586918969402) (lf 15638012101) (lf 15638012101)) (node (lf 7315742763) (lf 11006631996) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 8560235113882099269700) (lf 3473693) (lf 3473693))) (node (node (lf 129204361732267) (lf 1008919572671741980) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089988771729391762) (lf 100061195894838) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 1044943972181205062) (lf 1990771) (lf 1990771)) (lf 3195219))) (node (node (node (lf 13490004103) (lf 95660598951971) (lf 13490004103) (lf 13490004103)) (node (lf 93694038668630720082395158) (lf 119852807847976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555767837) (lf 9298239982621621616704) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 9003056024455457079316) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 1116992771199516688) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1117015860944044116) (lf 15906676901) (lf 15906676901)) (node (lf 8658067577) (lf 1044950573277577298) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 117659824472092) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 13423247436) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712141) (lf 127556167958632) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359023) (lf 9003056058540317540434) (lf 3359023) (lf 3359023))) (node (node (lf 11611234469) (lf 94563100622888) (lf 11611234469) (lf 11611234469)) (node (lf 64327403610181) (lf 9150449853951027707962) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 127558314950744) (lf 68727329415253) (lf 68727329415253)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 16174817453) (lf 13423247400) (lf 16174817453) (lf 16174817453)) (node (lf 999917328870719638) (lf 9298167921729048674362) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135041812513980596) (lf 945846090828759048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973579) (lf 105557411463184) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023593) (lf 1080983764853276712) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 131954818023508) (lf 1843423) (lf 1843423)) (node (lf 68727732019261) (lf 93469494935594) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 101165808402568) (lf 136352864600080) (lf 101165808402568) (lf 101165808402568)) (node (lf 125907571875973) (lf 1008901980485681198) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 990866691188293640) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 882806687940509752) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1135009369000722460) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 123157382692948) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 882803389875388466) (lf 7584211023) (lf 7584211023)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3277173) (lf 10000343173) (lf 10000343173)) (node (lf 133602945179827) (lf 109963645501480) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 1080969471202000960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8707854069482969071624) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 131948911853584) (lf 1204243) (lf 1204243)) (node (lf 94905178124557991190806554) (lf 1116991675178090540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827459) (lf 1008919572671742028) (lf 827459) (lf 827459)) (node (lf 1153060609606975724) (lf 107763145932860) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10478164998020239958042) (lf 113254932480028) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 118211393151111) (lf 864791196093382710) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388489) (lf 1044957719029415956) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326217) (lf 990899676335603772) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 131954818023452) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033483997203) (lf 9297996782744185028662) (lf 50033483997203) (lf 50033483997203)) (node (lf 13577380161132323242088) (lf 1004413780731969604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 101716973625493) (lf 13422395432) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555817045) (lf 8265105220901695832128) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554793) (lf 8560172037099036901396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190509573) (lf 100067638165520) (lf 46731190509573) (lf 46731190509573)) (node (lf 68723839311901) (lf 9298140892434703007788) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 963883575726997582) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 1098986072224727108) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 95663149137948) (lf 1564833) (lf 1564833)) (node (lf 1044945627757707400) (lf 1116994974249844794) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 108864470286406) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 1062957271447437380) (lf 3473695) (lf 3473695))) (node (node (lf 102816082649227) (lf 123151745450012) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369477) (lf 1080963973643927606) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 990902975072010314) (lf 7718199347) (lf 7718199347)) (lf 3342675))) (node (node (node (lf 5033517067) (lf 136350381572136) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 138546787221544) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556749) (lf 117661166649420) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615675) (lf 828753601907589158) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1135009369000722448) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 7600896323561772761134) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9003074085041038983332) (lf 1135043453861691476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658034801) (lf 129753378816088) (lf 8658034801) (lf 8658034801))) (node (node (lf 6510092321) (lf 136351522422812) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 136352865091704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930605) (lf 129753378816095) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 1098999263142838360) (lf 3227955) (lf 3227955))) (node (node (lf 15906218149) (lf 98967723819048) (lf 15906218149) (lf 15906218149)) (node (lf 51132995510293) (lf 1008916280176803898) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 1062972122370768988) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 16107700398) (lf 131953475846184) (lf 16107700398) (lf 16107700398)) (node (lf 53332287348821) (lf 927851487286640704) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 1062939681140604936) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 131948911755280) (lf 5301985295) (lf 5301985295)) (node (lf 12953526455) (lf 1117015860944044072) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1080981571735781462) (lf 1843297) (lf 1843297)) (node (lf 68727329235005) (lf 97867541217330) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 123151745450000) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 927837186387722286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243881) (lf 90169886367764) (lf 62129454243881) (lf 62129454243881)) (node (lf 3252619) (lf 945857082723811384) (lf 3252619) (lf 3252619))) (node (node (lf 88858040197222780681601030) (lf 105558753935388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101190345) (lf 1008923976355545174) (lf 15101190345) (lf 15101190345)) (node (lf 16175194347) (lf 1004413779926663224) (lf 16175194347) (lf 16175194347)) (lf 3178821))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 133603213631667) (lf 1116994970222805032) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 7896134310629814681664) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621122665) (lf 882795696850763796) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 864785690750451728) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078634) (lf 837764094328520748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106994141370981130044981282) (lf 131948912214092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609204256988) (lf 11006574652) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270359) (lf 131948911853596) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 963870387895713846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 105014501867558) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490065) (lf 120952453791804) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 5637767196) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 8265006136212335362102) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200706664) (lf 1004423676336767044) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3457357))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 828761849185206420) (lf 119860189937704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398294605) (lf 8265123235300205346880) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956283577) (lf 8117513229723985657876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981046450943836164) (lf 12080218128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532543) (lf 864790096179101742) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1080981565829988436) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 1062958374717325382) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 1135002771930857500) (lf 1564827) (lf 1564827)) (node (lf 50032947060747) (lf 927847088434823232) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906726059) (lf 122609103831114) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 9003056050843736145988) (lf 3309863) (lf 3309863))) (node (node (lf 8633859947400709554314) (lf 1117010363385823260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 9298276005921082507318) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 115455096979538) (lf 16443662515) (lf 16443662515)) (lf 3490135))) (node (node (node (lf 1663115) (lf 105558753935395) (lf 1663115) (lf 1663115)) (node (lf 100617327796375) (lf 1117005965339246632) (lf 100617327796375) (lf 100617327796375)) (node (lf 105181121531399715726983244) (lf 136352864600140) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599027) (lf 909818395200405542) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 105558753935376) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 864786791067549742) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 9150666047623862812768) (lf 7047274567) (lf 7047274567)) (node (lf 8657969217) (lf 1062977066414997608) (lf 8657969217) (lf 8657969217))) (node (node (lf 319523) (lf 100060658843676) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 119858847760460) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 860285396503117862) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424567) (lf 9003074085033454960744) (lf 3424567) (lf 3424567))) (node (node (lf 11142328850567594819598) (lf 109962840096808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 927843783054819386) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 1099005865245966440) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3473761))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 16040452239) (lf 1008901980485435432) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215052822) (lf 1116994970222952506) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 747687707224096776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11543855236) (lf 1116998268757762112) (lf 11543855236) (lf 11543855236)) (node (lf 9076653869361651925142) (lf 136347495596072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295962) (lf 1008919579651211342) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846315707) (lf 1062940782531280934) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458901) (lf 1116998268757737488) (lf 12416458901) (lf 12416458901)) (node (lf 1663171) (lf 9150449847353957941294) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 105014367420424) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 101160975827000) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 109963645501468) (lf 1400995) (lf 1400995)) (node (lf 1495254456089550916) (lf 113261777944654) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 139104396091565) (lf 1044940128051331110) (lf 139104396091565) (lf 139104396091565)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 63225610002451) (lf 109963377033256) (lf 63225610002451) (lf 63225610002451)) (node (lf 1549291054346977364) (lf 1117002671636545600) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16712130743) (lf 882780298319200264) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 102258474024976) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 783720898799976492) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450662432) (lf 1080987069293920352) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 114852675792886373586534460) (lf 909828290805055544) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 95660598951964) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1135002771931168814) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642281) (lf 891794096455729172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3416479) (lf 8560280143281303289912) (lf 3416479) (lf 3416479))) (node (node (lf 819750800901554310) (lf 1116998268757737500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16107815112) (lf 1117024661063794800) (lf 16107815112) (lf 16107815112)) (node (lf 16040943791) (lf 6376063036) (lf 16040943791) (lf 16040943791)) (lf 3342661))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 8929061900174174208146) (lf 105558753935400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 9298086860234290741312) (lf 138003407855819) (lf 138003407855819)) (node (lf 66527500640313) (lf 1044925283436396564) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 927837185984806928) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 9150449846254446313516) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 1117010363385823308) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 891820489365307460) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 1116987273641295900) (lf 188431) (lf 188431)) (node (lf 15638012103) (lf 109963646500922) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 97867541504050) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 909834882774548548) (lf 3326229) (lf 3326229))) (node (node (lf 90068884532266470469812234) (lf 136347495530524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361344659) (lf 1080973873946427446) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952553) (lf 1062972120760156228) (lf 17248952553) (lf 17248952553)) (lf 3490127))) (node (node (node (lf 22541129293829) (lf 105557411520540) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339772796967) (lf 113254932774952) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 9150593972437638709312) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933496) (lf 1062930883168370708) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237015) (lf 138550545711120) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1080962878293278766) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 1117012562409111636) (lf 15638241445) (lf 15638241445)) (node (lf 2023615) (lf 1062960573740580938) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 12080218140) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 1080969475765698624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 120959098191964) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 1062964968028831826) (lf 3309867) (lf 3309867))) (node (node (lf 11611234469) (lf 1135043453861691420) (lf 11611234469) (lf 11611234469)) (node (lf 51133264076869) (lf 7896071256936496496698) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643)) (lf 3391835)))) (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 12953444525) (lf 100067638165544) (lf 12953444525) (lf 12953444525)) (node (lf 135804116164759) (lf 1008908577555513402) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 90169080774664) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11543855236) (lf 95660598853648) (lf 11543855236) (lf 11543855236)) (node (lf 35737953558569) (lf 1117010363385823272) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 117661166649428) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 882798996459388970) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970997764232) (lf 117661166649360) (lf 87970997764232) (lf 87970997764232)) (node (lf 11953940561512599404548) (lf 1008916279371497518) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 909801897895477256) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 1098979471933276216) (lf 17248952545) (lf 17248952545))) (node (node (lf 1026915284114751620) (lf 1008908577555300380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12322920488879339913230) (lf 1135020367875637326) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 93464864423978) (lf 1957999) (lf 1957999)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 11289920815357025861650) (lf 1080963973643681832) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 963875879145537600) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 8117513223126915891208) (lf 16577781943) (lf 16577781943))) (node (node (lf 149535729000462) (lf 113254932480016) (lf 149535729000462) (lf 149535729000462)) (node (lf 67624059232299) (lf 98967589847084) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 1135039060915486832) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 1044936279626416184) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478020867438799962132) (lf 105557411561500) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127007486189767) (lf 9150666020136072118318) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 990873288258060308) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211529) (lf 9003074058645175894072) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 13422460956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 837769591349788726) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 134155384815676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 99517816152213) (lf 1080969471201902632) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 1080969471202066496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643491687329514818043960) (lf 7748515297854340235284) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161436819) (lf 1080959575597105168) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 1135017068803883052) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1135030259721961548) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 990899681167638596) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 109962840096796) (lf 1319067) (lf 1319067)) (node (lf 13490495625) (lf 981886985428484154) (lf 13490495625) (lf 13490495625)) (node (lf 7449960491) (lf 107764958658628) (lf 7449960491) (lf 7449960491)) (node (lf 3490077) (lf 8707809066472044118084) (lf 3490077) (lf 3490077))) (node (node (lf 102815948431499) (lf 1117005965339246620) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970752647314) (lf 1116992771199696950) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255348851) (lf 1044957722384859206) (lf 8255348851) (lf 8255348851)) (lf 3227987))) (node (node (node (lf 13490004101) (lf 95662008287272) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 123151745384488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 9298276011418640646208) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615731) (lf 9003074038853966594068) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237127) (lf 864793387331960848) (lf 1237127) (lf 1237127)) (node (lf 11806208975238779568160) (lf 8855256906177794457646) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 1135030259721961556) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 1098993768806121554) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 119858847760412) (lf 6509830173) (lf 6509830173)) (node (lf 129207314768011) (lf 13423247444) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930661) (lf 127554355527775) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440943) (lf 9003074072938827055186) (lf 3440943) (lf 3440943))) (node (node (lf 15906218155) (lf 1080958476085461032) (lf 15906218155) (lf 15906218155)) (node (lf 48933972254741) (lf 9298023806540972556346) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867109) (lf 129749620613208) (lf 68727597867109) (lf 68727597867109)) (lf 3178845)))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 12886327468) (lf 12080218152) (lf 12886327468) (lf 12886327468)) (node (lf 1108007568553951382) (lf 9298239979323086733370) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982748852) (lf 90169081004040) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1140973575) (lf 5100503056) (lf 1140973575) (lf 1140973575)) (node (lf 106115288719541) (lf 1117012562409111592) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827035) (lf 136352864600148) (lf 1827035) (lf 1827035)) (node (lf 70926889558125) (lf 1044928583045021738) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101165808386184) (lf 138551887888400) (lf 101165808386184) (lf 101165808386184)) (node (lf 125357748953282) (lf 1080959575597350958) (lf 125357748953282) (lf 125357748953282)) (node (lf 9076870068535266164902) (lf 1044909887320743944) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 8117450199120411656248) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 109964048203804) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714439) (lf 131953475846228) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 97862910935090) (lf 7584210991) (lf 7584210991)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 102816485367955) (lf 102259682132008) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357895706) (lf 1116998268757835840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393833) (lf 747687708029403156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 136347495235600) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 1135006073687605292) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 117653516222540) (lf 876647) (lf 876647)) (node (lf 1153060609606975708) (lf 108862657577020) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164998020038606868) (lf 5637472284) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8486466157489772093634) (lf 109963378065462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 1062930883168428052) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375377) (lf 1062957271447273532) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999369) (lf 136352864600092) (lf 57728185999369) (lf 57728185999369)) (node (lf 63227623530515) (lf 900825490804703286) (lf 63227623530515) (lf 63227623530515)) (node (lf 1657386792662171752) (lf 945863680263340100) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 113263120072744) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555817037) (lf 8855401031261475225664) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554745) (lf 8707745989688981749780) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981046450943836164) (lf 102266661453840) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 9298167914032467279916) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 1008919572671791182) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 909835987386449990) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 1008901980485435420) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1135009372759359546) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 108862657781830) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 1098986069003272260) (lf 3490079) (lf 3490079))) (node (node (lf 129204361715851) (lf 131948912214044) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327403610195) (lf 1116992771199762486) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 1044957722653294666) (lf 16577896691) (lf 16577896691)) (lf 3391829))) (node (node (node (lf 1171595) (lf 123157382692899) (lf 1171595) (lf 1171595)) (node (lf 135802102669491) (lf 981897974504865832) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995575837) (lf 119860189937740) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255332443) (lf 91270471450662) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 109964048203792) (lf 14429642899) (lf 14429642899)) (node (lf 12953526433) (lf 837765193840148526) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 8265123247394833252438) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 134151425392728) (lf 8658034785) (lf 8658034785))) (node (node (lf 1581217) (lf 138550545711132) (lf 1581217) (lf 1581217)) (node (lf 1053962173196812426) (lf 138551888347260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722466349) (lf 129757338697836) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309875) (lf 1062977062656868440) (lf 3309875) (lf 3309875))) (node (node (lf 1433647) (lf 819750793317302312) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1080973874214862906) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 16107700396) (lf 136351522422824) (lf 16107700396) (lf 16107700396)) (node (lf 66526426882133) (lf 109964048367680) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 1098968478159634440) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 138546786828304) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184567) (lf 1135030259721961512) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695256) (lf 1117010368754810966) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68726792364093) (lf 882803394505900082) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 131948912214032) (lf 6107389979) (lf 6107389979)) (node (lf 125357547602052) (lf 981880382318870574) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500754985) (lf 860278798225293332) (lf 66527500754985) (lf 66527500754985)) (node (lf 3285391) (lf 8117513249515194957880) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 963875879145439260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932169) (lf 1008926175378800730) (lf 16174932169) (lf 16174932169)) (node (lf 16175194343) (lf 1004418177973239864) (lf 16175194343) (lf 16175194343)) (lf 3195205))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 133603213598867) (lf 1135009369000722472) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 8043708263219759530048) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621122649) (lf 891802896105521172) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10134659219) (lf 98967723819024) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 900825490133614636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 136347495596108) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 120957285662780) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 136347495235612) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 1008906384169500726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461640) (lf 91270471737382) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522833) (lf 127550328864828) (lf 3522833) (lf 3522833))) (node (node (lf 32438747504683) (lf 117653516156956) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 8855301946572114755638) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194345) (lf 1044942878508122180) (lf 16175194345) (lf 16175194345)) (lf 3490125))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319140) (lf 123158724870184) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 8855419045659984740416) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238713) (lf 8560235087493820203028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039678521843716) (lf 12080283664) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 516155) (lf 109963243798574) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1117010363385823316) (lf 7852564549) (lf 7852564549)) (node (lf 2056415) (lf 1098987171736354886) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 100067638165532) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 105565196550208) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 115461540053074) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 9003074065242245660740) (lf 3424553) (lf 3424553))) (node (node (lf 8633913991695749628042) (lf 1008926169741606940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 900825491073138746) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 1004423677276291154) (lf 16577880275) (lf 16577880275)) (lf 3178841))) (node (node (node (lf 11476787339) (lf 105558753960000) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 1135020364117164072) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 138551887888460) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 945847192219435046) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659209) (lf 963875879145439248) (lf 10134659209) (lf 10134659209)) (node (lf 614467) (lf 864786791604420654) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 9298276029010826690656) (lf 7047274535) (lf 7047274535)) (node (lf 8657838145) (lf 1099005863434027112) (lf 8657838145) (lf 8657838145))) (node (node (lf 352291) (lf 100061195714588) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 123157382692940) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824868412175078228012) (lf 860288695038050342) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506487)) (node (node (lf 11745452199) (lf 95662612267048) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 102260219150394) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250566740) (lf 1099005867393450088) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 286725) (lf 286725)) (node (lf 96218744414351) (lf 1080959575597105192) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 1135009369000869946) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028021) (lf 765702105733611528) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1130628) (lf 1135012667535654947) (lf 1130628) (lf 1130628)) (node (lf 9076653869361651826838) (lf 138546787287080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913244378) (lf 1080977173689270350) (lf 16913244378) (lf 16913244378)) (node (lf 16846250203) (lf 1098969579550310438) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416360585) (lf 1135012667535654928) (lf 12416360585) (lf 12416360585)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 90169081061384) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 990893079265771576) (lf 17249018097) (lf 17249018097))) (node (node (lf 1466531) (lf 102259682131996) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1008919578309034062) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1098983323579875366) (lf 139104127590573) (lf 139104127590573)) (lf 3178813))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 63225878437907) (lf 100060658843688) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549304248486510676) (lf 1135017070146060352) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577880279) (lf 990866690986704904) (lf 16577880279) (lf 16577880279))) (node (node (lf 927837190347636870) (lf 105557411561488) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1116998273120780468) (lf 819754099771097132) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821469) (lf 1117015866312949856) (lf 17248821469) (lf 17248821469)) (node (lf 139105067245805) (lf 945857087824085048) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 12079923228) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 8855446057362144362542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 909808494965243924) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3482023) (lf 8707854095871248138296) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531652258) (lf 1135012667535654940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16107962574) (lf 1135039059573309552) (lf 16107962574) (lf 16107962574)) (node (lf 16040911055) (lf 122610311200828) (lf 16040911055) (lf 16040911055)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 963875879145439272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 963875879145603136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445950943320) (lf 1062939681945911316) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161207443) (lf 95663149137936) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 9298023798844391161900) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 1008926169741606988) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 909834887874822212) (lf 1007727) (lf 1007727))) (node (node (lf 516111) (lf 1135001672419213340) (lf 516111) (lf 516111)) (node (lf 13490512009) (lf 102266661601338) (lf 13490512009) (lf 13490512009)) (node (lf 8255283307) (lf 105015709827128) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 945863679793578052) (lf 3375389) (lf 3375389))) (node (node (lf 102816082665643) (lf 138546787221532) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970954113218) (lf 1117002670965456950) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974505) (lf 1098986074036666436) (lf 1974505) (lf 1974505)) (lf 3539279))) (node (node (node (lf 1188959098322862084) (lf 5100560412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 65424767508531) (lf 5637767208) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555767885) (lf 9298167925027583557696) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153058410315186360) (lf 1098959680724205588) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691175955) (lf 864791188308672528) (lf 3691175955) (lf 3691175955)) (node (lf 1564855) (lf 1116991675312308270) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1135026961187029076) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 115459727491154) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 113261777895452) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 1116998272784728128) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 120957285687388) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 1098993765584666706) (lf 3326251) (lf 3326251))) (node (node (lf 1417387) (lf 98967589584936) (lf 1417387) (lf 1417387)) (node (lf 64327672078421) (lf 8265006138411358617658) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 120952655151192) (lf 2007157) (lf 2007157)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 16174669997) (lf 102266661453864) (lf 16174669997) (lf 16174669997)) (node (lf 135804116066455) (lf 1080966172667183162) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863540) (lf 882795696045457416) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1409156) (lf 12079824912) (lf 1409156) (lf 1409156)) (node (lf 66524816023607) (lf 1135024762163740712) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 119860189937748) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 891806195714146346) (lf 2072701) (lf 2072701))) (node (node (lf 101165808402580) (lf 123158724870160) (lf 101165808402580) (lf 101165808402580)) (node (lf 11953940565910645915652) (lf 1135017068938100782) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 945830694914506760) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 7305793459875714990136) (lf 17248952513) (lf 17248952513))) (node (node (lf 1026919682161262724) (lf 1080966172666970140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893198023) (lf 117659824472148) (lf 13893198023) (lf 13893198023)) (node (lf 7584211051) (lf 1004423674591936554) (lf 7584211051) (lf 7584211051)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 102816619602099) (lf 1135007169977434152) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961290) (lf 981890277923455040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577650871) (lf 990866690986934280) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 5637472272) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 94905178124558541550665754) (lf 98967589912620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1135043458961997944) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 1062950678135930936) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164982626875818004) (lf 13422100508) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023060679) (lf 9298276001523035996206) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 1004423673115541524) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260681) (lf 909834881834975292) (lf 3260681) (lf 3260681))) (node (node (lf 31338833174537) (lf 119860189937692) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757764691) (lf 837769591886659638) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573477) (lf 1116998268757737512) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 1116998268757901376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445145505848) (lf 882786896731209748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220629) (lf 1116988373152940048) (lf 1220629) (lf 1220629)) (node (lf 35738221912093) (lf 1008900880974118956) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 1135039055815114828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 1044942876696182852) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 95662612267036) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 1008908583192756282) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255266891) (lf 107763146154052) (lf 8255266891) (lf 8255266891)) (node (lf 3522845) (lf 9002956971651933814852) (lf 3522845) (lf 3522845))) (node (node (lf 129205167038635) (lf 1135020364117164060) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056095482002) (lf 9298086854736732602422) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 945866978798223434) (lf 7852679251) (lf 7852679251)) (lf 3277139))) (node (node (node (lf 109960357789828) (lf 105557411561507) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 131948912148520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 113263120072780) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615723) (lf 765703207124287526) (lf 8389615723) (lf 8389615723))) (node (node (lf 1499287) (lf 102259682131984) (lf 1499287) (lf 1499287)) (node (lf 96718788228421268288241696) (lf 9297978763947629002798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 1117024657037197396) (lf 16443547813) (lf 16443547813)) (node (lf 8658067553) (lf 120957285662808) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346513) (lf 123157382692892) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 123158725558368) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722662989) (lf 127558315442280) (lf 62129722662989) (lf 62129722662989)) (node (lf 3506479) (lf 1044956066809086040) (lf 3506479) (lf 3506479))) (node (node (lf 1417381) (lf 1116987273641295912) (lf 1417381) (lf 1417381)) (node (lf 64327403610133) (lf 109963645648954) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 1044956066809110620) (lf 68727597867093) (lf 68727597867093)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 16107552940) (lf 12080283688) (lf 16107552940) (lf 16107552940)) (node (lf 1108007568553853078) (lf 9298276008120105762874) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 990882087102545928) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 5637373968) (lf 3154255887) (lf 3154255887)) (node (lf 12416639157) (lf 1135026961187029032) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 138551887888468) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 1062942981554536490) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 5637767184) (lf 1269787) (lf 1269787)) (node (lf 109964384813188) (lf 1116988373153185838) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908841) (lf 1062924286098661384) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 9002893914660080746552) (lf 3195139) (lf 3195139))) (node (node (lf 56628540153895) (lf 105558217064476) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893165199) (lf 136351522422868) (lf 13893165199) (lf 13893165199)) (node (lf 7449960495) (lf 1004423675128807474) (lf 7449960495) (lf 7449960495)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 133603213615283) (lf 1008908577555300392) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825607806998102042) (lf 1135012667535753280) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528440295513) (lf 828752501322219540) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 138546786926608) (lf 5570207763) (lf 5570207763)) (node (lf 138001260044443) (lf 900822191598682156) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 119852807913548) (lf 942183) (lf 942183)) (node (lf 1153060609606910172) (lf 111061680865340) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10478164998020239958036) (lf 119852807553052) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 7896134315035445444742) (lf 100067638345782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 1062972117538930708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408145) (lf 990902974870536252) (lf 3408145) (lf 3408145))) (node (node (lf 1333122668064743462) (lf 138551887888412) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 63228026183699) (lf 864791189114060854) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200723052) (lf 107758515585092) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342667))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 13422460968) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057755) (lf 9150548936441364922432) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456441) (lf 9002893894868871446548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243039678521843730) (lf 105565196386320) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11658900736126696767532) (lf 9298276000423524368428) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7047258181) (lf 1080977167783460942) (lf 7047258181) (lf 7047258181)) (node (lf 2105535) (lf 108862657724486) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1080959575597105180) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 109964049154112) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 111063493541962) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 8560280149878373056580) (lf 3162407) (lf 3162407))) (node (node (lf 6862972516324592599178) (lf 136347495596060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972369429) (lf 9298140897932261146678) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 1062972121162809418) (lf 16846332147) (lf 16846332147)) (lf 3408215))) (node (node (node (lf 1269899) (lf 105558217064483) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 1008919572671741992) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 123158724870220) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255266907) (lf 882796797436133414) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 105558217064464) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231119008) (lf 8264979110216524578862) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 9298167939321234718810) (lf 7449944167) (lf 7449944167)) (node (lf 8658034753) (lf 1044956070835716188) (lf 8658034753) (lf 8658034753))) (node (node (lf 1843361) (lf 837769590141796380) (lf 1843361) (lf 1843361)) (node (lf 51132458688581) (lf 113261777895500) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 134153237725300) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326259) (lf 1099008059235991640) (lf 3326259) (lf 3326259))) (node (node (lf 25841409253391) (lf 837765192095219752) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1117002671233892410) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681428) (lf 1062977062656868447) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 138550545711144) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 963880284305670208) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130803) (lf 747672310840082440) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 95660598951952) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 1117024657037197352) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 1008926176720978010) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852675792889672658419804) (lf 1044932981091532850) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 136347495596048) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1008901980485746734) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1004396185324437524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293443) (lf 9002956965054864048184) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 981890277923356700) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079631) (lf 1080987067951743072) (lf 16175079631) (lf 16175079631)) (node (lf 16175194319) (lf 1004423675531460664) (lf 16175194319) (lf 16175194319)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 6863008549520194945170) (lf 109964048203816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139083) (lf 8265069192104676802624) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077785) (lf 945846091634065428) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403094675) (lf 864786790262095888) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 864785691555921964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 138546787287116) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 127554355527740) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 138546786926620) (lf 778273) (lf 778273)) (node (lf 13490512069) (lf 1116992775226589238) (lf 13490512069) (lf 13490512069)) (node (lf 1117020816129425608) (lf 105014770303018) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178773) (lf 134148203937852) (lf 3178773) (lf 3178773))) (node (node (lf 90067113590792198824411146) (lf 119852807847964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102158438020455122562727954) (lf 9150449851752004452406) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974511) (lf 1044942872669577284) (lf 1974511) (lf 1974511)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098977826827436180) (lf 131954818023464) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51133398294557) (lf 9150566950839874437184) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315284712) (lf 8707809040083765051412) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147925139) (lf 123157382692880) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 98967724064814) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 1135024762163740756) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 111061680980042) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 102266661453852) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 963875885453852736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 115459727548498) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 990902974870650954) (lf 3162411) (lf 3162411))) (node (node (lf 1417261) (lf 1135026961187029020) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 864793388137316410) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243)) (lf 3211609))) (node (node (node (lf 13624270987) (lf 1008911876090232867) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 117653516222504) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553499295962) (lf 113263120121934) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599003) (lf 91270471680038) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416376981) (lf 981890277923356688) (lf 12416376981) (lf 12416376981)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 9298276037806919712880) (lf 7449927751) (lf 7449927751)) (node (lf 17249050873) (lf 1099008062457282668) (lf 17249050873) (lf 17249050873))) (node (node (lf 417827) (lf 1080963973643681820) (lf 417827) (lf 417827)) (node (lf 1495245658989871172) (lf 131953475846220) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 139104396091627) (lf 882810541465698342) (lf 139104396091627) (lf 139104396091627)) (lf 3522871)) (node (node (lf 11745452175) (lf 927837185984806952) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151174) (lf 963872580610654266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028083) (lf 1099008066416705644) (lf 139104933028083) (lf 139104933028083)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa40cd80071cee060c284853d068a021c00e807b03521d6c49940078b8e00b4003419b83be00b421b87d50ec61c6c3b98eb31d9e35440148fad0aa2066c73b84c3125e249449983450eb7080c1cc44c380f6021a0cdc02d086e077c0cd4007800e00043ad819d1d8a13d426147bb830e09447c4475b8012001c0008501033a0c943ad87af8fe61eba394cfb70ebd1a5636685b910aa18ee42b881e8c6b211c3d845f58e2a1e9a2e6c007000213f40ce4551800e00142a842638f4e211c4064147812e02640a1813d005a00ac0148009000e000c25a8147011e021c0ef807900f6098c2e6855303861d9439087b506c20d94231812f070a1d2c41387ba8b9b07c4772426383e23a5a0dfc1f11de5051e0df84b504c6025c04c8029011e021c0ef8079028e153618080291f3e3a643ea87610e321ea43ab8fbb1db9051e25a8029010e01e403d814709ef152c2a48e90828f00a40438079011e077c0df8301096a098c04b8099000e000c0a387150ebe1e9c0e187570a99051e27b869904c6134c032880d105a3ef4014808700f2023c0ef84b504c6025c00380030c7e051c0e18e92828f098c2698029011e077c27b8699102a18fc2be808700f612d40328143027a00ac3b1871b100e051c42a87290e8e04bc1bd8ede89ef00a40438079011e077c25a8263012e01940a1813d005604b43a3872910aa3a2c2a587d509ee13e6423875e89ef001c00184f7028e201c38d876303863a2a27bc82d101a134c29484b709ee13e434a85f4828f205440684d30c6a051c2bc852709ee1a520a3c6350c76134c0a481470012001c2d885190d9a173425d41bf896a00b401481bf18133b440f8808e837f026404b82630a2e12d47468569037e00b473b8183005638ec6a6806500520024001808f010e077c759843703ce0084012807700f6152c3ea8ec70ebe1d843b287150e321c84406882d0f521ed43ab836106ca3b141bd842b0a263b347d58ed301c6121c12882570c06181c3548e9d05723a8c2678ecb0556159c322839518113eae26986991f563ef629484b70be93eae31f8eca9d1b15a474684f29f3b00840714e8d805a00ac71d80290012000c047808703be10dc010807b0a961f5476387650e421ed41b0836506f610ac76684870c16038a407c7af0a521c8440847d5800e000c2a581c28f9f03c40b247878e3a1f3a3abc00900021c9e27d83248c6f14a438c880e84c7025c04c8029096a3e6c31b82631f620fe2131c1df00521c947d782628e4b0c0401680290012001c00280030982138c2748efb1f56152c0e180870ec61d94010807b0e361c8477187cd0f6a0d942158317079a0cfc7758ef11db2173c1ea83fd077918de04c8097037e3e6c0ef84b5005a00ac0148009000e000c0008e771c763b3c21b85090b8e07c4768854b03861d8438c87a90c6e14ec29e83451d8a3b2c19183fb07fa3b2418380c301c60f2c15186010bca097231bc02d0122026404b81bf1f3612d421b81df000e000c0f88ed10a96070c3b287210f6a1d7c38a88151cee3b3c28481831d6635346a88029001213447d686990afa021c00e807700f606ac763836506f610ac766848101de12a40b245518556174411644af8e321ea20dfc09700ca026401680290012001c00081bf095e13f40ce875b0e421ebc19284b5011e10dc180808700f215367dd8e8e898b0604129818a895f00b401484b5011e0fe47d8843783ce3a321fcc1e71d290e06180831a837f025c0328149028e050c09e802d0056001c00180011f3a10dc27e819d0eae1d6438a87190fda20343b087cb038606fc25784b90a9615342a885530a4e14a437985b7103e208441287290e4a1c9c3f188550e921ee43ea87fb0d9a04b409783810c3218dc31a82cd07f110de7ce809700ca00a421b84b51f36066c1318faf005a001c00180010b8e07c4768854b03861d8438c8759033a13d42808ec509870d1429e4263805a00a4767824986020c720cdc02d0056001c00180010982131426884c309c6137c7d68e9d1c763acc76880c10a961a640e1875f0ec21c5438c8787105a1d640cd819d04c612dc123824905523a8c2fa828f05ad130e261802d0052001c00180011d9e07c477d854b03861d8438c8759033a140476c8fbb867e0c5a7dccfa70ec93ede42388149f6b1bb42dc4fb390921d6221bcf9d012e01940168029000e000c0008437033a1d6438c8761037e0aac25a8ebf1d663ec62718fae896b07bc7cd4437805a001c0028003096a12dc27a850103861d8c38d87731f3607bc21b82ab04593ebe180834b06313eb627084e31da53eae7678efd1f3f0c04276831c886f3afc75984e31d6a0d042e3853c87f33e7c25283f9086e11ea7d4c0c101c53e9e39087b4831b06040c64fa58ee63e8e41c8762832306040c84fa189fa14a27cfc1490286002400283c1077a117c21a46958292051c34a86910d993e760ef8f9b8052023a7ccc0c301c53e5e0588f958ff61ce641387389f2703d407c802681e703dc07980269f2303b407580269f1f025c0574f8d80ba06aa178c2db05e118563fd87270e7202b2124c2490182090a307c6150982183a7c5cf8b07a20f947884f8b9e260f6478d4f898182176c1214f878dae1b3c0e682be9f0b015402c81649f0700f418e4f818072038a7bfc3d307ca396a7bec17305dd) (q (ReplayFast.packedGroup 6 0xce219ac30306690cde181833686e70c141b94375860a0dd21e6c3070799104624b84108827125c20944ab892612aa227c495089d112e24a844a88931254224444d892a1132832c30320d113ae14f906483e713ac0f9501b860e406a7e9c4ef1fa53fd60c08ff48d73125c35c4807830e201a38dc2e70e353ec601e8fb084ef060c13b507f80823e7a83ec055035141ee7c681ab0a120d4a83cc02f061d1d7641f875ca06f03c481b810c8fb71ffc3ed477b907e1dea83bc1c7057141d62fc9073861e1e8c41a5071816a40f2837c743106941b60bb81128b0715fc2c184cea0d7014402e8352a0d30174289833ca0cf028404e8026861f0be4187506585ce18940778284a0c7122c37e84a09f0f048c7c3505fa0be0f541f783eb1c994186162905aa0bf417c1f183df1c9d417e72c83f71e8d0f2e18383caa0bb0b3c82dc46b206140e60789038a0b305ac1629055823204c27a5c3f707c63d2a3ebc6f5091e414c1d687e30fca215c42787f50fae41547f850578232123c82983ad0fc61f9442b884f0e8e1f5c09890558276100a3a7c7990e9d40c60b99030a0a7047433c83ad0865414634082ba9c87390c7648e3b07ba3b32544c421083a314a252c48b09491676210841d15110c6e01b831a8b3716742cd84cea09f0b9c0778280a09b05b4235904b89161bd47f8864720931fe441ec83f1079411e245816d08d61282822cc4d18aa0eb462e50438a1214ea820ce571eaa0f5c7a7503f8da21b64358503d85f200bc06c8ff3061d0f2e2f283caa0771c042c286b2a073125c315832f082d40de24b8f8d203a18ac20b503582ee043a1e5c0cd079540ce1a9838f067940c624586fd09423a64178443182360eb421841f3807607cc0c6502f807240b60f384b4a057124c0bb870309550af617282bca05305340ab810aa04f05dc25547678f161d9a812c0c30799408e80c901ca043091c01381d3203f048c15f501d80a206aa80dc495092e0f1a80cc5110a1a1ba280bc1c7057508ae0bf822aa02b0c1c06183ca9dd31a0415e4e439dd238fc1ec8e429dd30fcc1f08ee8980b30d44e282c51809203e380880e85ef1c1417b5013860e0f2a808c0690e6320443f98730a01f03bc143500d830614240d3476b85c605d417b463b8c761daa805c09703f50afe17282bea0130b9434082bea00f16a42d284cea00b0d4c1ca833ca0071b643678666a0031bb43504fff81e210527fec14d02ae04327fdc17d00e607127fcc4db06211e8e3f987a29fef05340ab81129feb13c4021818e8e871fcc3a1418b8076062a7f9c7a50e8b1e2c3a24f8d8a263e320d1c6df0db6068c1054ff1884212827f7c2e30e2205e417b4fed8e0a1ada7f5c1711fd3025c30a4fe78b2a0b8404b81f89fcb1bc41774fe389161be42514fd3830209647e94fe189b21a642be4fdf8ba20fbc05a80d904563f763b8873e9fb7023c37f86e89fb30fbc06c4fd780e6070a3b8c8470ee13f560c082531fa700fc0c741159da2136476941118222053c08a4fd1819a0f3a136c2df04d93a3616d8e8c9f9f00b41864fcd80f60dc27e5c8570ed53f2624584a3025e3f1e3fb8749909e1d227e2c0f102253f0e30d8d509f831be42458593071a3efe2dc8fbd8c761efa047c67d0cf6133a045c08b002a023a0d4c18303513eee03d83729f1b060c7c64fb78ac20dcc1b780230d06133a7d7c2e305ed3eb60a180ac9f57046c21a4f9b8b2a16e27c4c595032a07ea76ec07b06e93b5e2ac85889d3b122c0b98e8d09463a663ca87fd8ffe1ff274bc4e51d2307bc01d818c9d1f0b7c1468e8d82e60bca6a8c2df032a16540fd814504dd302607781750536044a40bc2e50d12203e2cd86e88633010418c48078bca0334121476389761d8c2be472d90921cb23dac35100dd1ec602480688cd31a0437446658cd21b4433247a98bea1e6a3d3c4bb0ec7205442388028ebf00c4044475b861a15f43acc79f0eaf20e440b47418d3217ea38ac7150ebd1c9601c80868e4300c4043471d8e3a20cc2fd471b8c5e03ec14244cd80ee133238cc7b10e2b211c3cd46bb803a005403744cd80ea040c07e8164863b1334260831c8d7318bc07d84148b9b0bfc2e780b7077d154640e87408a9b194c32c86e889d319fc22544b580f202120dfc305037d09de284827700b206aa1fcc10501fe05920dfc56501060dca0a3c689057502f603c81fd03b5002605f80bd02c9001e014809900ca051c00384b507f20c047cd831d0052153426884e909da3bfc0df863f0aa2002476d454d83e215347d78efa8a9b138c2748efa87f312d401680291811002627d880f0ead001e0a3809700ca026404884b5000e00247cd81df0052021c03c854d03be134c2a883f909f61d5c3d387a90e2a1c6440687610a521f5431f8e9287f3077c76b8e8f0faa3ad43af884707f1154619f892e886f12642d58398862f0c0418b4009805a00ac71d8061005200240018f9b03be3acc21b854b0faa1d7c3b087650e2a1c6439087590f521ed42e687571cee3b1402e8513010e008403d8ec706c20d941bd842b1d9a24bc1818ecb07f23b4c7c0848104ae05dc089839b01e20cf21fcc82d101a134c34c863f1f79001e0038301096a00a4047831d03be138c39283f883371ae436786ba800f3e6c0ef802d096a10dc3ea87610e321d6476785c71aa2) (ReplayFast.packedGroup 6 0x2b40a180971f6e2b9c067910d16ce440442f82cf058a2ea41458ab316a6071c8149008a21b05a42378ffb0ff61ce4056809715ce05143fb87491f5a20943fc877b20ae1be41068a1d156615d416a85b70b6a2ea40ba86c9036606d417b826f22170a6c59f510995ce1ce488350e3859a438a883c0970159441623886ef0945440e3fd88250e721fd47e580970b2a3e6c42b81b3015d440616990e88ab719cc15841d98ab607623e7c4970f9d43fe37882f10d4620cc3c750fd82de436287dc173210543e601e8316a1af1bec86b50f78286436287acf95094943ce7e58734a1e319e41ab8434a1df072c2b350ed81360e32863d0b50f2a1d340b590c7170143ae82580aca1d305ac2389082a1cf1a2c22750e58c3a03a420250e3823211c40b68fc6a1c31d2409950df81de0a12853c593214d43762608242a1b7025c86cc2f1215e02b2842d0d70f1e1b1c84250d7a16a20ac2db50d58d46434e3a78852a1a304cc3a5c74b0159433e08e8434a19b05440af810ca1971424864c0510351422684484a2a18f2e5c09950c58a1206a2861d0af05e1430637882f0a17f164c1c550bd8a260cea85dc11b08ca42e63388434a16f049c345844c8b771b8420b45b58b761b042da50b582d642ce37d82f0a1631a8c36385b6a15f1cec3ca50ad8dfa0bc27e3cfc7026542ae3fe876ea1071bf484150a981de0a9a853c0990715429641285b8a14704cc7e384a2a14319fc2264b8b87362e2c056482b8f2e20aa5cbc475172d078e2ba81e2a13f013c037509d823619c484dc3ad086542662c985b8a12f128c84ac7fd1051424e3df873483f716640fd50918a124072847c0af209616e23a5c7390e9542363c387a0a117057c08950898d46421e41987f6a10b20cc3514b8b81322e2a841c2f120f71e543fe84a29f2f3e5c251404f809a013c0b250778e3e1d4a7d6cfad026541d6067810aa0af3e5c7fd505382962022826c0ad0b6e412e39e882aa083137483a50378656105a819c6711071408e04c80aea0431bbc23884a0a02f20942db500f819a1794122500b8026007c0714ff98d4213643514ff1830e40827f2c45f20ad021601c8084860b0c14819475b85f21d6a7efc18320f53f660c190368faf18643eb4fd78842412a7e7c2e7201d3f260c190229f8705fc7ef4fb782da3f227d5c2911f853e3e210904c9efb417c8204431891a10c274ec02b1fb13a3e37a8ff090bf0b6c74e485d82d202a242dc2e520ed21662469052901f19f4407485785c2402a427c2e9202d213616d8fe490930be47fc484785f23f3a41fc5531fad20e62468faa8e4f0bec39348278dfa3a3a3ffc3051f6d1fce01887b4817b061405e42f385b60bca0fcc2e103f107060be81c0838b05f40e241c382fa070a1b2c2fd06c91fa60b78f8e8947122c251432185f60c82193c2fb064d09be16f826e833b05ec0ce41fb85c207ea1b0c2fd06c109ae16f826a845b05fc116422982fe08a23ccc2db1ef90bbe16d82ee85db0b6c176430d85f20c32185c2f906150c4617c8310877b0bfc1de432385f60c8a192c2fb06490ca617d832887730bfc1dc43c185fe0f021ddc2ff077510d62468434871712441c5442f891a10ba3cbc7990f2d1dfe3cc877e8e7b1e6439e414b8ffe052a3a6c7ff0e991ef63ff87bc8f8b1ffc3e2478b8ffe1fa239dc7ff0e7500463c580108f131e2c3c447338f161cca3bbc78b0eed1c7e3f9871e8fa31fcc3e84825904e20923e1c8270f851f6641f87d89067213c42647e5909e1f923dcc84f0f711e0e42787828ed3213c3b4480590ae20123f1c8570fc51efe42b87be8f03215c3c0477990ae1de240ec81d10651fc640e87f08fc320743f047ef90721fba3d9c8390f651f7e42487de9007211c4014713908e1c4a3e4c8470f911b3642d86cc90ab217c366480b90b21b32404c85d0d99201642a86cc8977201425d4803900612ea3aac80b09751d4e40484ba82971d540a547518ea6052a391c7510295004639180108e3f1c7c00847178e2e0042389c71300214206020824885670b7415942af85ba0aba158c2dd056110ce246843287ff123c1ff4403891e100a203c48f080d10062478400880b123c202438989220e221c6c49107190d7e17e835e86c70bf41b1435d85fa0d721dfc2ff077d128624584a0893b122c24e449f8916127a7bfc3ed1efd418e0b99062a0a30b94828431b86020c6a274c49509d10bde17182f6a04f124c813501d830640727c1c3011f053ffe24b8ffe9dd30b947745025860e40920c5c2a10ed506060c0818a9ff705c47f14e8d8dfa3a320d1c5531ff5028605081a29f9b0c147e64fd18bca3f4276ec3051db93eee1828fba863b00f418e431986020c620a3c2e5028d131601f84c484170ba4105418f8302063a1ccc4990731075e0c281d683b706140ed41d9830a0762834c3051f05111e24a8446862b0c0418a4371860a0dc21b7c30506dd0a0e1738282850f0b9c143428985ce0a221e3c307078d0b0617282c085770b9415d42b985ca0ae20d5c1830355069e0c181a6835b060c0d6423f830e08fa121c18704850f3e18383ce87930c1c1e441a58306069219dc3030675106624b8418882f125c20b4415892e1052140c2e705010a161738284848f061c1234241830e0902122c187048907760c281dc867b0c0c19e43398606))) (q (q (ReplayFast.packedGroup 6 0x2dc6a18d851ab908960c7919104491ebe3d78752a32307bc8c851a9805a46b28cec7150619464617382e9232106462778259032146468d482e705d20694009818c844b46741128d6b09ae3532112c18f233a464411251b185ca0b9c8cdc0c1048d2f561468bd49b230fac6b04d7f87c20fdc1f98d5d1aee35942ec84e70d5e18321a7c2e705c60d3a112c2e505ce0ba41128d431afe007c12384c9034d35fe17382e90349089e17282e71b8e35fc6c84225844a35aa0eec07903b9089611291731a0908960bf919b05ca0b9c17481a5034e35346a98d71008a007426384c909ea0be401681dd1a7e152c1128d5706e60e1c39385f5095e1e6c25d88470ba646c46ae42258a960be40bf82e505ce0de4039830d0f36200c3898227044a2eb28d6d1ad061946c617382e906fa359421c807b079a0dd400f84c7035946be17282e90aca020c0ee41d780f20b9417481e703ad46b63d291ab8e6601a28cec18f05ce0ba48ce91a9897a069a8d3c54b100546963a180daa347154c1b051a1898e0dca8ced19d031d45e605a9179233f41bc74e517989aa17448bc519d85ce0ba412480130349466e17382e90a2601740d6519985ce0ba480651978a6e197a8cac5591db9464e00e8086a3230ba417185c303e208628c7c1f1011904c68888130a31b13ec190518b88723b728c4c0530675460e039855306c5304616282d3182145ee21c847ea2f318fc1f785f89feb13b47c14d878bb218326c2c2e505ce34ee06685e5048d063e0c78d3a83b307a40ec422b85ca0ba4115418f831e46120ecc2e505d207620c7c18f03123a426bfc5db048135f61628b549af725844af82c712e90c9e27d8049064d3476283833a831f063c69d422b80f2075a0c7d179031e35ec7fa8d7f1afa361c6c28d1d230600bc1fb85d104561dd43a180d8831f0b941738241047e130400b818e869f45ec153431b869e0c6a6becd7d1a75461e27680370491461617482e30429460e17282e7016602d411f8d7a8637138c18d51818b8e086a8bfc5d9204945f67ca91549afb45e46be517782c2054c0864d7d9afa1b5c3728d850cbe05840a984e522ed35f617382e302ba0a9c6be828f052228426c2cd8705ce0b8c01f818f09ca36148bd815d054e19046be517b8dae1b9432f517982c2054c7e984ef22ef063c01a810ca2eb00d4277818ea2e70b9c174917180a206928b7c5950b6d45b616e8673100945ae3cb88548bbf178c2ef46a38ce61a8a8b4c1690265459e2768314a2cb05dc07884ab0da2105a8b1c0f10219112e093868b089544ee377913aa2c31c24331515fa15e0bca8aec11922b719cc15751598c5a0a228abc171221d45560b884a4a2a71874074826ea1ab11e486a508788e22a1a352d0870d49435616690d48eff1dfc400515181e6009c1188284a29f164c2db4fc79f8e1282795d14f1e56190c7bd514f8c7e191479650998a4a42628a6c6190c9544de06580c702c9449e1a69126a20b11b4237846713b1433e150810aa18f03a489b4ae7849a2b9a158c2b10f071e0c3c750ad82e642b2844c679219d405e23c85710dda05b48829017211142160b486ed218d150e40290848a83150425e85429f5b05a439d874d1f59452e04c914982d218548825147838e0afa86cd0d9015945160b69104a28719c435147858f0a04c23e1c7c30ff54506060823ea27f03ec20b513d81e2105a89dc4a1210e1a8289cc77f10a942263779088a26f187413651358dda05a42b9904ca267091414250d3a1a604ca3c2c74d0f09435608c867321aa04ca80bc7fb0d8e405a898c0f1206d44be08d8432a25b1b1c351512b8d12073c15f4b5385ca2d4a894c033009e009a893c037062d4496287833aa24703bc0875121897e132c308511f8fb21fe288ec1bb057d446e27086109fd33fa425151198fca1fda88bc29b1fdd44561789113826644463a68794a21f0264056510d838e40222adc119059a156a884c5d92029436639c87508f831f943e050c78ae24422842c81f0b6d2ea618f851700c20d4a5d2c31f07192e5e36886d90d6d2e2e38186810d6d2e063df838a96e7189c3744b6786ae16641c54b538d0a0af42efc5df0dd12cfe2cc81f895cf00fc0c84ab38f2a1ff425248e38d120afa0aec15d11c60e845b94a1d841e022a4b9c67f08fa1ada471c97317022e5c5d2815d11c625cc0b4908517522b9c8858b670df6287455982cf21b2050c8634a1d8df605a450e8b8b0e6e1ce43a4879321820bcc5a9828b051a1a040e38b3f057e05dc077811722192e2e0b48b8b16e5442e106808a95cf42145d48ba511c625cc0b48ae7012e02b439a87370e723f2c3a487931fce06ec8858b670df643041798b530516402408b814d02ae443609780cf021d442e5738ba511c625cc0ae8fef02d2025c05687351f960b8450e8f89221542165d288e312e62e040b486ed0ae24424573808b041a2d9c16990851741442604b85952099430608c82c502652e8616990c0837b424c056415d91c625cc5c08169174211bc8868ba50b9216fc0ae8b670dfa420c16784a315661fec107910882bb05a4171821104262b9c50e8ab3012e02b439a87391f961fec88284a317521b040fc8857037606f40ca8b53167e1a0480482bb029a057417b82750dd1443623781690df23fec82b87f70ff601843a487391f5a) (ReplayFast.packedGroup 6 0x10b41ed8ce49a0337e45d68dd5175e12546808df1085a37ac1e883fd1b9a323c19f8cb706ee37021a1c05306860cda680c6af1a013396249849519c21b543718deb0cbe107c6724d1985363eba682c5db04893406249849508fd33d619f838099b312fc124481b892e125440d4cc181b241bc2fd4b3f81362cfa5d7c493092e12545d78cd31be2330467a845b198533066f88497092a119c2298cc099a712542498480975f2ebc24a849719b21264669835719692f8e0b6898309452ece2128bb18fbe1e725d7cdd5175b125424c8fcc9663124c24c83a695eb20c46f04ad98df6164c0b78abb92ee0bca4c9c6f91ff6260e84a85b892ef42943c94845892e125440e48318bb2406a40ec0c30791206e1838fd0903311e40b486ed05a643dc88a47d393b2115c4e847d18d16049c15f47778a92136c8de477580ba42f23b9c48b08d217bc74790490c951d5e38386668cd31c0433445f3816a174406c8fdd0459172e28383388b1715941ba458989f60124192452984e206aa16cc4fb0a5108ae3e9874501b108a60788412844f1b6436881f78c161aca0eec1cd02460ae20ecc4392049075e37b82ef02b6192a0bdc16b2229056e3cb884481730b946a482271a8635340ad80b903ae34fc15582e71662063c1748ad9032a283a05ccd491a8e350c0bd8d1904ae35dc26e85d11b2202e469f91af045607640ee8d5703be35c42a283790d323f842fd814b903a206205ccd4704ae35dc6c885d109ba352415582d9017216242fd882d0ee208a46a482ab1a8e34040c782e505d20b8c57a8be3131607dc0b582a30295162617282e313160b4c5f142d98556174411687750ee61dc43e88fa3105a17ec34786990d3635c46b285890346355c8ca842b08720efc6ae417b9a86033c12f817b07da3582134c6f70c9621143cb82f28297063c16c8269032a052c3ca82e505c628c451d82f98dee0bca0bdcd4905ca0b8c0bd822b1a7e0aac17c898b059e2f8a2c4c2e505c616244c982d11305162617282e3059e0b545f642f985ca2aea0bdc0b502f612e425885cb0ba635742f98d4903be1d5c1be83791aca355c21c8199a36a0f320bdcd49016a077c2c58d3f055600bc17c818f02f60b9417382e9045a1dd43b987770e863e8c2c480db034635740958d571aca10e48ca8edd175e2bd46b885450332136c3aa458ba35e07640ee8d571ae215141bc84db0ead16263d287d3077e10ac2c4858b1ae2136c187458b88561abc8ca8d65085a355a2c4c5f310920df42438d6482b716240ad8d43031e09946a481d71a7e0aac4bb415b82b6350c0c7826505160b9417382e31a92162c12e860717622efc16289808b17063c13282e505ce0b8c5988b3305560b0c69f81e7154d056e31988310072162c6a1818f04ca0a2c40d815b1aba0f4c6b04bab897e132c306497785ca0b9c1718bab17660b4c4bb415b9ae21b7c36b815b018617641e68bad1aca11348d78d3f0d6e0b941738d490d3a0aac5d94bad8bb2030c1e68d710872355c1bc8d4905ca0b9c1718b5592f62edc1628bac9063350c0c7826505160b941738d1907c20fdc6ae8d770bb2352412d8b310c220aac25f81dd1a7d162e319858b1afe34622c5c28b0072162c40dcd7707be357412e8f988b17139c40d8d5d07b23594357858b0c19206e27385d90c1a1abc6b283e51ac116266a1818f04ca0b9417382e317722ebc6a482c512f9089e6c28227096635346ae881b0b1235dc1288d191bc60f8481e8d188eaf00bc17282e306221e943cf87450eae036c2be82d30e830b345f145898966089c6a6858905ca0b9c123801700421d048c78d708e8336142598d5d044e35342c491b11a3220c43a08d48906300bc1ef90728be707c46b845899b0a35741ef85cf05f2132c26081dd1a7e17cc6b8883116aa17ec41687c9077e10ac76e8d570aa61622418c5f31ae236148c88d19099613046ae83df0b9e0be441885fb16ab1a3c2c54831905a00e40ee8d3f0b12154c6ab807b231d16260c7817b100613f46b585c103e216222f9c4cb03ba34fc26084c91b0a35741ef85cf0a9620c40028d490d3207848db85f29063132c0ee8d3f0a9613042648d851aba0f7c2e78d490d3207842fd85f310621f443ab83bf1a0a3f8240dcd8505ca0b9c11f91410482005c05980210bb62d522f9c2f9031e05ec40d88350ea615e42f9850109fa16bc3198d531ad60d1429c4d0588560de476e8d5696ab35dc6ae8d4d1a3235246828b550b1635c2682c6df0dae463c3594b5587ee00bc17282e30d321d045aa8b69106a0b148d244b385d20b8c127c1ef0429089e11384d509ba36f474b8d4c844f361417282e7044e135c68285db048e09041278251016635742598d189a0b35dc74b8dfa89670f8401784d709b612c4259818f02f60b9417385db048e090400f824f1ad635c40ec8d3f01b21cfc3e483bd077e0fec21591951aae01cc3898047009634146a9850706920cea113c21f1a9a089c1278dc6a383152c2bd51bf8992130429f51bd86221d642bd4de38166378a3a0c3e30b9e1d022c5c4c10996162a0eec2e505d207722c5c1f10b1546ee2e383a8a37315c482651b78f460c3a8dac0170042021a8d9c2e905c6086a8d6c4f11d21466627d8526844b1764809418f831e46641124de3816e0b941738d85048e176c6f15191816a)) (q (ReplayFast.packedGroup 6 0x3072802d0050a160d4a8c8c41f183d16b625f85aca31f11e42328cc69677186459d517392e20b145a8515d8aba0dca8a1c07700ea05928a0c46f14cd44fe84a8f36a27308bc774911582ae0a12883c5ef12d143de3208f72a1eb119461750f1807612d286ec46f1f6d436e3e287948a07140c29e50cf81823e0235fc2970d7d21360b582d3109a056c72f42838992132c2d640f7850a0a0c07b81a8a18308bc15e50bd8306061c141484b8db61b4c359480b90961a823f2c7e510154296281853a8f0b11dc6bf82cd02321e1268fc5a71a3d08de11b82bc9cbf1bac2f7864a8823397c1e98e54860f0c1c1818410a13b061c18385e5099d1afe11990de823b19e408e84328ca33e4c20b464d8ca21afc32650738dde41ca841c2c70ce617bc350507b82da224a839c46d093903d620b80f50821076e03e81daa0df366c3e08b66a0af1bd4252501b845e1c6a07dc0fb05113f7607484029fab1b4c370865e9fa31bd454f4fc985be187489c91529bc311c41698de081eb03d41e64fa3845e3ba2396c72d0e2d111e22684470242404a3ccc6fd20f61e627c4c6f909493cde37c849c9e6711f42264f2f8ef609ba77cc69d0d323ca2772c50106513b861bc88489d9b049c08f83cc9d8f03ec1434e9182d60b4c4264139a26e0f3209bc11b21a6450a09ac135027204da0fbc6db0da607da000c00106193a3e1488bbc9bff29341478a2c9bfb01640d545cb8b963b9476883771df137ee02e81a89bf315cc2ba8a729be7186c3b94df186f2211a6f5c77b22a537960158e0e9bc715c45634de1a0c63a643cc4dd980420dca6eac6411eed37361a184a49b8f186c32745cb8b963b341bd8ec68b970de41be8ee086930d2402985ca9b8341242524a6f907a208a2bbc9ed14de15dc5504dbd87223eea6d6c053067127a652882d51259248e4f8892305a627a26d5c4c1097a09c4294801f048d1d6e26d875a95a7114c56947738dd61dca3bbc3790eed36a60b790da8faf107c3eb4da7a2e63f226d0c3eb1ad5353626d8d4c99fb05c467e4d9f89ae41e2334c2e50cd136760ba90ce96cf026c5b34d9b823a43c26ccc16f220d36460b890829b1f117c84e443188be10c26c2c48b1d1d0d3e1708f8884a7094c1a74d83859e42d223fc47508fd35fe166915c974305ac5d04d7782ee3f1241fc17d107d02f60f380bc8f331bf43cc418b8e0a062a6b8c54b038535be1f6830e9ad713741874d658012038a6aec62f227d355e28185050dd11dce210877284db186c1364d53838e1f423e1c4a30f860e32352c6f90ae21a948a24d4d86f20c2a6a3c05b066d350e285833880af015c0b2419d89fa06721a7cfd31faa13941a74d398bbe09120f6c41f03d934de69b837d06f23cda69bcf3306f63cba699c2c512dd3486162896a9a3f168c2674cfd812e18547fd485f8dfa217a67cc5730dda16da67ac0990b260e32673c1790e2212aa66ec5db0c192ebe040844106e92b9e37f865e95ab164c4c94ad38836216488c849e8e9705ac04c874b218107b637a914c811307b40444a978496090a53fc29b021d251e53f841f15011f4e3e989d290ab0ff464646e380020c3a36ac2c501b513be018902c84ab09548ba44c580a210b6018806e82ab334c0aa426587fa0f5466e419182e2415a0b1c17d09a6469a0aac6dd0daa07cc35b84ef03e605540f7803f0322058c6ff8ad51be9058e0b186970d3636aa0b1cdf30d32369a0aac4ef007e07cc06a86d50dc607bc0c884c50cc205546f98df51b3e190456b81631d2212fc05e8d8f03c2369a0b1cd9f02c61b8c1438d8317b609946cb80c1049a437457341558daa1b8c01f81ef0322131433080d5092605544228855085a2ebc67e845319e510b621680d5128e2eb46ec49478c820f6c67948559b3a2eb42168d9a82ab055426286d51f5e00fc0c8849519f231844228baf10aa36841ed8ce690ab12541498a9689df34bc0f98d37031a34e434b86dd0daa1ac401d81ef1a5e34dc69084ef03c212d468f44ef892612545698946831b00ec27781ef03191d3e3a7885495ab1a746d64ad395aa11645694ce589fa011c0d9819c975f37943208d9c95eb05cc37e82f31d32418a1dbc713076e200a3e6c9b508b2329a3a2c09902e243d4057447f8926125422f846b198d0efe15581a2877b176c060825104890d8e2fa87c9077a0eec25b835706410d0e824864e81ab2eb46ea8ce50a920d0c6e0837919a637c423f8de1085a0f643a280d51bfa173c1df800f000a0d8c38c884881ab03546b7474586f215243e687870f661e841b180031091035606a8fd31a6503561a18dc119a637c423f8de107b22eb46ea8ce506f200bc05b80d488ff334c6f88ce5175a37541a18dc106f2125c24a83071fa236644228d33005e0fcc05a80d590921e943a280d5025636a21a1cce50ad21b7436a8493092a0d0c57a86b308fd2bd657a8de1068637f46728569175a375436e86d5092a37c435883db085a1a5c6734af5908a058c24b8155092a0f2480d801709820e041a6810c86872bd46f584ed175e058c0aa83fd1b9a0d0c086804119e934fe8d587548687125c24c83428e3b1c743d04ce5892e12546728de1108a0f2480d88311a66005c05984c11bfa334c6f883f504923704680c4dd20793396249849519ca12046f84ce59a0237f45d68dd5175e) (ReplayFast.packedGroup 6 0x4a6e3e487dca5331f843d6435d892212342a4835ca31b1244247918ca52f1f8421247ed8c6a1fb294ac0c3004d4a4e0248322a52310f41e683c90c4e44f288fcf89223e1012947c709204d4a3634c84d90af11e660b987988b1717fc3028d1e8a630b9c31286e88107020c2c5405d80ba4a32295c5310a56133a7c2cf8503594a362898338a51718ac20b52898bde0572943c11b22d14a162f085dd0dd14a0e31386e90bc21062940c509035517562eb85d50dd147860b786f723c20bca93fc16905aa04ca93ec16f24f70b4417841fb813607ea93cc599032a215a559c6fd156547660bb87030e361ae4255847d22292ace0b98ab2a2bf188430f84ce9e4716048ec45838e0e160c30f85ff0cc13c6e0b7915e9e273c6c79183df1e2549de0b780990df6164c8475275852e37ea939c2a30a8149c614f8fcea4df114442f526d8a6e1d5a8afd15f015d49962979264a4d719fc33d86d915ce181407a832f011d49a637c9154a4cf0da41cc52658a6a023a31dc5250de6025c7cd863b069d498e1a39248a4c31bcc8aa87f90ff620f4412864724bf1b242dc525d8bfe2b9a92dc40b00b60cea92cc623082d0f161e2844ea4af143c374438189e20e0292ac16f2165494e0b782f0a4a3457c05650c381de042a054c16f218602a27adc5d9078d14e626485389cd739ac7ad524f8b2642ca926d0c30161492e2ed8246a493014c037413782d20b5409b524780820c5a299c56106dd14b62968533011d0bde0ba82f6a48b181c0cd524385d6086a91fc6d90d522b9a06ec5310a56023a06bc0dd000a035a5f1c6f917c548de0a1838a92570b1c495522f872206fa181c303247d483e519892f058a28fa8fec99917c20b3462251cb925a29441668a3093c70b1c4f1498d931a472a8fbc6f90dde31aa8e7ca91153a119449c493788d624da537ca6f0c8d35be0158d6e8faf114c3eb501f839a407a8dec56923f943b637a91cea00b1bcc8de4f338cfe3cca328c67b0ca13b1e2cc90ec9b4300b46d046bf8c521afa6fdc62f1d8d36f62898dfa993b15746de43b785fe0eda180c30120093236646920f194e106c64e4bcda45e2f348fb8c34979b0a341498bcca3ef0a445db4bc7a3ee3e223bbc02f0eed2ed691b8bc705220a4c5da4bc7978e0a346124d43872a350a920cef1036239fa91fc50b099d489e37a84a0a4371d64185520f991a10849074c8d9922325420f8c8c957f2afc4984c039866300c16289c2957f28d41628a40957315741b74943957e2ae44a14f6b86563572730cf7d20be0fb41e98e608fdf014490d479f8fde1e7a670c46308de3382735cf6b07c239aa514c28f14512f66913828d05262f6291ec127090130061628c00a4773a0470b523981360d3a286c50d034d425e37c90970b6d288651082c5125148de51f8a61051e2892415c82b23d948469088a4c9e0715242a58f02a46b40c452e5233957a217c5655231947e217c52e522f94e229041478a26a45b114435b522b89ca4292914ca4110be29b2910d2211c3542ce41590b2a44f31941488bba9457292c515828f153547ae0b9816d125920ae41591eaa34701cc8d1522587ae0fa47b44e5b87de0f9c1ea8e5a926f114c49b4e87835e3a1a740cef703663a02911c3d31dd939ee77181b31cf5488674281b31df5487e05b83e120793a0e130827104bd38167418e191c0a06c47054e83a43e06d40d78e82a43f39cc0d98eaca43b136c26b8efaa43714340d452199d9e39dc0d98e0ea42f383475f81b31ce9485612b810ca427137c29e521194720b1449d520f883a3262906c293183147ce16291f2a417418451952099bfe2a7a903ca4b12720b1451b520594c2167452b520394c2295c2108a5c9cdf3a540d98e6ea403134c77851ff9f22044a7b6cf6d1ea63d741ea8f4c9edb47fc1e983eb1ed947fe7bb83df1ec944562f29114a3fb136c08a51fb8c1613ca55bcab7132a2af41648bdca3f31b6c36986b6a3ef1be44c149778df625dc85a4cb788b232da55bd1f7059e0b1455b51f792820b0c4c251f5884226ea8f9c11902f52ae616282cf157147c61648bdea3df44dc1e451ed8df60bca8f5c6fb0b6d3cde79b9095a12a16d2559cab31d1947a60b986fd094a3a6485651e78c0e19828edc6070cc5304e41590b293b7260486389da86030c0c1808352931b304c16382d31319304e60982c513c1305e338811b08ca10ca0fbc5a903ee180c8ed41f78db61b4c35981f70c06401a4c8cc17058e0b4c4c84c1793ca0b1460b51e59122241a8f1c55d07220dba851c17108de428a448c89111260b3447651cf8dee473a87ad0f5186d224616382d3112116b614185ad0c2147860ad914ca3bf115c4cf51dd82e612928edc55523b3161c26751d790661a7a8eac6db0ca216140fb859a9b9b1bd430c841f1b99445606683cc8d6311f43584ee5845e445415e404b80963b928e9c6ef0f85474647282d3111d008e57d8571160d006600c8023010d464e0099192a39f1bac63351cd845e07728e5c9a117ce0b3463351c9858e261a605c2c51815471e1638984a38b142c19e51c38bb6090a8b9d17316c946f637a86f718c546de2b88c34a36311642358c8ea35f142c19a45ad897a16b28d5cc6b13460b345f451a7934e116463046518c0640ea183c3070ca1469637b86fb1955465660f8c25083a)))) (q (q (q (ReplayFast.packedGroup 6 0x60c827525981e2496293ec6f124f93c6e04c8f1aa69f05bc8f6534d8526149455d534b88be2162927c16f249d4d2616392528f830d5c3e053478cfe1ad29a2c79717414d0e23790faa6831c3c7d7533f830e0614828533d8b4a082a98cc6f71e353f1e2928fc6a2bb1b6436893190579371e37a8dc6a0bf16ac8ae4fc782e63df62c98aba928f06cc73f459d8b3a251a64fcca91362119464f4e678eea3f1c7e74e61a0be3df47308e66a677021c392803122c54ce6238885e9cfb06cc73e4f4f805a1d6a7a4c3eb07aa3d221e8c3e707ca0f447a7533788be11dc2358cf6a66b0b345b4533382da05ac0b489008893113c224867f09114cc65cc82d312d12aee37d8abaa65f119c42f51978e0e465a95ac1df04390b6630e82d8a3cf1bfc8f3466f829e3eba336c2d3206112ee337866d09753d0637a849c9e731a0481d4f35859e05ea69bcd371e723cd41bb8f408e5b1cb403447e58c321f9442c47eb8dee216495a87ea85b30eb47ee426384c60b6291bc22f04b542e63e2878b06ae48dc85c5055859a41528ebd1d70fed39467bf8e5107ae3d22726c3d11c994b3616992cc9e3f0b4c87d4e6d9cda0fac1e98f1e8347174c0d1532d82ae043a995c5250d2940ce37d85b8826304c49294fa586ae40ca350c6710de21a823c1c7831afd068e05d82ab045a3e940d143c1891e12341e0530980221edc1b24d7da61235f26f8c4db1be14ca63d4830ea64f1b643678662a3b71bfc8ed532581de0a7c8364e679cce0f847b353238db21aca990c45520dd4c7e0b880aca63b05c430ac61509454466238816d0dde106c6c791190941423e37980990b261494847427984f206aa98dc2a11fdd4c660a68faea62f488491d869d242d20e687191448f8342fc3e08838a62b128c989c7fb0e72455a988c22f04b94c3e414873b01551a8e16686a2a1e711f41d340259ec63d441ef8f728037009400d8086967f455c8798b3e886f029421b453f845e14fa405c6711b1e1bac2f787e310154c362f083c6a54314dc950530b8ae2425a984c2d31af535f66be8d7aa60f11dc4e053058ab62f9a8e7c67f079924de49b91cea60718243324fc78a1e18bc8c442c9823211bc1648fc6a6030b1c35149d188aa11bc23389d08aaf143c31191888aab15542ab86e88137026c2cc87c2a3571f442424de193aa31346748de119e1305637f866693c71824279498fa356278c4c782d31829278e16289e2a43b3b2c77383e11c8101fe2ec83cc80fb01f403f85669eef1b8436986669da3487476884d31d9d3dd62ff8605099d3c5e77886411de937566ea8f749e2305440874a8d8842106c5464e6d9e220f5478b4e579cae0f9c7284e659eee39941f58e6c9eef0fb41fb8f76a5ff143c311833ca5fb30c42108c2aa5f730c420f8c2c99bb337412d52f99d5a18fc75848a3914e0a3c45151a3a3463ee441f52f79f1a082a97ac0f10c461052979c1c704154b4e08d92d2a5e305b422c84a2a5df15d4237909696670a44599505782e2415a976c0ef1bf903ee31780faa5d70d3403750c382ea430a974c0ef203940468088526a5cf1dac10d5297a52e1eb2972c07f07260dc2299c43f0a654b8e2e38540a5c3176421c83cca5bf05ac96dd2db23d949c63129270a5bb107432752db8f2a1cec0b7910ea5b311ac42f524d82de0b3c92650afa15e02aa96bc22f09d51ca616290b48afb07842be872903454b5608c82cd02651dae385876aa5a705b422c8fe3223210ca6b0c4bf0996184a259c4b31ac12dce01c84c2892f125c5b952d18bbe091a967c6ed23714a5610081a8827b103c19e40b180664a52055c0ab027a02c292fc6f30f221e4c41e882524be193a2f6c5ed0ada1a7a966c6f1023611940bd52ad8946446421a42b1858a42d408c82b0a12b06bc0d9864e846f1a1411b4f65897a13243094f4da12a3fea09cc0a5250a04e209dc13b015937d61498e8c9bbb181c3324dbb8c4a199a6b4c59513071be44c192689a5f10ec1e348459aba36f46fd453f8c4a0a121a0c4e30a0e0d0429f4831859a2f7a40dc0331ac910462088e651ea60f847b2441188220fb41eb8f4c8703181c9564155937632fc2388cb881ab03546b4838102aa34bc6dd884507c220c46fa40d59ad20e040aa881b01aa34bc6dd84d7207920c64188ddc87033a5c6b4404380860e02697d1ad1ad121161fb83df108a34ba6cbc3fd064d21164228ddc903702dc05a8d9710363772965c03d010d44ee238816d22753a669348e9923d944be22f912ea593025c86c45a985d216a43744fc782da3f1a963c5d91ffd4b1623e84e8a5630494958529d80624a72961c07f06e54b062fa8320a1a7434c35052bf83ce1f4295ec28f10994ae609390e707964ae295dc12725731a2c15e476b854a1daa95bc853256b1e5c17850378c4640da0adc15b0c914ace152821aa563048401352af85460442956c6ff0546198a955d11105dd4aa60ac844ea1cf049c873508d8d061a1c267462789ba4232282c5050c4e133a953c49109163352001c491091a000a952c3f11bcd4a8e8c68d0aa5374a6c94f482f8bf21f7c417455389221234039855306c91fb61ae87ed08f54a86383835f8c46197a001c7ab0bea1ecc3cd835f00060c3223dc48d091611ea846c3df061e423494fc48d091e173c1dc529d80f6009a23dc69708f5) (ReplayFast.packedGroup 6 0x4b42160c11f02ca031416053cf80ae0cf29e6d28520254f2e02b833a951b175430884bd0c6116762ce8a8ca7934e2c0d252bd8c364af206ac22f01a94f1e2649012a78b1bfc29853c3852e437a9e0d01903554e2634284ce892f125c31584ce865f0cbc28a44d596ba2e645c9938916f10c9e26a8641064d37567958dd4a77f4a149ded13720254eee1fb83f51ea14ee61f683ef07d23d62314c62d0c52133a2b0c5610dd14ede7cf86649e8739947a94f3f899618c279ec6550cb61ba279dc15102be4aa4085440f80b6103a782cf051e763d0c3218f3c9e7719043228f3e9c973dfc79d83f31c954ed664891b113594ece38393871e13457c3304f059e1a3c2431f8f04a7634eb436c91e684f3144413c408d80ee02329d7c44909014eb630393ab8dfe1aca9d4c6d90d9e19829d0d3a9274226529d4c2d1059e26da9d3ca4f083e291a4f4c9e9059e0b4449f44b5807a12d211ec23d099d4e968af8fdaa7470e641d353a185aa309a9cfc1090202450a7c9c109020205921ffc7570cca139c8af40c18182009a0a0c7f90fea1f643f183ff08021b140a0843288273e4c2095299a532108a9cec5df048548e65808c3f24722eea9cdc5bd0a0515f62a5857ca73311c422b89ae8247048c892c11f004d103e2079124a42b03f40819214a72f02041ba53958c664a2421084691ee54e4e17380ef02c9471e14f86250dfe3054331852f0a6a006c7ed85a5238d4e463e89114a553037c07090668d0f0d9c34392a9073119be117866ea71f074c3e85215a2861c92747c70308fa12aa6a1d215022510f6204843b087a1ba402b8d429bff37fc1498e8ea71b419c105538b80b201540b24fa189aa3e82995cdfb079541e626e9078a27719cc166913aa5a3188c3334a0d868e105a29cc5390c19081e506815d051e284206ac0d5040d015e06a80569eeb03547ba455581aa1552955c0d525a116a606a85a89037035440d51ef81aa47ba941c0d5250534e606a8d38a28703548a1528581aa4a122eac0d50ba93e1606a8f84a13f035484f453181aa14c26b2c0d51ac9355e06a8d568cd3035433445df81aa177a89bc0d5226d44a606a912896a703545a9404f81aa013a407c0d5101d406606a90189b4f03546d34fdb81aa3f6a2a6c0d50a99205e06a8816899b035426643f981aa0fe2004c0d500111ba606a86e882cb03540b24a8d951a2a12869c1190ce6434a939c16b058a4aac82c4fdd8526108457a4dd7a2be198a1afc70906bd37162e392729b671324260853c845b174c1164d75884210745cd4d5b9726107c5c74cf3898214ea669c293132106060f7818082c7173c0b1447f8992184206ac47f19a60352546ca8d1535332601980e29943142429e47cd8f9a328265bcfdd136d2f561498bd4975b171c8214b31883e33ca373c7fb0e724c7a24ac6190de64caa249c45908e2332223fc493092a11fc36ec6dd08d632da36ec9bf08a626ea24cc5930d29124e59884950932124c1b786dd0b86375c6d991ad1ab51b762e1837b06ee37148d68d748927170c37386dd175a159c2498db31bae0ddc6e24db386fa0dec6d94493807a40b223fc493092a11fc4e989c108b6277223fc493092a11fc6708cb8a08f108482351c7853e189493886670a1243240d4900b022145761e685d90cf61ad2144c28705120a5c12241398b56126417481388b4f1b8436985a70b464e1c3314fdda38e2652772c61d1fb919be14a915d1dca0a14367866ea71311b43cc53878c12180426753859b7a3572193c327036a098a424c4dd07e20df434b871d10914e0e3e88246a703201c873537f88da43ea8b7c6ed0ae245ba9bec6230cc54dee37c85b8a6f3018408852d582d211e496a537788de33f293fc74924fd4dd67c8810ca6e71384309405780b6015a9b8c5350a5e133a09bc465026d4306093868b21814dbe093868b08960f2c15e536d813205bc87e8357170302b43608b810e694dae0518026a2470a5c8915369859e43ea83ecf23039e089c267420785820594103907ca55b17647668ee88f5f046c0b692ac811301e404443258f5e0c929b3c67f0d6542e6230859321714bbe0b692eea6cb106c8f4530b88da4c2a92bc02b00d13dd628592568037006c7ba4f2380363c8a0fbc01b03ed02c600d80b0a53b006c94e508d80364232282c01b0a094ac600d92b0a4cb006c932526b803649aa06ec01b01b9160e00d8582a2bf006c8af458b8036162a296c01b0a5914ae00d852aa3ff006c8ff51d58036475268fc01b1a3d454600d9150a00f006c8035129803644a22cdc01b0b353fc600d8ff09fb7006c7ed408f8036023a079c01b01e53e4600d8f909f27006c7c940278036009a267c01b099d497e292925ea6c711c44c953619cde381a9afc5370c461d5a9a4c6f126913f1e1498fc69e930f9c7a44fa588c23e92980c6f1260140ce2ca90329afb0bac6be52eb806e4baa74cc1731d3114fe14c853ea3bb1bf48ee413d8a1e04f2697c5e11a5d430e14d90c2a4bb01ec96543c582420f1230fc61f24b947de37e91f6a0cf006c00c90669f93123c7e450838de2420a352c46d0d49338623a8ce0a44b0fbc912535d8aea41329adc76b02b925ce3818972a6b318ec0ae53578f2a1cec6cc535582da3f8a9a9c67f1fd949069208ea89cff06bc73f53518a4a16e20c1c297030e)) (q (ReplayFast.packedGroup 6 0x6bc7804f5f86f23d7aa46cb331d51522e052820a91c7238c267548986a60e7419e54878dd23dd43185485803a04a49c540f781ee4032a41d3710ac7157c2b1854ca6574cac69d51db818a091a2fed1db0dfe181c99145f78bfa12c42fb5481a29e3ef467a41378ae61bb409b41bd99ea02640de54778cb2194ca3b45d78bae1aa49b954779fb617549b940f9908a06946de81a701f24a2a73fce7f1c2937e63e88edc8aef37e42bb5125a24a0aeaa32c3a10439449615e81d322494cde495898f28ee14947bf51cd93a6312c1628c0c99f747b4179900519f5277e99b846913bd3dfea328beb059a31b2798d1cd224a0ae2728c60728a24eb2726cf7f1ca20fa47264e4b9c963cc2727ce4f17a951fe63e8c1905a626a2608cc250a4a308a4c5cc07186e0b144e347419822262c3a08c50a8fb31ac22b8c5ca8f7298c169892ea8f3307464b82d3135951de495898f0a4a2642a3aca41156629b2608cc11131551ce1ea83ef1c7d4f46803820b039618a49e8547199c2274aa37cee71c820f8c77a546d898e407499e4c0b85a6302aa35cb5912ca0b4c5c154699da63b2c1ea8ec8a8cf38e41f68eb2a8cb26444d251c5841616ac8e2543da576120a958d2b1089d4f5637093d4818b0314a1e432f865e023a6ddc7091b75518e312865ea8c30534799436f8aba0dba8e1d1c30bb64ffe06480c527fe0902a2fc15d142614945b8541ba046412c8a746618dfe19822b0c70528350a0e14185d48abb15742b0462b8a624f022ddc5bb0c5543fe36390fea8bb1bfc784545ba2be476a4a0c941157946861c791a11b595166384865ea8af404c73050c98c5a4322a2ac4c7097e14f2a29c46b08d226daa28c6d90d9e197a679c4c919e50f661ec8f6693b30b4c5ee498b93162764163899aa89f294c63d852518f150d64e1852513894f4e65e8a670a4a32ea668ccd1186a0b4c4e253bb9386333c1698c32a3cf30148c1cc030a4a2afa865c54923cd0d8e1b1873e9f7320fc7dc91829ec3432c7b051c785ce471a935c2cf21f91ebe22c87ae851303bc14451cf8cf6473a878c46f2869411e1f793baa04305849e9449388de124a0fbc01903ed2a5e932926a83d707ac878468782da40822d1c5a30d0d1a0e2ed8a96827b1bd4823405b80b604f21e2c68307894c2600c84cea033064c80c529185fa4c22098c1690261426637990989017117c40545ed8de617b28a8c46f17c5032e0659290a17b42f48a8544d986a30dc2f78c2aa77311cc4f0509da20a50d44e94e698e36068484e4e57928a2b1211ec11f0479393e1f28e6897ab2f549dc8e5697ab3d447aa83f51c9d2ee65ea8bb90522313aa25c2971f9d39a61f58e68a8934bf461a544797462d8c169896ea88b319c618847318950a1661b8471132d03ce14290bd01e5510e3cd830ea883285456b8b58a87f1d642bc4415a50a1052514ca851452291211ec019047a0afaa1ec0c902c950eea088a5d0f3228faa1cc41f197150de4978a6305a628fa8e5c9a5052225e251ec0df021d24ae51e892a9a672d8c6998b4e947b472c16982c5147924ae49f892b125950d623a847919d908d611a82b8a6cf066c9b384808bbf02e42ef5433984a108460e423d839e08f415e5335a66a2d0a26ac4d528634cc45ae4bf9858a2fe2a17c469186d50ae00c80dd0cba40ea9f4c0dd27d14b7630c92dca20b126c882942aa85b258c5ab82d316e950ae0aa846908d6271a04dc6fd0135475e37791d7094550a6236846718a1509e92c80f10692044aa12c6231829125e24b86e8a47b1c0434093e90d6e092c91e8ee8a8471c0435b408181020dc2a10c16b05e5507e2ea911a95af0a4c0ae4945928a0b4c56b541d8d024fa2a0dc67f0dd1160e2c193b0959b38544a38ef092832b341698940a8333a8475f81b51c19505e7508e7503623afa9ecc6d927b1486e07080df004d479e26d921b0af5160e2c1862123cd50560c981a72033063c80c54138c0a166a9c2d38501f550465318a5d08e224ba843d08712690b0e16182cf130d503e1e58e60a81b0afc08f939d0575502e23889aca81306540fd5407845e4f0a663c46b08d224fa4e8c6dd198e32e422f89c08dbb274436e5405a28224c42338934a28311ac8a0540394962a6c51b893928031bdc8f9528388c6116463b462ba5064a2c267432f8c560cba73bc1b11ced16862d087eea7ff0b940b253998032006c35951b180723592494c93d12520a3c4964c9f993e4e648d889b693bf114c4ef53fd80b603c419e4e7b9cf63842306c4bd099218329efd3df23fd4fee7c880270012043a906cc7b241a294a9fcca3f23d229729fbca3f156629729faca5914ae106c52e53f394da47a452053f189024d9c24453ef81f601746ae4b339de206d470a4207840e05741498b32a7db28bc528828f15454fae63b90fb18314fa638086b28bbf17542ef825e8bc7178c12e53e79972217c61553e58c52437a9f1c15f1e214f8613b810c9ec305d41718c091fee3d82344c4090dd11a16344868526e14f7e01c81108c9f1bcc32751bd89ba46f477f4e69a77239a27c2c07b07313d862848f8486ef0ddc7b053dd8c46476a9edc6e10da6198a9c4c5072515205e17286e9102e4e229ecc5670a094f5636c93d4a7af457c32f51df88e2477a9eac5670c514f4e062939ca7a31454267470b8e16) (ReplayFast.packedGroup 6 0x3336666846319ed4e069c0824080bf017c0134bd78f2e4d3a5e7cbcf06ae2f5aa08c6c7212d331e6638f48a7ff05b425246e795462a6c238893c893b1b9c24e53d7878e3982325c6f50c95116e22d89a918e2117c63a445b88b6323c23189ac88b7116c23a89aea6d71c249eb5335805a00bc7004b45997a50e465a49dd968a2d5c162896293a31b744ee89d0850b50a41424a479dca291a65bc45508de26ba5fcca8715022914880893483bb1f440ee837493b332dc5fc89d905520b3465b530d984632b416989b2a10f0c7c67a4f699d7e3aec31f8ec28a1b36f40d2850d00aa0e626bec85f142135ee6be93351af53d561cc8f23813e4daa780c0c52555392e7268e4a9ce340647914b35966a18ec5094393975e0e4a704cee707be3bd21e2c3c5047d2f0e74f8e7103663822478cb0b1216325431d8bc2912f23ec44b82c511e138b61cc83a49c5725a45bc84631721389e33f930c865f1b6c1974e23a916086a710d38d043529ce7168e231c4e38840d18e2a87a30f4423b847514e50f4649f8473126100961e8802497f32fe461343d99e8e086a1e8c3d107b20fc478043d987a20f647aa4f598416086a7a4d0871501274636e947113a13b365ae885f1725178662589d305a633b215dc7d1222a0aea012c0251e923d641e98f6885770aec15c85e11d99427629285b49f3714947cd49dd93a2116c23a89dc93c3119ca17445d93c211744ee4155a13a05529cbd48b074d4e460b89102a5930b8496452cf8b264b3a807d1151aa6403a8f8cb5d11ba2e54857d0af269d27ce45089f326ee249a846c6d90dc21b9424b50118ab24e5a7a5d3ff04853d1ea458f8d086d3c061ed8f469cd74e4469d4cdf93ae27544be8953112e18ec49a4b3199be2cc46764e5d9e02279a600c22f280e1b6415d4759986230044e0457b8eb215ea729c1b51ded283e5078927058a28425dcce6b1e9639741ef8e52930342342274929930224a2514cbb914510b0e16191f1132d13f602384fd20214fd623b8938a39750dca1d4981a3960a4c1468980a0b729045368a731262299c169905aa60f44149838ccc8137170c04d4dc18dea37049d0c6f50c8d2d4e0ae8b5d051e2ce2471cb53287e238a9c4c09722914af62728260a46b0d9c24051eb811e1aca02fcf9100bd18a63148fcea3a343945234f85947e29845128a63125e4af452b4f2d947e50dca0892349df311ac57a4e7f9e76082a471cb5311c502168a1808492834e844a0439387260592717c355086d1a6e77c8f2d0d363c9a6bac55d1db9178e2f1919a993f01d47c24b33a3a2235a515c8a711160b4c45b47598eb20c323a2c6f50e89063e0168e0a813728ac04d85c70032022c107821301f236f46ba8e7f031e2ed487180ef1fee044406f86bf0226404c0bb93f5166606241268fd327ca0e8c26385a32712120464f91eb1c5d4fd651f892f14ae297482d947b265f3e8c90751eb836a3dba73fc08b2946063e2e3809b0116083c6ba80f91456064c0c78ff7211632340bb9393279135d63838f77200614c4a0a4a2b8136171c04583530f77083c6de41af914e1e64458409b8b8e022c107821301361c1c3328f772006199c298862302223f4c3dd8e05035e0e840bb811301ca28fc4fd88a914b20b6c0b78097091e28aa0d7c5c70e0e199c3118621035e35d49fc8a131ca250da6bac5c70e0e199c311862123d528ae49790d90236046452d92bb146506be8f593f48137022c10985c701360e840d78ff7211605dc9c98bb4835f022ca5194a514c2295c6bb841d14b1026e04582130b8e4cbc088809b035e28ac82790e3049a39fc8714a2b84262ed20d7d32f0b8e026c0d7808b042652448458ff7041e0e746ba8a2b1f9e18b48f5d193291128ae51588a3280a47ac24f8f9513fd35d63e78dfb02ce28aca02849f0ff61ce44ff88a28137022c109949121163fdc1078d7506a60e7418f94a50b3a1f3c6fd8167145650145148421149e282404d8a7a93ff4c7c8ab809713fd4cbe0458213041e171ca5194a524060d4c1ce831f294e45049978a77149622c45028ec721263662997d32f0842293a8a0c935148a2a048a0885ea94f299c5368a4125b224c2a52d4a10115528e0f78ea8a94307bc702549f94ba28fc497949f14b529ae5368a41126229aca4fc45910bd52768a18086a7130064047903a9e2726ec61582c517f914167368f12882b4e24267850508294a1694283c683a3074404354938e8226342108990a87f073c267519b84ba466c13041d180f607442b3520b89b650fc1874e7f9cfe413c52b8a5d147e24bc117920aa1c7438c5094d75976a21146464d5b82ba35d46ad4f7f83de09824c8c9911efd52169238110a58f007ca4249eb93da27c42b889ea8b77171ca49440d94c2296420e8a56850f10349de405d80ba0a1a181c0f1092e16ec37092c70605526e23590faa9332a343745497808247fa207c40f073152562108a44a8ef13b46c3534182ea4d02945c0f11aba4a2c0d54a6994da29a420d8a668ac706142b1938728ed524e3b5821ca923054c0b08112a117054484548a3914622d2a47c5072795438e56b8b569e032b5c5544e1f868a017a0eac1d50415356e6ad815c9a8f438c34340a381464312143cdfb066a351c2878286835f06bc7808e1ea91716aca4541af836206bc7184f01836a))) (q (q (ReplayFast.packedGroup 6 0x145c1458b471062262c73e942b18062aeca5a87590752499497d542b968e39f44cb816f0a2e0a2c418898b128650ac60286f705e61e443ca8297107a1ff44bd861b0c92179c8e4819b0eb2114425154b58b2652ce4dc94af873626a297dcc050b5e05cc418898b12862afc8f382931f8e373442f89b9137a26a422881f1172e44c25a3cb5912ca0b145a34b3f85860ab460242c38d9a0b0c5ac88311ca2262a366c1f112850b0e4a1883113162d643038c1903e23d22156c2c30eb223dc4a1899717be083c57d82ad18520e7460c42ad82da166404b86f505ba122c0568b3f0e6a1ce415687bf0ff61b3476390570c2e0c7c89e92fa858752bc2f3863323ce300c3ac887710f220c44c58943058623dc0f8819b08a2264c7a6858f0b2213643b185e91e2552be31991e7180623dc7f0c75925fa498224ec451132e20c44c5849d08fa52ba24ecabf08a2301478988f7132e2f7c08c887710f20b0c3ac92fd027a1bd43fd8fb70e72209406980d1093a455c049809518521c4c60c8815073a300c8f3909d24c2264c2c78fe0a95f23dc6178f13157e52b460194af296330a41cd8c18a95f05a45ef8099015a1cd439d87bf0fc620a467a885921320c7c6169259180952b61d08c18a3930e844d44831906247244cb483185a620c2315d0031eee18aa83cc3f720f1035e1f4812b01ad52ae04d8540a9530cfc87c408980620222a53c1ef0115529649382d3142142ae33e90ee9ebf3d7c7b84fe7a1563f9aa4fc09b0435525e0f38f58a6471b449914f4980323d229ebc6ad0d52181c6ab853aa75b07947105265803249949d640f581ea4f5aa49cea506f23aba51bca37245143de87b8436a5f3165424a479f8f3e0c42295c52b28a1103e0af840ea58f4be432286431df93b26809802485ff0bfc1f692c685ff3b241eb8e3a82c70bfc0b153039ca64c0c8af509b8236426a255c4ab0e1a0e92a34c3570e6a1efc8534d1986ae429a387c1750e1e34629a4c6ed0ae2453a7e8c79726913e2e7c586f91fa13e2e54c86f315353d2693293aa838b152c0e24f21a7b642923c1c7831741304e60990328a73138429c4f1d83be022a78acf8b1e2a3c741e98f208d571aac7a453219f2a02aa8e8c11102ee525a87ad13725c141be8099015018e043a7a2c017003e01ba053c04d014d39f62e181f11cf9118623090f494af296c52b845f125d04be0b4812e9523474451149eb949a2bd454c45778aee27aa51bcf45146e29dc502906f15213d165598a3113f2290c9908a4889ef13dc90546318f920eea16ac37b1e890b461688c6d05aa2692204c4090a1e17743185159972a2e642b88b789c1333cc88d4d49a1f62d62534ca6927e51b7e36f82e50dae0b8ca498d48947b4564704946881d703ac51e5111a22204ba362c6c50c91432614090c921bd524e3599492a8e71a04a22c7030d6550be3328c150c254fd69b986a90a99488e52c841d14c14566911946881974594065822886773dd419d40fb81f6456419e51eb803213cc8f54cd18a4a33428bbd17712794fae824864ea37b24bc4da852513652ad623f81a88b9b4a2455a4115a37a0452115c22b0b9940c6508903114310c6627683189c2f385c755447f897a11fa223c67f088d112e244844a856b031415a92aa8afb0de42be437786fa0dda9eaca5d27ea329a941d3eb13524a0c63a51afa42e527a87bc7750416522c8d7471d89ba1c724f2d3d52785251632290f685a3251416882cf13c94fd62928ca4a7cb22ac4598571116d4f662df92d0a3bf1bbc25251a7a3be469a9cec3791cf54e6626b830aa6eb5114a1489e198562784a22533f8bde4782968d42f273939f6150821c9ce33bac73e8e12998f01d405346ab998e4fd454e462980d64dd22d4c01b22be16a2273c6ab0d4e160427393e50c52176c73841ada03206b2963c3d31c7d124ea398b6288bb124c22e52a9820a00e407f949ca4f704641594b8397062e4c5d1847316f92e0e93d8b7908d22e0a93dc46708da2e628d0c1f7041543460a8815f2552043a66eccdd04c1394e38486669c2f394c70b48f386a204421ffc5c107fd15868c992c68927124c479455f868e4682173c70925a1076e171856083ab1bc493d409d813a07520c3c55f03b503060c380c081ab0b9c06a4a8d8da22a3224ac48f09290c960b490d085f70bec192507d8dc24f62734d33f20f937567348dfa93bf1bfc9cc45838032160a3e9c28b1ba911763e989df08b9528e2c78591100545de54a84591535090e8bb824292870b0c4a1522387d6488a9e7c1f10115090e7fe835322c64f3a064c2430482032480442098e0611f49a341db8412076aa44c06d00d6009a846c6d1211951ce0b888d6a87f0d141cc51e588de064283dc17120f53ca61a9839b06793c967948f210c7e3c922d9c6f30b65463e149829111cd3336062823e91e7463c6664891a3ca224447982c5113941360b4904ca15342a4a1d50f5a1ea265a230d43f08c2269a776d4731dda0f5c724547b8842107466154719f5a1e529d1d3a3075114367c684370a1950fe231847918c11186230899ea87705dc0864d2182ee458a5a5cb4b1a422d7aa1cc33f1ab93d8e7318f7307c63d8a7aac019067e3d541d353a3867e4e8aa17c2e5047d4b1e00c91b5253924de49b8f489677186c59d4cf7a58e06a2579c2c515e5) (ReplayFast.packedGroup 6 0x254457991fc93130fac1f689be87f302e41fc425fa94e097a417c4db06f2467441f480380a21fca3e0d4a71c7112ce05c941e87e30fc44df42e995562d5c167896285c730ac62885711899094e23187c082c34b1c78b8ea882a70d4470f40b982c2054c18b80b882c300f405c415381720d2c1a6816102a60ba417191852922043410d81f104a641fc259464b8c36192a05cd18503de02e207bc50901ed1cc66ab86668e2b1beca104047808e495c31f87310ed9036e1be80da80e71c54039476d83663e822bec38f1f75078620f9226838b136c2be407383c20aac03981c48e7f1494531422b816e08aa163c9cf058e26220a5c14b0bed1c766978e608d8b086c10583f583ca08721eecaf1244a0fd41ee8f668d2305ac17c468997aa411c72783f31ee518f638e8d6a8bf73cbc3b645f9903e3f2c3bc8faa8ba31bcc9a845558d7a1b12280c70126cd13fe15693f289e3132435f81aa884f133c04785550d6d0ff60f3808a86c746d47c04359807a092425e84c1202a3574132d1930355036667d837906f603647ab91ad1ded093e05a85d11981036667d837901b2529c767417f819e4de206cc0d9235a449c70c40d99fea15a403080d9248e093c8d6831d067e3bf47788ed925521994963817f1aee44f4991848882ff40541328eea81b333ec06c91ad1c8903667c184f101b252a476c40d99fea3e0c2788efd0982134406c8eeb02fe17441fe8e9e82ff01847788efd07de044414580490056152417e83630c7a0ff474f817f016a3f0c74e873f0e8617d44018713106a140427f83590bf60c8c3488fc887fb43e401e80cd07964454a1c902d27050d8e77883ef06c60f2c1fd882f084d0d8e1f78e9f0bf202d48cf40d99de23bf41f780b700560ff41b180d8887739248da807f044a10ec73b815109520ea41d1859f0d120e6273bc0f122864cea724c4a70d5a12226a4c5bf075133eea538ee28dcb1b843724499849e46c222fc01909310b9622f909a8583029487b428785ca0b020a7c14f050d1ac61279214899b093c266440f8e061ac213ac6e104e9015602a9294846b1b84207409f813e499a08fc11f046902762d2809c999f05cc83d41d183a2022a603ce8d19f5301600c93d08af7136c2bd48e38032238a546c2e528191b963728a8c83bb051c0ee4085849e0212143c15f050d300e00c91248ac713842b144578ce2115c21746b18cfe1ac25ffc0411f312feea528a1e8b531bfc2d4945c97b72f6c37a86f718412f6e65386fd18492d569838154968f2d1c37d86f1199d2d1e61986ed186d2cfe8be931e95e348947b14abf82ba0a4459e4199a31610e42658198937f529c724498ba73e1c824c3c7bb0115250e018926291df00c492443c5900e4e0487383c490633fbc1d447e58b4a42aa36fc37d180d1b5e149828d17b51a6e3838662849f46cc2e382e905c6093c05c918503e21a6c17482e3049e12ce36b86e50cbe12cc92383a10dbd1a6e7e9907f01710c4634d8f0d1e0e1a5c78540db82560fcc01780db1fe60c42366c2a50d990bfe17f921c8f4f35245be46cd814a086a34ac019225247fa2e7ce771d45160e2e782fa893b152c3d391c08933048c804400b801601140e181f503510f1e1e683c7204a3d148b142758da209d496842dd9f7a4262161c41b075a114c0a09062855b20c44c58b47092a160c16e82c505863014366849905160a5c55f8b550c360ab461484911286300c8f386f30b26426434a88230cf220f4617864f12e64bf2156c4950b060b1460c84950b060b141618c0507360ab224cc6cd1062262c24c819b092a160c16282c30939126624a858311de1264418898b1e261b3424a8583058a0b0c6028c030de6261c8ec8973185a30bc3f285932961261e60185e7092a160c16288f7058630148f38fe0893312644a1c4950b0623be16294ad092a160c1628b3e893312542c182c5058630145aa861b1062262c78985e70d9a300c60c91e70de60b747c78c3112e60e6c6178c29091a19e424c4583968e20c44c58583180a23bc15185fc91df250c418898b168e160c60282a30032161c2c0945a8eb307c4415458397be23bc2c18c030df620c44c5894317de07c44c38b550c360a3c9a78791107a26fc56c864917f6179c1cd819b24de1d624dfc5832305261e319858323ce2f7c7848bef17be23bc2c18c03092a05ac56c8bfb07363dac3ac8dcd17fd160e5ef883113162d1c4a185850b06301437b88ef092a05ac1078abf15e20a4c9ab82f28b070a8ca1585828fcb0b7422f87e49057181c7a493b0892b125444a47e58cf212343f24495932e49d46018e7d180a4bec4e094b51062262c4158973137e12344c3867922d62d5416d8b47052e47644de8495157d45ae37d82db051e186c8b5934e9057265c93a8c031cfa301497d89c1296a05bc2b4882b1e130a4c55f4e7d968e20c44c5894300323c242c385811cfa516a784c9971e1220c44c58b4724ca17f2784c83113162d1c303894300323c24922932324f24ec2784c6ff0c0e161c2c08e7d1e1149d64cb8b471062262c4a1858524ea271430393ab248a50ac99193a924f31144a2c828b10be1d6293ac943132e05bc5a386f7041e253c55f829305e61e543c689a90ffa3f2c1ce83a113721d6493c915503f6107c5aa819324ea26f2a15c0190c0e4fa2932c99702de)) (q (ReplayFast.packedGroup 6 0x3452214c4ad25821f72211cfd300750f062e980bb0781104e26b83d597660c3a1acc7a91b3d0c2e29984a70dd100ee01d8b1f06160d648d68d6307de346a1acc03b1f6200f458f9127062e46b419f8d6306b234546e48d0a86b335ac6aa430b80763ec4893830b163e529c1ac8d6307560f54211435986b200ea185c03b224e3ec418585f5248e0cfc20992a31a29104e01d830b0bea491c19f94a71f620ddc6e5918d1aa90d6619f92468617529c6af880d0fba00ec8938fb1163e2154185803b248e0cfca538fb1163e345c31f876d06b234f2185c48f0916345431f842880772c7c209803b061613746dc403b882600ec3f8802d294e4f3c58f8d670f3e35ca01dcb1f279e370c2098db90fda36c403d80870076353a3f8c413279e2c7c1858dc31b7234243f887ed0ac236c23f6c37b0fd91fc618584131b722c7c26ec3e71b6d0c2e2098b1f1646104c18594a71acd0c2e9e7830b08f7529c6b9430b963e13741be847b0fe21e841854d17a94e35b23cfc4dd0f3d11ee1be847a8f3f0df43cf847a976301ec03c8bb08827104c66ad4a71a9d2c966818d351a4e0ddc1bc80028827104c42ad4a71ac51e76016802f1a05104e58f83eb08264f3c3ce8d1710aa0de45928d151d2e341a42acb1f09ba0fac31384130f3a342c248848b1a1a2dcc1c7857d098e4ff4a1d8cd48f3b0fac6d046278922123c24584250fba1f842fa87a10f39104e58f84130c4e0fdc3588d2a8c4f4f3c2098ded163e1ac4695802f0c4e377c6ed855f83323742209c6b11d262c7c1f593cf1a6a104c693835d0e323532209cb1f07d60064018807b0abe06646928d290826372442a83511a613a4e58f83eb091e122c5d990789b43123c2458bb31b41377e1ae87191dc1012e248848f00953726247848b0c7e4a648c64d6b8922123c2458049252e0c8a211c491091e377c3d684231ad6372a211c48f091618fc8c68423253637226efc48f09161e1c3f0929f084618fc6ef4e85891e122c2124e51891635e41cd8cb89af312446584d6b8646012468a4bb19b16154c6d84b25891e122c31f842317624e62591c3eb25491e7637183228c6f13746b590410f3a12dc31b47a98f52463258fd4a71af10dde248848f25250d761bc835c85ab0ddc16a8f52963b3d7c7a844338f7e1f8c1c686c708652c6e7ff913d02ee1c2421e928e8bf717ec42b4b119dba131c76e8f3f1ae918a6009801d0c512c2e9a790db19e92bf64178e9295c305bc9284aa59fde086a4a9c01920ce07247c881648bfb03c45068fc484870e6c1a2834704850d7e2f3835e88ab115458543818c0e0e042fe93272076188490948c780624f7a22ac45525ce231c1d08b1f02e2254c59286ef073a2c4458d846d2629254e1d08b1f08aa14dc463839d163602645008afd0dfa254c55281f11ca22b824a9c8c724d6254a500c213011511564638b0b140211540b88f0a88ab3a1457e8a0116162c8c46383a1163e1bd41ce85c316222c6c8ab87390ff6128c228845508da2c749a98b249ec73e0c1a94e8594022c2c7428f0b87422c7a742ce851622217c23789529d0b0a2c5008e8526822bf2500ca0104353a167428b2296431afc6008e69280d28065008fef05422b82500cb1f15c22c840c58b25140211b45884a019646280429288c71e9a15c45884e85852628021b7c6e90cfe0dba72dc6ed21a9396674e8f0a9c4724d45408a4526722a1a704cccf1fad109e70485bd1c121c0425943dd972e145421341ada03206b426790070acd0f6e1ed83dd1cb626fa157c119055d0f6e1ee8f63137e0f6c72c48318b860e940f488311c45173e2e78ece9063084c4184e779df606c474240b9817239da21dc0b908751cc605c8730884f02e42134f9381723e4a7d5c0b923b51a5605c86949f4302e49eb462b817218aa19dc0b906753e7605c90f49f3302e49544f8f8172526215ac0b905693dd605c93f4999b02e46664f738172527267bc0b919ed3c0605c8f00872702e41c94415817210527b3c0b9250935d605c8d74829f02e40a7430381720c0a7abc0b9290d3cf605c93cc9e5f02e4a4745638172158a062c0b901893c5e05c93bc8abb02e42ae436f81720dba141c0b90505125e05c84969e2702e49fd4f0d81724f2a785c0b927813c2605c8f3c9e0f02e49e4443d817210f274fc0b927493a7605c938a80af02e402b4e7d81723dd2724c0b92555206e05c881a9c7302e48f74d39817234e2719c0b92285175605c85d49c3f02e484f4d65817235923e7c0b90f9d355e05c8d569a5f02e489b4cfb817244a2027c0b9009d203e05c880e99c702e47ed454d81721532004c0b900111ba605c86e882cb02e40b247ef84061fba3a2c895138a26e43a289c0998302e49df4c1599c633c462692cd13a91a6e1288fa8830b02e40c294828c27087c2f380cf04bd0fc61f983f08193032482845db802a3e722ddc5db053e18942dd8c148bb73304275869b0bb6184a34dc76b0d35184e30984e10ed60a7c3128757043933063b58cc10c4a0a7c10e926d24e213140884cc18c4a0a7c10e870709d6501c1de86628d37189414f869b043930460b792da96a715c47194af3982228fa578c0b9020644a24c5c0b913151e160b4816b11ed1d3e301860b099d099e0b582db0ce61e1423b927320b2099c3a749cfa1be2d4a4a8c099012e) (ReplayFast.packedGroup 6 0x7ce00090d883d7000439141ad80021d420d1c001101106660008804831b180c3058d1e81e71aa437440c1818203ca0c2d09127c1052674e81aa827f279c5548e5d051a16ec55340cb9c9e2f5434483f11cc502769999369184e23d48a291490fee050c87040899952243c4d88c2115961bc4025d26b02863cd201dc03b195226c423b8c908077514ca058c96801b022c30280190bfe166c01d8f09247e19542e187070c0e083c14f800d0062498c8b883dc801b48fc947829f0e0e170c00c8213041e07bc33f859b19c619a4145804b073a40e47b190651c4e00348da89d11f0248ec51b8e4d2281012e0f7867f051600640258dbd13ba46ba025c67f1aea0f7428683a2808b0b5458e403ba006170c3838605003217fc2cd86e922be00ec2b381e700f212d43af809a807741a42b0809a800b13842ea84ce800300140008d62800b063401d4001800a000412c83ed005e123c24584250fc21e8418784db008a37dc0f98d6c808b0964000802f07da123c24584250fc21e8418784db1d2e4f3c6b94005800209641f6802f091e122c209400382ea458a000c0010076000c0028d231a4a13b4006c33f062900160018005294e353c2e9803a800b0004299803a8007000c002800d02ee011401c803b02ee176480a80190186009c80582571f8a1a5402980ca808b00ec2ec901500ea01dc3e7400d8076176480a94a70032030c8bf80390612011434d800d029a3e04081810502ea1c6c95d9193004e01ec03c808b03be012c3db87671a8a352c6ac83bf1a81012e03c807b003200ec245804b131a182c850867f0d5e1ab40d68303013a527a025cda30aa63622022c0750e49003601c800d00ee021a006c03b0bb21f3c80a40058006001468193cf1a6a00342288045009500360068089279e34d41cd87b51a5a0df46bc4089801a02249e78d348113000c248848b01124a9c1f2804b06f232ca044c0011a4a123c245838f0656349c1bc8cc2801b0004692800300761244245800d190a0e3c648843b0f6900360028d03001a00046928003092212340448c8318fe1ed425484a7087902260008d25071e349c9e78d35008b37c438c835c801b000469286cb092204fc0a486c3091e122c64c8c81121a0e3c1cf8d27193631cc9ae8379159207c469a40058002250c6924003891a123c24580031a520f4c0068425000a18c43ee400d891e122c1e980448007000c247848b084635b46af83d3001a341c0168045884a123424787dd0fc21f243d084b10771003600084231aaa00e408380530692133400c8103072e3c4a001c6b10006108c683400389ae123c245802d07aa00ec1e98002800300ec00680011bb6066469480039fa6357a000c089030a00040018045063e0d4c1904185800206143ce800309ba17d43cd81a309ae0c3c3da8d2b07e6379a0d1c001000637a46988d150eda37ba044c0c31f020c7c01d85d9202a44f436c917f00060114000835304ae2dcc21d8ff708990006000803b0d62063468d4001830a000c00681991bb637a48c683590f560fcc3d981a30002154c6f680891b1906660c28491091e122c1f684250852189a0c2c003008a00346da8dbf231a1eac3d98185033236c42a98d8b03d6353a12cc04519a906160228db7000600ec0068db50bb20c7c2458db9030a0d4c684876d1a46096480a916516dd061602280031b7e46343d587b317621c82001c003279e11ea001c045001a000c0c28db5000215846e741858076176400180190ad2138418f91b50ac213bc809907d2279012e69381991a59000e01d84e1008a0034001804b1b6a34242ec83770f561ecc1838db9033236c42a98d8b030a361c30885c71f410c1e02283770f561ecc5d88db7001a36d42b4845106461db41bd8d231b62327401d85d909c20c7c01c901522fe11142a68d8700322e5c18343239ca20fa43928d228097000c0068001009634441e083e506fa3942025c00109b615a400683770bea1e6c423837d07760ddc2fa879b0076068c6b7832303322c947e98d588007145c001804b06f20df426d800d06520f066878d1303323432194c3770bea1e6c00683290777376c6e78d6f16e634a2194c3770bea1e6c0d18d6f06420c8e6e98b731a590c8601d81990875068e2af8de68097011474b8d4e80071b2c248813f02921b0c2458c7718de0e7c63c890921d616e2000c491091e136c1bc835d000618d4191879b000101167fa803a801b00ec7fa800d009636da006c04b007600341eb81a3008a0f0483f88031b250036247848b001a1f2c3ef8424808b1f2c257804b007641fc8c680451b7d0036248848d091e0eec1dc800d096e0ca43d687e11d09068e01d8ff51a45012e248848d091e012c1e981a307760ee400287f08347124424787cb0f0e12bc3d08321064612b4371404b8076012c1f08d2b00721a6c6ca8da50e4a022c5b9807903be37440d18d8c90070944867404b90061e6c2fa804a90071234247880307760ee400284b189620c3a401c7cb095e012e1bb804b231a34446c088031bd11fc600684b126520c8a3f6c43925ca3e723dac3ed07ca34b23d4c235021d1e7e19582288baf188c58d44978032125a00dc65926e6175c6ab801a8edb0fa46b54259807609646a745d3867e0c62299d07f1b5d0116248848f06ee0c8c684804500661ed226ed18d06ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c424285230a3a1134108894f08f62704212889507ce0f0c4de861910ce018c0d9870f12f603a48a985fb0efa1de42cc85970fb620ec77290e50b0607b2242c89508f627040b883f507ce0f0c6e689bc88f747242264425889a0f0c4de83f5083e1092226c3c3137a0fd422683f50c6624c4a1a89c307ce0f0c4de86190c9e210c42087fd104a225424689c113520e6c84c89b8889b10744dd43e7890a270c23d8997078626f41fa8633112a24c4a1a844d1382107c6b483e6890b11ec4cb828b268111ee24583f487870f0c4d44429873a1d121e1c42907850fd61fa848513890fd624884a71386126c4e28931095a265c23d89bd096212d44bd861d051a209c3c8878d0ef63f2c8a98d510326253ca45821d07ea071c24a8ea0896b271425389c30922126c256899708f626f407789650a7e12549b289ba89631244253849b074d12b63b589c4894f27143b584a687ff15fc1ff44a78922265c4e2893113520f0c4de84ad094e2aca256c28b051a49b4312897a894f106c4dd4491938a2704222c4450ed6265a222d4b3239211144de89c30df622540b78931070e164c1d2848f12f60a348f68abb1e361e440d98dea891f0a7c99283511b75123620f9268889b4c6c4b243e7a216253a1e1c99707ce265c22689c50c464bd4222870724da0e841e1828b1382030c42f85bf220a473c374444d932e122c226442982ea02e21f4c17501e20a9481b94270e150f9e49883e705160a4c4e2935f08890f9e44a806101e210a44dc839b206e27044e291f515650f0e1d089c101e221a4088810d1ffa0a2c0ba89971566217c22889bb220a1b741f383e9084219fc27483c3137e2714a098f08889b1bdc44a816f05e61e543fe844d138247d48aa444da3921134245c293126111362268d7700c2225421494b2889b52bc44a89c305164d3c3c98825137242644984445912a270c3119259063e11ec0bb8445129e52bc2ca809713720e94226838c890b0a8c4b2447b81e2225492c831f138211ec4dc9037135111ee0b786fb0132164c67a94811f821f0c3e385170f2e4d3c929828b0d3a50944e34445a4b20c7c3118895138605dc22289b9074a33d4226c5fd0f8e0a2c5eb44458e1205dc97a839b0bae04e221dc1c7043910a60b780991e36408c98c86c10e6a27143df8ba524b110968e489c088471bdc209c09915c10fc60a6932c87cb2d14a3d8cc50836332a058c17501de29fa023c1b3008d014e00c80f11f8a3ffc08780530d7602c21edd13f26f50f0678b8e6086732aac5ba857316e103ee9909056801b1c1c1e0808b0b8e083c0f78213001a03ec19c946328a250541b783e4867300342e185c7034d03ee00685c30b8e03ec0d3d32315cd03ee00681a70116084c2df83c1236a3e6495083a10e0e3cf4244828b07b61352006c1a70b8e0ce4006898b07ad00362e3800d07823d94045820f01f6171c1b7800d0116084c0f783c107cb50b490b8a12834f171c33281a70742459c1b7809a834f022c0f385c70eae400c1e086250b7e1c1c54686210b86083c0d38665001a188c10981ef06720f941e983530ac235eca0b8a69091234da1f2c5c70cca16fc19c91670746026c64f872087af0d4c1eac4ed1ec50f061e0808a87a700f47d893b687830a8c2e383c1007a4eda1e0c2a30136171c2e181ef13c616fc151836f24da188480180310b8600640e893b286df1aec39040a3873210dc051414b8d32052c94641af8c4a06a62e3875681f7464c0d4402987a61724a53833f011616fc19c8347068a0e741d083d7279e464c8da82130f7603ec2ef820f03ce0a2c2d78ffd052e0f04724825f06de114401481af242e26444c6889121da333c4a88614835f24aca0181af21f624b4521914b14a100a604581df00321a3c354860b0dd23d5c84684090a8a074401483d505fe45021ead22105fe482c90c436f81160f4c19c8347068a0cfc1ce83a107ae4f3c8c991b5294e16fc2e482130f7603ec14b81e71ffa0f04724825f051600641f286b7172e182c1b7832f0cfe0f544e8923b0b390f961a38345067e0e841e983d70116529c0f382130f760ce41ce93cf232646d42df85c901f63ff41e0820f05160f9490b923b055a26444c6889121da50a44a88ae087cb24ac3558ebc87830a2c80487d105721174242824b24760f9207dc28b054e03bc07d82751a720f0437486810d161174242923b14d62fec69b43e58196388a1f0d39d24310f5e19f834701350f4e19f834706773e6404d4339867200e419d839d2326021c97f807500ee0fe4936433b8b8e1c1c19c833b1f321d5a19dd19306750cf6724825e8673171c8c983d70e0e022c19e833b0cbe1d5c3dd821311de00347b2828b06720e7c1e9433d8116464c1eb83fd2952170c3838347073a0e8497f83c1232e00347b28489067a084c0c087bb1ffe0aec6bd92171a6e28521ebc5c70e0e464c1eb833b05461d5a1ebc347255d0f560228acd28e90f4e0c0942d242e472a1e0c55d0af90cee36c862306750efe72083f71de90eee09481648773524c751439782ee4e4a1cac0790ebd0dee88a92ac86ef27cc50d435d9c4a38a40958e0286b313846ab853c869340640d443359f2a49a2194c39506690c8e00c859a8643015c97f42678032401a000c00104cd0c5600092c8860f000482942d58002150a12cc00122d9) (ReplayFast.packedGroup 6 0x1120adc2930a4a4d3417986c902b50f4631883d1126a11e45434631a80a198423a86311501198e0f8819a8cc3501449c863188a240aa1cbcff721160e5a316c297217918a61d592f482771f6c39d8403028a04ea313c4791d220b4c8894615874e3dac1d446118c8a051a2fdc41f229a41240f045df803218a2110d321093d039e11080e704d903ce37280f28037006c2a045dd833e3f3a1b9c35319b20dca2ebc17302e224122becf2b0fa612b2285c57d280d006e1a8801a8457188439840c7818e08aa1bac01506e9119637d84648653142c19445d389ca410a2e6c5810fc9053e2ee814e85070a0c267449d9eaa0ea20bec17d09391726a4b821c8307060c4f245c185d6301a117c22f1e610de61bc90ca8b7b39dc75745b38032486a2cbc0ef219116167ba911a850308bc140457b87fe39140d88e3489ff11e4a3842f19f56097a115c40b278e496a0eac3e30455051e0a38a9b03aa4c6c0ae41d594e2075427f8147153624f452782f1059e27bc53081d5153e22d40f88973152a15ec3a387bf1a320e6c53d457b828e2a6c49e82f1149e0b3c4f78a6103e225cc54a811b058a28ec5c58451116a1a040ea8a9f025e033c1cd857b28d229ea178ca4f127a05ac0ea8a9f0df60bc43ca88b51f5a11d4542457b9b3202ac50480611ffa451a2b4c57108e6125687f90b283ab24f40ea89ef041e12545518a4f05a61bc445a8da9141112565388a4f03aa27bc24a8a7b116a16140a38a9b041e28246cc87350f7e2d9c4b98a94892b051c1cf8a9a83ab293c5388a8508ea075455188b5028e2a6c24a839f14f51256167814715364db424a874b152a0d5451d847d216d075645a8a7102de07543ca82cf047b11e47d64147847a27bc24d81470dce2a8c49e88b50a0345248a2814324fe1fda11ec23d116a28240a38aa3271224f211ec147041a083c27f4147927a126c0a38f8b047a14044f788b50ad2293c2bd910d1aa6045c0a68157152a45dc978885f0fee1fec14587490e7202ac097857f80c241d22bdc569028e086a2b4c8b50a0227bc0a38a9f127a0834504937714e1140e2be91388a0324f428185008abb424c8ab45018ad224f211ec93d150a11ac51d8147153e22d47fd88010f2e157452782c52159051e0ae857b0426293c280857f14763ce449e8a8508d61c0424d88730ca247543348af50afa182c34092030b3a40e4181823d1cd2166c34181468aff24f4542846b058a1e62280c93d0af6084c52786fd0b0a22d4380849b10e60a2c2bf92030b3a40e42cb91d50a02182c2cd8a3b058a04648518a708b37160c47145978516081c35c8845201e1c6a2bfc57b0426293c49e8a8508d6418c3fd87390afd160e26b8ff68aff15ec1098a4f116a083c6cc8a088afb18b4590457b927a29c44f7846f0ad34da4527855d83160572281c46b150913fe551893d153e293c45a881914e111ee0df92b888870f8c201443d8de63e6a14cc29910550f361e69127074252121e6d1270b920f3450083d314e229b45338421279e29045599441179a416c27f93671f4641fc81443cd9f62449c8d683d308f6523404583e5041e03e21e0c4c70aba26021bac02100f24e321acc5711cb50c6e25683ed07fd0ade8c987f282ab43c49dc8154856b05ac0b7888e81430ab475d401b8036171c38483a8809b3d0c7328e5507de3d7200dc01b0546171c7a282b50c12140c650927101424f8c18d804d0436087415b820a86370a8c28e42b784b6071c72440a18b8e36cc7a2801b056a0064a2a93870c0e0d6435d810319f6486c3b582b70142460215bc2b70d1a110c2af42b580360a8c2e394550d763d1400c8dd7264e4f6c272853121220c6c0818cfb054609740ac82b50ed6082c8c0431b80360a8c00c85c728aa4af46eb401b8b8e36cca2a8f450636006403091bb251e006c1ba828b020e0a941e691f086eb00642e38db328aa46ec947801b02ee1aec7a2866326fa155c1ba815919f64f8a1bac5c71b6605dc837801928aa4a3c00d831b10360f041d2928f02ee206c1f88db30032515400d93db0d760e641ba92c50a3a23745ca8b5d12d22e6440c8b78879b515c73080cb24b24df41e68109087900162de80048abf4a3c1d44553897a1324310942e8a8b183c83f84ed235a33722a1c6f1256e1a8229fc6c90b6514f62e68aae8a6706fc2b283928a470984782866502b910263708409073114767f79341075113a600a88c680a703c4029841689bb3f4c8ba811083d71f640f544d780d601b409144d5a61e16d2119c23304bd13366679333134112de976906c896b0de42bd44b19e8a3322256d4a71d51129e014835286170e6c185449582de02645c090fc892300bc6f240818ffe02041b88ab900fa0592232c6f70de233fa139c01923264ac2062c26104be0314139824688c711942318c7c891b355c73e835285a30b4472b448b93d2248a212c8a3231e1092242d1930a5111ee04d91ad1c0911366ae86b9087a44549c2813927dd10a610e81cb0435109645a8905051a23aa026c4e5006a01bc65085410a0601343b586c487ff529c71b426384c6365a1fac617033106560ca88570d9209ba1f3c6530aba00121e1c019078619841ff9322878700642e093e884231aa435686e883db10940f6899708f627041f38ab283db113423d842507ea18cc4d4842907ea)) (q (ReplayFast.packedGroup 6 0x4cc3a387490f021fdc8ad821f0e36336c0f0832519d117165e984e719de104c67886eb13aa31342d491f3182a430460745a993aa144623c82988827139c0c58c4d19de275406a8293082633a442f846f0531104e06a82930dee2474649839b0826335a273c29909ce33a44ea846f19261dac62690fb26d2217c1698ad105161d6467844e789ce324a280c2a31bba0e0404544e7923a27540b4839b19ae026405687390f26139c04e8cf089cf27545d0931b1899127e48e8c4d24fa1e5439d89d502d221740a186270531123e237931c871703c481b4325923a0c9404c8cd70736324a05ac8fb07160a642e385170752312c1d3848f068a1a3c62686f910fa21ec28b821d043629140ef81f5086e266c1aa846f22a23fec7a686c70b1e06443fa87f70ff615bc03180650f021d243dc873906fe4c7c187814301261e6c3d28fb722d213e43898789038602d415982d68717171c60e8299189a0e6c61c85930132127c4cd8169015a1cd43df838b1a320d5462494611d1d127e04c8c4d0b26314417186ed209a266a247cc4b189a0b8c9ba8f4c88971af436385b8888f25bc4b4845312d911165dd861d18a50856500821488773fec3fd873902e2408c0da8ad4800b171400243e587ca4c9c9d54419941e40c21f2c3e52426142417b883104390f9617b8019043a086c2c0858728ba1a9c2d443c98876522a199c28d18210a66638829918560ccc1e48cbf011632e43778213041a115448b8cb902e2299c65d9103228a07b21e4c2991856062c5bc4333853230ac48b8a67074232ec0f6839b02d232c404c85930ed632f487585d08533245c14c873106660e8465d93d315b20e6c658433386660a6439882eb02aa4f9a199ccb9053232f448b816f0e620be43ca87fd0dee0bac5338333197608747e3815b1d323fec0f88cb10bce0f94228903f22610cce65c8299197a245c0b7873105f21e5439d841885330bac533829906660a7c312848f24e249b410d93e7040627440aa867f27890cce533829905d6245c199844519723a343ca87fd07920e7465d821d1ff607c4228924516f10f265338299088a32e474687950e760f2448b44458532245c1d0839b088a32ec96f8cb086672f2c5338299122e05bc65f86f105e61e443ca877b0f8a111c1d0839b197632c456c8cf51e3606cc18f8332888f32fc1778cb888330e741e4d15719610a661468b7917964b5c2dd862527862ff40f88299043e32fc3c181ec8667454c92c8cb485df44040f6409d85461d640454089928200ec0449233013a217c4ca4269a3123fdc78641d79baa1ae200dc3510035035649d8a8306662a2c1e48147083a035451c81d71532351c20c8a1a83af035451c833315160f240a38619150610743a8921103ae0a2c90480ef04d22a4c7f280cf206909a61e48751028e293406a8a3911662a0c1348aa108ee420c7e8885284d31d441e481d71436482435f828b0666006423e84470412182c4b984e71dad075e1e481470ea2293437b80d5242228e41998a8b0c322a0c20e88b302d20bbc42681d70f2a2a842f3878b04124d2c54940d594360ccc5458a8304d22a8406a8a9922322a4c244936e81ab09a4550833315160f240a38619150610740bb8751149a2134169828b2412202c077940705022a4c36c8511024e0352134c18b043a112c54c818b149a0ccc54583c9028e1864541841d116605a4285920904d2179c0f894728897062c5268a8306662a2c1e48147083a126c235905d13da142c90489ea88332a840c5906114990f263b58a8306662a2c1e48a990836293482e89ed0832286c15188b302d22a0c1998a8b07922a6420d846b093e1fe43ec92d7145a0b647728a930756112c3ac83a88793297c1e4828b0ea222cc9e7839b14f2026450d850110562a82280c8b30cda29321e4c751149a05dc19988b31506140452f839b14f2286c04c80eb07922a84336c6f105a643f21e4c4ad1d1e181c6ee83c91f6239b2280c2a314350fa62fe805286670ccc05cc17701710cce50d833315422a6454183e90842051c15193dc87d30ccc550818b149a2a0c54c846b116605a483188010f2e0fa49ee850124121702280c33315422a640c58a4d150641744f6850b0833418451c43e98316293454c8a8308d6418c4008797116605a414582a30b810cce54c8a1b07d21a1c400879706660a2c1508e9114990cce54c88b307d205a43438d4714721fec39c87f50f7e286c0788a830032406c516866d07564bd40a38df3241205d47d786d10d9e106418f850113da083480f8a07012e3b1c0578a7900c20ccc90d8d9c8cdb1a1c3fa87e31166305c54981270cda05d43e78091229119b6541846b0cda29321f4ca99150611ac2108a5f028e0fa478f8a4c8eaf071c600450188e214023a8d31b14351d2e08d916902f61d1c35e87e308691d16675829315011cc65338293197904b637d816f1b060b3c926926b0f2a01840a1874d025a1c8e067811083c7360c3c78769059e078a38cc06b020603f4719921a8e1f309416989b48e170a4c531464d8c9a41246c245978b2e45c2373c1190ce60c1a372c5c700351b8ea538efe8dbb19940a346cb80323a7a361c1771d1d1b06a3882ec8d43431c3bf81e08d1b00642c146898bce1986991913084df06d40d9826e82ab44140aa8b548c6305a41ac40459aea) (ReplayFast.packedGroup 6 0x4974071406f869a0d2c19f83d6806f007c01081110bbe4baa010c01f069641fc332401f8abe005e1e982a3004201bc00b8151006d005e1e982a300423ec414f8019002e3d2c8e184cb0982187c9b58488802f007c00b83d3029a05dc05f8488803f0f4c15180211f62529c14f82a50516114411f8241199a007c264861f021205dc2948d7b242e127a05fc2a52566443410e40178492005c05f42498e0e00841e9829f05464f6205fd1270e0e0f4c151802100de0a7c4038fb11f3e0c5c124865f1ffa0e741d084bf04ea37649d7402180320f4c1518491017e003401040bf8caa196c27682110baa35847b284ce804349741e982a31f6251440108491017e038a01bc159219a0d3401b8e1e81c74e8c1d4834d219902fe384817708a20f4c14593cf05460a947d89451017e0a7c01094a706124eac071946b224e3ff472c921681c70a2c00c80e306e625845b288d702d20d645a182bd16ae135c7fe437385160ad437882f30f2a0dcc4b888e105a63eb21b9c28b056a1bc417987950f7a03fe2b8838481c725d45d388e516d21c5460887951f5a2e341cd942c817f035424f88a1142228544938819288a287a010d3cf00320104083810501fe491c8408bff01c6402c19f84bf004202fc26f839b06e64ac4a22848689bf0e9c1c993ae89631b346b2449f9afa2862248cfb11fea3f52213d00b1ff9104e0108015271a072410e43e9991a12b20d1c61b03450efe776946e80a301441df8eca87cf50448eb43bd88d60a621c0c58723f50d5e8db8c6c864b1224192433d8bf210f2192c155247508b60218e0483d336ec312800522c102ee05d822c83970d5c3a5406f80823ea2028c9891c760fbc76940338066041c03780510962062c10e88310962041c019806f00a2062c0e5821d0436040c70f81591e8a212c99193ad271a512c12e81c71e021c0c1d441cb8066492425881031e8a01bc028869b031608740e586a90436213c192847d0751072e30385410c16180c0c580190436099c9c681e903962e5c28a874e864b3d1470f86bb02510c667438eb085e3171c39283a9074e0d1464f41978aca4cf20cac57108da3d3207bc58b19c5037e052943e80bf0f449184005800a09ec02f86e50221017e02f80df000a0c6400c827b09c2022c9cd94ab070206540cb85850abd037e00286e480bf001437280050632006413d84e101164e6ca5586590ca6017c2848ca1102e083c1de80f680bf001413d81110b8e14e48458ff709c2022c9cd8db301be017c10d40df84f6147202fc20b07524a3c0bb8585001203844a9400580be0c94002818b084d017e19282f10032138419e80df01c20fa42e383e70a76087410d85070e32419c0e4805e87d313845d643e789c2171c8528e20867b0c94213833c877714b4a11433d800a0c9600c827b0a5e14dc32c835121160c941f38563287e0cf410584b7074d0cf629b92e6864b14dc973852f05e200642d2938706c50bc6479827b8cba171c2a0865d0b8e33cc88d825704f60d44866427b8b8e1974679911b0542138482190a50b9109de3869026848b1bd432490490945001600c84e10c1a2eac002853a846305bc0b5889a80ab164c02a41db8132164c7df90be8187124471d40bd994e30945fb90611369028e13e825a80b32e5c40740558de616e2012cec9004a030c065403989be066c42580a309ca1304284805500b202f412e919b04c209ec2e3823116e600e47b9943f09520e9a05ec059014636ac7cc825e80b3137c991884b0146130402c81db017a46020edc4c10146076c8da824483b7137c99190df23264a0205ec4df041e1304051884b264601640cd845109c60a2c05e91b509523e641d483a72262515c76640bd84ee083c719801b0e4a043202cc509041a076c862900d19ee007c02c82f52265028e284868109be12fc4ef8f390a82212ca398345097e02f41d38df9014508c61f2854083c70cf415340c584be03141188e330775078614a82f0832f006406e854c832b132426584c11d3e46fa0bdcb9313a605ec606876b189602a448d8729032a33b43ca874d25aa0a620cac76b189602a40bd8c0d1236274c39487950e9a04648e686ff0c0e0a648b48451268e33820bdc9d3192202a43b58c4b003205ec22a8b930546160c0be9147159e078c14c417d8d0a400a0bdcb9318961bec4e9891b012e49ac56782a30eb217846d44135a206285a099c487251d02a65ca80d513aa24742738cef082633c437581330c360a440548cdb01d205ec62682d317421e443ca85a90ef620f43a690c702fa127c8f9813500ca09bc2f9864882fb04cc0548cdb01d2139c67780d50522104c678817b13aa31345d087910ef624743c68fcb032a11548a98197218e1e3c41987810f2a1d342d482d30dd6222456881e11aa6303c33992d50ab64c041118ff902f907862098c1502f74c6c0548cdb09ce33bc06a81330522104c67886eb123a27540b48ce908e2107c2fd86a11bc2351c2f3808b03e2087c1508c0f287a0c42054c0a9054205d47d786d107d102a64ea841319e202a4674847109ce33bc06a81330522217c62640a989ce33bc2098cf10dd6275448e8177263631342d482d317421e543a6817b026a050c06780a900c2458a099cbd3082633c44ea85c50a2227543378c0f0232104c67882cd052e139c677891d02d2))) (q (q (ReplayFast.packedGroup 6 0x1ac489e85cb079e390c14c40438b86464c03780890052066c1ea8043013502262e191930086066c8b3842d013501be02185c30336508c00c83bb01ba459c21694aa8087010c14b85c323f2066c2e3806f073e0e84021860b0116083c8c987010baa00640d280b9066e0f72037c5c30336010c30591b5284619fc380915d049647e42e3808b03ce084c10781df1316464ca53800d00b23b742ea801913a229cc14b81a507ba3a040149203047d010e2e191f90336022c1079193236a0034a1186810e0217545cb803b156a0a2201dca01054d00de01b804300750176116809a8087010c14b831c808728045ab403b80760a2c02e85bb2682010a02ec03b04260b2201dca01006e30844ca803b0e721fec0378bdb00b901be312829f03510176a1993fe807700dc4ca803b00c2308447a8c19263e050c04b8af900ba2f6c86e90a3019e01bc14b820f05d101be814820f011201bc174405d841e16ea01dc0ab11e900de02e829711b200ec1cf870d00ba0a5c14f8037017e0a1c37b815c817f05dc226902a806f00ec175805d052e50b4145816f05da1e541cf873b0116083c01b403b80ba00ec05f405d85d606bc31980430dee098c01d8fcf21be0c5c0c9821f02de0be43c68fcb0f0201744d882af190a02640fd926b05790abe0b7859f18ee2b840a1862719521c0433486e917e619ac16282ae857b0af456541af84c600ec0d481ae863b08641cb41af81de06bc653431781de06bc487426385d61894021862f04c60e7c1f4426381de0e8c0d7c1770432044a01dc1af062e217c228803b05d6170c131829723f21c0424d86690dd2277433f8cb72505098e18b885f08a200ec2e18b96835f0c5c559885f08a200ec2e18b97035e1144380849b0b8647e4374867f04c61f3218bc2eb05930a2c0d780428077003424d82eb008600ec42f42bd841e2c32143c16f05d6010c17987950e760a1c8878c7e850f05bc175804305e61e5439d8287057a443c64042bd82de0bcc3ca878b0b8610748f085e7081e507422d82bd17de216463a42bd8f161cec15e89ab135e366c4c242bd82de443c8f98bf0850f443c644428198fa31ec4848c7318e2107499f4037806e02b213ac4d31d81098e21093b481c7038c3b580e3136624446118275195a098c5d08795047a31e213ac0e30a022dc2071c9b304ea038c611427584ea3fbc0548cab13663294210828716e2062c65685ef22762fd43378280850f09d414382f719590a1e13a8fef195602a42f789b3194a10840b68773227637cc30b8b7117ea501c5e24281978a0a4406a427596e20a841518c231366038e0718c7884c71dac98640758aea378a023c047279e3b02023d0f906960924269833f1d6a3fd476182491d76449c7068f83097a01d43e08523008e45e473a84851d3501d618e8ff51ed23b0c1248ebb224e3834392807700ea0fe47509419064e098c1fd90151d710926a538ebe84833c1436e423f80864fda10cc3a106dd04a600c8f908217229c87d88b081c70bac0718ca5268611bc162930d10be2dc40458bf50a162ed2071d1a512220bac08582c5261a2dc40458bf50a162ed40718ae08217469448890fd01c7026464380d512224694655816b05d60a4c10d82f90f2a1d34071814315c1038e052891102ee05ac1758627195a1c0c0548475025e47cc0458b71019e2fd46a981c7221a1a0428583c920a20f6414381572022369ca228683021502f61528fee80a724bc0b786f70c660bac0298a13052e12b4021803501aa27ec2ca80e3017a298ca1b8ba108ee150c609878d14b618e412c90c1047d02f61758053142618cc14b84ad017a05bc8ec850303e229644b98a33241e296c52b87ea81c70bac319803513f6010c06a80bd0c8217bc6098a630a06483a029c1770c66488c3178053052e284a05fc29716dd02f601a8043043100d65da803505160e5c05e40358d762ed401a819f0b6602f40bb9122817b010c1d4403580860ea40218bb505163f3c3708035209e087c07782810a8202fc01980bc806b3d1401a90670d8902fe0bb9123176902f64ec941702510246210845480df3e8c55b4043976a0a2c0218dfb130e3572021c06f00c2024402180bf191a02f4653932123b902f60488c8d00de018402180bf052603ec52e406f8122010c5da90e305163fdc646806f0526038c9978f2c80df329c05e806f1f4632ba11fca3305262fda048c043176a438c145823f01220e5a11fc92f052626d2048c0bf00c202ac39b8749073e3d1435d801902ee448c25580cf15e2114408b812e80872ed4145804300bb0dbc1cb4043947e2ed4145823f00ba1dd4733809b00860d04702405d91ea30840b88bdb184a08fc8c884a50ff61ce43fb87b90e921fe43ec8c1f176a28fc02e920d0b3e265430c817108de02ac05681b50122050c0a28dc1073204bc2018355016e0f8c680837e847f2ed48718bdb1842483447a81710516406c5ee9433094a1fec39c8995047e02b404b8af8847f0b2411f405d8516017460d82411aba4642120c8f501322cfa11fc20f157904a64978a3314c61e0c51f40bd817a3252071d20527f102fe4548293122501be38790e9136901060b4816f132900de04b80991611008600f81050041007e00b928f006e007c02083a7054612c2004c3f9001204a200fc01f002e4a3c1a5806f1faa) (ReplayFast.packedGroup 6 0x181437f86e901ba188c01985ff0c0e0e6c240836701ee043c22440f7a02a044203ec6050d521bfc37480dd0c463c2429880330bfe0d1c03e83a70902168c1b39015029e3c441cc407d88fa3fbca32821b08521734972946c80671aa41d280c50a9a01f4784860709ba00cca0c8a1280671aa41d280c50ed6181437f86e901ba18847848531006603dc80e93e30732065c10d40f78dfe39f46d6855701ed01f63b5807c82b309ec00d811081930f0447f407d8bfe181403e8323068101f63b586050d521bfc78485310bfe181c03e8159039e03241ca811082b3181435486ff0dd2037478486af03a2181c3548f0900fa044403086ff0dd2188c5a5845103960a24699841b02b2088446b4159845a072a03ec6070d523c2437f86050116073c37486210bfe188c087801701ba15343579015201601f40ac8f290499056630389dc80fb040c40d807d0e49043e0a6815702b2043c40d8ff6849b0c149d741d182ee0c5c0e841cb849a1dac2ff86050c0e1bfc4b488dd16ba072c16782c5155e2d240e7808f06464f3c5c280a90d6e1144143897305322e44a348380839f14c43748a8d039e0372143cb9311ba099c191845501523fac9aa41cb8ed6181c5ae88dd049a1bfc0e593cf172648b46c841cb8c0e072c5c8847d251d072e3b5860716ba23744b4842b050e0e7c14c8e2b03962e12143c60712d2046c215876b16ba237405490b50f2a1d348b486071c55093630386a9049a4a3c5c9424d8ed6181c5ae89690d022d24162867f1722237422c8d90845b0934175860723d22acc1438b4b02e6126c4af8ad312da19fc30382eb279e1bfc35b845113ba08b44ae828d08310936303824d081e47743fd873915660a2c20a80cf085b4de4055441588d6103c37e834a881f223c83088d4850f0934559828b23d217fc302860702e60bac37f8623050e1ba42c6832322e62f1c28b9424850f09348ee87f50fc6181c24d866b0cfe0a1c4af844712da18a408e4287a0c22d34314912e849b181430386ff0836103c078824d0db619f4044810b050e154c4b1828b25b1103e1758b4b293625aa126c6050dfe188c12686e9101e169492143fd8dea17ea1fdc04728cd0e060b4910e831306241c040f78c0a03da1fcd3cf1e91037e2d580de87ef1a0442743e9a79e3fb20f4c29f03d102062ac808087bb0b3486940018de200021ead3cf26cd036e26d80da81971c7406543d389c23e8218cc4bf0631068e16f81a2879f0d542174335866a4c7a144d333199e0a2426643c1875a23f21ddc3f70c6d052680e8ff702910e8e0d0821a86e70f2c80a825e86b33c944a28f790c863dba1a5cfb702864c721a4c0471d650d06133821a867708dc8959308804304440108352866f0bfc1dc8298865f01ec76e8d75010e448432a831680af3ca402b8352851305bc44c4257852a08340d240038512464c38193cf12e63fd430386030c16095c001827b006e40ac14b898b16221aa486682af1eae3d8c71642af860206341d242899fea180c305825704f600dc0c58297131643341d48353074e3e340478279806e1722001c0b90005030e99a80c28007000c14b803705120ff410d9193055e09e49cb42af8512000c3058603006e0ff410d82671316095c86692f722790a2600193cf01160ff48c9860b04f600dc14a820d034a0a241978fed055e0ea2197c037042206341d34289a79e00dc36c86e1172e0a24240856706ce0e9a001c037065e086c4c58f9900050cbe045820d065e022c7cc81e713160a9c92c86050bfe43347c6826704150cbe05c80370c29006600c948881ef006407b432780321c620bec01902f90a0e00c8282863b00643a7431980320f0218bc01909d10c0e00c859a85f300646eb418d80320632091c01902450bb600c852a85d3006498142c98032474215ec0191e450abe00c832e85130064846428780321052131c0191301093600c8302845f0064117423f80323c4a116c019238d076600c85a6835f00649b841a980324a72085c019152d037600c915e818b00642c540bf803247fa047c0191a3d022600c808e804f0064013407994ea24cc53e92cd148501de4a092bf13b101be6508039800a00e2011c0231605017670280050632387201fc03f049a3ea2021d4a71c1900ee2f281d8806f171c01d83a1006d00ee2e18701008600ec7fa93f0807700dc1ce808b041e010c228803b00ba1c8410c807900ee084c804800d028e500c66786f509461fec39c89ff1116229445382c50215017601d8031294e1c04045820f03be010c34791b52326262c2b0872100f21ac422f806f0b2e168402e8d3880df170c2d792410af6173c2de802f07da13da01dc4a7006f464c21690f9067616fc04581e703de00dc02184a90426170c1cf800d232610b4380820f198e11f47e690f9236a114401d865100ba026c0379445049641440449221242e0f841564089925e051c51f9401146501be34086a9018a078a02ec349034a1aa4741403ba152044201bd193085a170c380808b041e077c02184510d1e16bc01b800d034a46d46a481ef03ce084c5da923124424d8402e92170a9600ec91e8f99055a39240f18ff51da212042bc88150ee22f0c1f082ab017610e47384059846a0842021c5c3284619fc02c8edd03361c048fc85d5172e46d48c9808b03de0224014804325d6)) (q (ReplayFast.packedGroup 6 0x22c04d83cd022600f42e380bf042607bc10781e7006e49748c985450b86053ca0c8e05291a06940cb815d045e26420cbc57d0c8a03620a7c14704820f4449591ab06b1044e04d83a121f102fe2e38113013607bc107803721f20e8425680f9017e1672089c111013607bc01b8e05028e43e483f83a10d5612241ac410f897a3e0a085c21d1aa6086a038c0c700e2170c2d780f7011615843588eaf1d4a077c18d837880e303dc184810b021e4f3c76880c7074e0e1c35883ff063600bc187879b0c6a1c842b084ef00e23abc75283b91e060d82087c0c7279e03dc358808b0ac213bc1ff8eaf1d4a3a240ef802f105e07d4552410b856e031a082c215042d03de07b94a71d4503de89380c7a94e382a05fc1550912385a04fca63125e206451f409d975e0e4c961816480273e64009405380121992009c1770d62422c24c80e1248e1ac46bb81772116044c1cb80bf00264a3c13b902b204e12ac67386d3176a12b48ca809d1e2a038c0298c97135a2064485409d9c72031c04f40138d62491c04d801280b3083c0d240138d6205dc07080bf002601642288397248e35dc067809d03163a3c40e8bb50a0a325460e89ad191e1a440b5811b222102761d286b102ee038405f8d77090e0274194877502ee1ac407080bf1fde104c10d409d86d210dc55240599aee05dc384809d0cca4f6c2e383a5013e1404243401382ee1ac407080bf248e35dc0098709013a0024243805901360e9202cc1d9013d004e28e86b11aee44240bb80e100260e5c089908b248e026c0028b7300b2121c306827303561b6c2e44059874a0abc02c4053853201f4140890918f62ed41498052813b09a4283850f0ccd01f660c801b807e0e6c00d8c2d013a30d430c807d289a290401f83a1186614945a38299083a191c4208825213230a204ec07d186e00fc0f48bb705be23dc1cd8c290132006c61680e903da1e141d08c330b2618745a386e717be4a3c243847b0fa101f600d8c2d007e01f414c401b9832006c01f88f707363574614831f013a30d41d08c3314820b7467a409d803607a401f401b9482006c0828a4100364f3c14580f1007e05dc5db82df186a0a9c30d8c1907420e6c04e8c3301ee30a403085252132164c6a18823103e066441e866b0aaa5114a26401b807e35dc030821900360b9c61a8c19013b00fc0f6878511ee0e841cd8c33211e30a201fc8f71862306401f839d1852027461a92fd2626053a04ec00d007f0e9c04e8c35007e04161518044807f07b40858afb007e10dc1aa809d186a16ac61888f7183230cc37c8171020a12943fd8825021e044401080cf0a2e14d4297844b0f5e30bc1b386cb13c20d2a01fcc19013a30d41c58c2d186223dc61986f902e2041425287f90fb2043c18f90e5176e0a7c2758111007e29041a2948c813b18cc0828c3311ee30c414c8a410a4a498404e944c820b51241d38c19020a30c20a7c8f7186205c47c491df186600dc61b410b986623dc04b8c310df2042c98e410587160412087cc311866018447b8191021707b41de8c30820b30b420d8298813b23dc82b87fb104a2904347887710f230cc29285d1213a49842c785910be217a495a876280fb0e6c0bb8e8f074201f447b839b185202640f681771d1e30bc08d83a118661e1404e82a3052e30d45208bb721320b7c0748825035902761cd8c29074230cc0f6878511ee027403083511bba29048478c34813b05dc7478c2f075a23dc1cd8c29013207b408d8785013a0e5c8368c35176e039420e82df03d63b9204ec09d008903de6198b470de6005c61a40dd8a4a03164c18f890d924faa022c04512c101f646b8b6116ca2d645ad8d190f8e1cf41c0896080df0264129404581162d6446b806f16ca01f45b183a9074e011423786f926ee3fec98e834b15b61fdc0a284370f720d541bf838309b615c45b480171422057490f8b6311ae3fec3fd88250ff21f649e785d10a4a1b24062932322622d7c6ad8402818b179c7048b5c80fb01bc5b288d702d22d640628b6901ba01f45ad40dd81324b3a062cb5900de2d9446b816900fa4f3c5ad910f0e6a1efc68c897316c101f61cd8b5680df022c03783a116ad01be01b8b6911ae2d8c8a48097041e2b6a022cb57063e2d8c5b286f911ae124c0228b5b06562d7c019815d002e2da42388839032233f41a58b4300c22b6c06781c72916044414f8f8c808b157467a4033883e186488f81450669004e009801d02ee02fa00bc009002e00cc1e1809d07c900ce1518017802e00249e783f9034d005e00486ff07aa00249e793ab0cfa19ec10481770ed60f1ca2882ed043a086c1d292f5003601bca458083086e34742138f2e801300143b58017251e002401b83a680134f3c00b86ff0d6e400c33f86d90dfe0a7c0048d750a19002606280450012433413c4009806e005c30386ff279e00cc08282a5053e47e435b807d0d0219fc959841301ba029400440dd806e005c94783a680fb402c0d28201093101169e7801723f2461c37f800500663c24340867f020e095432a93cf002e072c03e8f45054a473c7258e4d008a0ab203ec1cb0216389c17f40338c0e4f3c00b85ff0c0a2e5ca174017806e17fc302801704ce4acc0028f76802f037437f86070d5201f478486e90c4618842a68033074e12a400b810f00ad037603e86a91e12) (ReplayFast.packedGroup 6 0x42c1cd8451002e22dc5478a7d145e02640748a1f127e035452886fb05b622dc025816b13e243f40f9892b022e44ac11b8130800f005c54e40018002098c496400180020a2406a86ed0c660b3c8808471228a229c3fb87fb0f721ce4412801b0ae24524055834b070a16d41f3800707750b3e0008a4b04c7000413182ef14d9098e00082890d1e03541e88571092a122c495805b0d1a05f48a3400181aa0e6c0008a65126622b440c8a4280031a3c06a86ed0b260c0c00094a506d60b3c04c90fc80031c2400084cb0982180417c400182161a3c94784870e1205dc83781310002199c8b0831906a2055c6a14131835e0ba2000c6210dc205dc075830301aa164c347928f090e11440f48709097e04c400080cf255e0fc400c836d04c50c0e06a85930dda229c496801b013205a48dc413189160c0c495400181aa1bb4347836b0ae20c14167829903da289c0988001022e0cec51a436b81aa495486b888a821705dc31185fc801b00340854159801a05621b0c00d0745008600680208047003401140e3801a038a00fc00d003d08c6006823081530034054417b801a05ea1aec00d0791035600680d4850700341414359801a119219cc00d06710d16006837685c700341714341801a174a197c00d0d890ca60069158864700342e4431b801a3c8218bc00d07a50c16006857685eb00342d642ed801a4f52173c00d23790b760068af2859f00349f242c5801a4e8a157c00d09390aa60068cde854f00341ec4287801a1702140c00d266d09fe006947c84f30034a274277801a517a139c00d1b6509a600693ba84cb00346794255801a47da129c00d24550936006898e84830034802423f801a37fa117c00d208908b60068970844f00345a84221801a2c0a10ec00d15c9086e0068b88843300346204217801a240a10ac00d11c1084e00689a2841f00345de4209801a31a20f5c00d173d07860068c6283a300345f441cf801a30ca0e5c00d18b907160068b2c835b003446641a7801a2e9a0d2c00d164d06660068956832f00344bf4155801a2bb20a7c00d18a9044e00683a48147003458a409d801a2dfa040c00d18d500260048081095211f43568003065d00260408fef001a03f4004808108fa4b940418f58810300341d3838f07520014089405b801a086a004d4a70d5a1aa480c809d063a053c004836b01fa08448c987250006028c0d54009801a12a423e8009013a1abc07e8211044e410c35686a920320c741d283710102005413f805b1f3e40741a9414f801a48d41d3409d801a1ab404e83a7071e0ea400480fd0966044e2b083d68207003410e409d8012448407e82110d5a1aa480c84a9013a09fc6fe40fd801a0e4487991e281ef0aa469d40d7801a4b9a05fc00d279e07bc00b86b30cf61a0410d82f5219a3d9c0f0815d077e00340548455171e285c17092f8814f00341d440a189e2091a044c0890ace4c2204dc00d074d016602c809b14ee108c525409b8dea217c98e80991485021600b946a80bf017c529407786923ae490f87c080d3272c4cc89cd1fba272202cc8a710be22c2024c46f1f2d00c618d80f680530254057400d805200c400686bb010d00360068a01005201640248077069a529c014808b03be158403085c300e2172ca208bcd246e028415683fb00d101de014806b073a00c408180fd010a38cc10780a7047d01260148219009101a62e185af0f820d2475b87771d8101664c580298b8e00a201bc4510b9500a601490f90052044c500819700d2016404d8029022602fc14b94a714020a2c8c9808b006e083c0d28077006e3f341cf845d1d02472a02cc09b017e529c014808b2326044c7cc8297140200dc0a7805901ae38a41ae869d136d035e50081130052065a02cc0370136280405f94a7052e044c014808b2326053c06b947f06fa055402c4197806e055603b848680b3016491d414f829e50da034c0290226280401b943700d2026c05f94a71f32030c04581df23260a5c2d7814f1c22383c2a484b4829f170c02c922080d3026c8c9808b022602fc14b94a71402170c02c80d700d2488206bc0290226280401b943680d3022c1f08e7b2432079c03e81ed1cde0b4c16281c4805301a41d0803702aa00a2034c3a1009300dc24440298052529c0a7923a8053026c05f82a3294e051c0148049094e385431f8ff51c39012601494a71c3100a61d080290226026c7cc94a7140200dc2e181991df63b647228049005601a439787330aa21e940cb80d71d9e46a490f830f07e60364775917b1ded035e7cc94a71c8a0a2c77880d72452497406c41998052026c05f82a3028e3e64a5380370b8616bc0cc80c3005638f47238e4109f6134c31f8527137e2034a3b85f51b2e38fa0ccc39d0052026c05f8297294e170c2d781991db6134c27e8e7904ca12f426384f51f76149c76a88110f4637c47c18ec48333170c2d787b10e66204c8cc819789a23e0c768414f813602fc50e829723260692089c113294e011c2534113813602fc14b94a70116464c0898059242d044e04d811314020a2c01b91ca8227026c05f94a7052e0a8c5008037074202e40459193041e069490b840d1f0902fe00681130136280485480bf051600dc04581550912053ca23943102ba10849ca8ab316d1053e0f78ebc82273e6404d40bf806e0034307409b801a)))) (q (q (q (ReplayFast.packedGroup 6 0xbda046c037008a032c04680be8197032c02288df02de07ac5be8ba30ad22e4a065c045006e005c05fcad71431023600b9446806f060478e803680ab44d44b7403794322ac401b8123017d00de55881eb11be286402a80a7017e4f3c022934f0f2a1e343c9873b0f8a3f2c412815915c6032c18f833f19ea2e1c1c78b7d006e25bc04688191f5a3e341388ba307ee34ca065c8df03d6011485788df03d62864022934f0f2a1cec3c68fcb0f2620940ac8ae30f221dec0b780cb15763df42c68b87014a061c0c98322830f07ac02288df14324d3c3c8875d036d032e05f81eb0a4a06cc0ae829f24b2032c59e41598b2a1fa481981b310ad02364b7804503d62864a45835d03762d3c69982b1242e145c2254055817e056450c80a700c207ac46f8123054a04140ae8525011a2e1c9878054811b01b4052808d1f25056603081eb11be42bc022412383d6237c10682a505362b8c9ac8b3c8197454c5cd40bf91be07ac0918045269e1e4c41287950f8a032c0ae86f312de05a45b78071018e28649a6852500c6056c92f9099213a16442c784d902ba21d45c98d5b07d617a405f82fb1e323ec47874123943201c4065815d03d6237c604808b167a18ec07ec20d15c5032e06580171745032e46f896f03d61dac065804481eb1dac02240cb90322df205fc1eb11be0c7c1958cf5170d01fe03880c680af015c7cc80572056004c25480bf01961aa407a80eb01c20c5c07e8695003a0c9c7e2807e81fb0c9c7fb40f586c6015a065c05706c6529c02b93cf0e061acca3980130bc60c9c1cb40bfa79e015c381907f224e46b416494730d660e5c2f185da80af015c05f8003019503ce06c8efa819702fc02b829703160a8c9e7870328e6212c8da81e2817f015c05f94a704c102fe02b860320561aa47f784a9017e03ac89181110bbe529c036825b1fe2016a05fc057205600242548113031a1ea4108407f8e0612347944057a05612a405f8057224e043407680ef1fea4f3c4258f83259612f40d5837480af02fc00b902b08fa12a43818057022616ac09c807f22c6043407780f3019501fe05f902b095211f43818057022604e403f80cb9cc22db203fc1130b560024108823501a1015e05f801720564f3c23e84a90e06177ca5380fd019611fc02b824300da048c07a808b041a46d4277898b01a201fc0ac8d05066e1b844e74159a5d24e32091c6a9002e0dec22f81d30246300c11481c70252009c0b28239030e3e3a07ac0b9205611f4a5380cb1eb60bfa065d02b279e0e6c23e870326461acc33d81591cc2032c07a840b141a34820acc6b30cd602a40fc829881fb40ac00480fd26460c2a02bd02b1ffa12a48b1847f02b2015a05fd4a7017d07e64b488dd172201bc5c240bf802e1c0c0fc80bf22ce448423f84ed07360a0a05fd02b095207e4893916308fa1c0c9e786b30cd6212c8938111017e022a0fcc01720564f3c23e84a90e0607e40ac82b70d66458c086866b019603bc11141f9a79e1c0c0fc82b323d602e41b7902b0d52005c381839b05ea08947c742b3802e4f3c23f9323056640e489e833102250ace81593cf0e06005c23f86b30cd611f40658223044b445c02d4223815211542ca82e102ba2ce459d896911ba2e3c5c886f302d2025c074811b060d07e600b902b08fa12a48669163021a38e407281f908fe39844b488dd172211540b4811b062907e681584a922c611f48668e391ffa4e4c00b80571426038c17f88f081a70bec20240d19c661c8201fccc1082100464d28209011e319401f8c4f120a4ddc58282251aa62fac0478c6508ce241410485d71fc61fdc08c86f91f6e034c068822503be4ddc3fd88250e721ee43fc87d90856221444180ad03220e040a28093012a018462187170e261c7c00884af0f361d940fc856f0ad635c4948837f0612487c6b78c25044616e428b85890802315c195835284471fd43c087f90fb2221444182090d921b1c2c8840305661d5462b8223065635745df41f99fc61fdc3dc81f9212d08964828209011e31942eb84671fc61fec39c87f70f721be42158883158a02b40c8838106964bbc2ba8093012a00ac06881f98b1e4a441c1408f934a30d40478beb0412241431886c318d9023e104808f18da30d4093868b120a0b445828595012e45bc40f8fcb223a07e2047c1270d164b14381847d1e66022c5c58ee9201216042c385e5019a06fc35a808f092e0892168cc3504120d5c6a98ac5041231b43768905134a0b4423c823d105221448968cf8859f16549b14263a94e0584332826102b908de1848b73077101c6a53806100e100c603086b1006104c6319801726b635ea085c1df0205001e0258ca90216309c098823703d2001c5e442378216309c098870b195d04c60858c27122a038c9a787950e7604c40258ca9002610b2098c9150216309c071828b04c62b64645823725c604c4587934f0f2620943ca878b136e112c1678297020609244ec835d1aa6143465183550236118c21a42cf821650b41244263846e32bc39f80e2846f042c61389150516012c65489b702d24a3c1518451285a1b02098c10b025b07d402d410b96ea012c98d8ca88097126c0534007851a298a000c01700961aac0008a51127e012c00380d5116e04b44f886f90512128c87d892b1fd61a340be91471415012e000928f03d2) (ReplayFast.packedGroup 6 0x2da0acc0d5114e3fec3fd88250fee1d240ad86f310de21c40ac87d11492048c08d8a4123ca123c097802b012a024c0bf92d3016f02dc396417f805619d433b844b0a3e34fa0bcc0d5114e05e4518800d149205fc7fd87f70e924a1c496417f82f228c40068a4908b224b20bcc0d502b61bcc453892d0232428c03e41598376040c0ad88a701aa071c4fc949502b1025e04b934882b7056c025817282b7051c0ad800082e7292c02b8a51147e0e6c1818a4282bb179c332815b854600da0accfe724d104d6150803680533394014819c81fb097401b40ef84b600da05fc25f006d02f61308036813b08f441488512161025e85c8828810b45143fb88330e921fd43c084710ce60b346bf90552002184c01b4055824e4432022c3812096426201bc097015200dc05f839b010a011405e815d013a1bac04b805500ae0ca45c280990b2641344b440bf812e2db204ec0bf012f00dc0428045017a057402a8057012e02741cd80ef12ea2e341c0873b1052426450f40ef810a011401b8057279e02f4944860f01de025c2b886e281df00dc04e839b012e021402280bd02ba01540f68b7702d202642c99135155a083450a8adf211e18ec0308c09166d027601b8085008a3fbc01b8085008a02f404e928900ae4f3c04b860f02ba015414d92e304ee2cd47bd8add041a0ce204ec03700ae001a04bc037010a01143889027006e02140228fef006e08b402b81a708ee01540b48085008a02f4944815d0dd605e4388829b07ba089c24387d125760f14299922f2041021604b8055006e015c077815d013a02140f4839b16822e34608828d143d021604e80ef02ba1bec04b803705d601540bb81e9003e0e6c07e8085166e2ddc0f68a150b260a344bb8b0b17523c6a07ec055103225744b38333124d027601b80ef02ba015402b81a7045a03f45d084ff013903be04b8055006e015c07781a7045a0e6c5d0821b0f2a1cec1c040ef812e01540b7803700ae03bc1cd8b8d0b264d3450f40ef8dee01540b780ef220e056c49340ef81de01541698ba10f2a0a6423b8fac81df025c02a80370ae22064077839b12cd03be02a816f05d600dc02b8593249e4d345fd40dd8c32107472f40bf806e015c5cc409781c600dc02b800716d6015440c896280ab00dc02a80bd008a085402b88e5056a2ccc46e856911b5015604b8055222e00da04bc8a102ba08544698097067a22f204bd10b00ab01140ae803700ae239415a88dd2512011410a803700ae2394376815b114100de05f88dd01ba016c05f8055012e1dac0ae803705ee0a6c59c863b142d00de01b80bf1731025e06e80bf08a900de06e80bf08aa04d404b80550b2a00dc37c892701de1dbc4148857069e17442dc81b3036225740ae829d00fd04d601b817100aa02fc37c8135228903be01b87fd228a056206ec0ef01b9056605f896881bb05640bf80dc82b3011406e803702e205740ac8055006e114405f86f9279e066c2f3815b142d05665c180dd806e03bc0228d9101ba02fc998413fa006001499340dd81ba02fc50b820d017e0114766801715ad03be10680dd817e3c7455740bf80aa3c7401b818101de22e47fd88010f2e02fc022813f269d02fe78e80ef13ce00dc45c817100aa1dac0ae84210a4a498406e80bf0a7903be0778187008a00dc0c08055111e36440ac894902e63f8c4008797269e063400b89750fea1f8c09881c71aa60aec4b692f5124e25ac21d82c3075a259c18f8e2f08ad063656b8926830f0564077820d1291060601b846701de07b20acc03702b211442338453025a06041f4867f16f506065c1815882ff005c5c1415981de223c02a80370df205c47fd9103124d03be01b816d00aa11ac7f188010f2e05640778e8d008903be077935a82b303bc0ae876b05160114077815d006e015423586f902b2364404291e502fe0d2a0acc0ef02ba056400b88e482b3011401b816d00aa11ac7f19345100104de0318028824714642c88be281df00dc2108123008a3be40918137006e1084319846b008a2b5c145803700aa1be4081944100b6081c20c88a101de44348f2814d0afe0d2a091c137017e00dc210816d00aa056446d81230189056609b8705006e1084235816d00aa037410683d5068a179c292864c81bb015478e8037117203744f34137806e10840ac8181026e01120c0cef9006d056601b846b026e0564a3587a682b318cc0228ad7006e015450f85ef05a61a9209bc03708d61224045816d00aa3f8c3fd8825041a04dc50f843d15d104de319860f272a00da091c5251429045e30d82910a4a193a07ac5470ce219d43b14055806e03d40ae86f500aa01140458215045a083410e8097091e027207ac0f500ab01540ae8037022e20043cb8df501a9045e0ae91dd084202a202ac03701fa43ec02a8017034d03f600b81a705a608b2065c3ad0281023617e808d06ca4a4431a8fa70f361d4c1da830e811b0edc3cd830f07660ec483b405588d202a201bc08d02060154571876b006d01560658ba3011a2ac40f588df0b2a025c02a403782ba023455881eb01962e8c2b980370516237c50c8abf213a207c0ba80ef0f023ebc3688fcf21be08040fe821f02ca045c07e8b4f0fa225bc09b8b9c81fb0b2c8ad408d811a048c5d1408d811a25bc5be81eb11be421407e4123811a032e01b80bf8516)) (q (ReplayFast.packedGroup 6 0xeb420d8141063e019c621843706aa10c44d2406788a64c4c7fd4055920a3dac6ae9087188500ce01580af007e002c62785d70df224140088c5f08a63fec8818b050066146c29087fb104a1fd43f187bf0ff21f64442888302162efc16f806718ae03c402a8c430b2633d468c831f082e453c07a83f480ab004462f803f014a44c43cf80550da2102409c86710cf2020c0a68c6d20122faa019c9050022317c2298ffb0ff620943fa87e30ff21f6456a844b188602940198bbf00aa315c033c41b05b10156898879f08120eac1e740338022317c7b58c5705ca2692005c0af007e00ac0858525006622ec47d842100d23d0403e87f90ff620f4412843d117e0154483800b11fe0f6c210811711ce164c47c8f6b006e23f43ab806e80ab10842f785710a7e4e82005c033005602bc47d842100d23d043fd8825087a22fc3fc883d022e239c3fa87810eba01f408588bb10c2218c292801f279e0154144889311da00dc14b8bc71e6e112c09186c90b1e15bc9d085e70bd24c8ca51875521be3f3c3958767043e064c0d0927b0faa002c03381b880d311ac449403380fa00cc233846f133500ce0b880af005614947f18f4d0ff615bc2b58739026e00ac05785251e9a2b540b8803f279e00cc6e680c5016e10842f382e3187219846234033815e00ac0c880610df200fc00f828b0066108408880b5133500ce292926105220a2c0c880610df202e429289930b222b540b8806910ca266c4bc85e91ed60bec019899c81731c8c1a5403980722eb205bc52513261b2412240b5819e0d2a024c171009102be109802b003e07840458209048202a405780b9047e02d405c828b029e1864054803708d6085c21090570fee1d243fc87d902e206d47eb85ef0102140c05b40b9829e1864054803708d6085c21090570fee1d243fc883d0ef61f640b883fd01ba020405a909522a6083c28580b783a204640e7848f025e051422140b5842e108407d40af807e007c0f08209048200dc23582170842415c3fa87e30f7e1e0408580af051608fc6fd901b01f21c6c7b58d5d0d7207440fa821f04320c7c1d5811d01320e241c686c724f6123c7dc40af807e082400f81e1042e108482b87fb0e721fe441e8171279e00ac25694a7052e083c6e38df30c9602042f39323226244f410c8f8d0132251c057407588420d0c09e406f8fae23b2020d24b01dd00fe00f80a68047354c02d401f82ee0104030806f0046015c47a8007132a307403a8709003e01f401f908515f100fe0bb807d0026044c2b88d21219a4f3c2d5803e80eb015c0118007183a265447a804100c201bc0158c2500fa004c2b890851a42427457c8037183e208c01a883d01b9010603780b5004601f402b80070ae223d437680750082506c60d810b157a145c60e8473132a02ac84286310e6e1cec57c8bdd0f7220cc41481c7070616dc1aa86c705820d7c34f40b5804601bc03e805711ea001c047c57109a901d603a808f00460b749718e3102ee458c8ca40978ae201f204ac10325e6016a047c023002501d6011836e80df038c011c02300f9013e2c98cf51f7a3ed2011c04f0046015c01584610736023c03a809518da317c482806f1885025606f8571213a20a4410874d0e761e2c3de8833012a01140b480ad070a30f40a18671182e04bc2f6921e812b23e47d288fe811f085c10980810432072c7d287e70e720e0203ac213134e266404b899e809f015c0118132809b14d40d7826721dd008e05c8057016e056404781e90736008c48388fd11f2239c37685710b260b7c30e82d50ce6040c04a805a80470564047839b03d202dc02b802b009a01d42b889a718b231145e0816901320e0416f80e903e61cd408c8fcb17da50246a98022809b056404781770e124f3c01580d10242013405a94a7056e013c4c5862b0b7902d60f48177003e02d40af80ed1fbe0c8a090c1570242049400c80b5a8763e64836404da79e056402d82050db61b840478177003e113c0b28f1701da056c26085d906020c6c05a8f99009903469e7815900b6023c384839b251e07a40bb801f088210e421f81bf1cb20344370820520be059400e815b060200147b680b482b70adc0808e5281a3007c374820b0642057c06883530cae422a0acc0b700ae0e6c379802b0a4a040c02d815901be15c423c85b5104220cc3518d5311da01145f041598de614944d3899d1332266c30c9099083a17bc53740df920e011462240b780ae02041098479042e05a40a780a9016e004437585ef07ba00340e840b7842e084c0b4802b03d20e6c107821905be03a404c838103e61cd408c8fcb03a250241108d53020502566a988ec805700ac0b9406f8ce201ba015c02b07a201f2015c92d00fa03544538ffb0ff61ce40158381148500ae0ac8a31023203544538ffb0fee1d2409780cf26ee27e40158a4902f2283c49587b90ff21f649e78a3f012a0d541b3838306fe15bc18480b71446487c1c780df045244c421c8b9681bf056c31993a7148d02de05b80a502060e3c06f8d5d000a097ca078a4481bf062498481a1180902de3018232812b16ac052849b020628fc0ad86330b9a10dc06f82c5063e0cac1968189274e2a4418e8233261100ae03e886f01aa229c438815914623fec3fa87e32112047408c87f70e92056c37991e5091e04bc1ad802b012a) (ReplayFast.packedGroup 6 0x281402280170011011644f80d50052281402b8a0b103227f2014c05b08aa249444f817101aa1be4082886b10da11ac25187fb0ffa1ce40ba80370ed6062c0a38a0b0842048c04285ef07ce27dc930856d0b6219bc4fa81a30d2619c425d8a031f661f44093802903ca3c1c73a403f807e0d44479852f096e00149ed82f08083302c163403f800a4f6c3b5835121160c8a018c5b3022100ae002868f00561dac0048bf902f644049e78311006e0a34347897d25ae1d049bf8298805700149e78311005600243a29101126a0a4c4eb402b800a4f3c18881751f5e1b440188fcf00562a04675829117a100c68858f60805700149e783110152145c045820d08aa0aa416788af11d20a4448f4023815233b46b48920803f083478340138026029a00dc1e503fa381200bd31b006d004602080bc8017522c04d40098016006c0048011002e008c00f842b02e2095413f80a90836038c0a792f524b20e2c1d5831f0432128c04c87f50866046c10940238016006c0b880170022002400f808b0102072c05484690836038c0a7925907160c7c10c809923a616641108213107200fa00fc07d0016006c0b8801700220024a148fe30ff61ce400f85711e9a0f9c28b815c803f269c628838108363114025838b18b1006e008800b003623f420d88fa8037002447a801f0716026a008c0170036002c12a801f051200448d384a10fea1f8c3df80090056008c0408887134e01146308c510062316497a92590756445418f811d09d633d45f68f8d06ba3112018c7fb0e7204dc41287f50fc60b9421880cb089619d42a785210a36019c17d40238022007c241800b234e4f3c01181cb012e3dc2011c01b0016095400f82890022469c25087fb0e721fd43f180090056008c4cd804d06aa00c48ab8998809b115c1d583ad25ea2672018c2890942084c881894b086e0c7c065899d0656029a011c01b0016095400f82890022469c25087fb0e721fdc3a487f50fc60024015810b2176305c1aa83ab25ea08bc88180311b1e2b0457f803722ae30ec0118be522760f8c82a4023a5ae008a018c01f001600448d38483279e0b8c7b84023838e3d1a00dc00b04aa007c1448011234e12843fa87e30012241c47f8893182e0eac47d92f50191004600f80a70022224c011802b00c601940058171009a0044004821310ca49a419a87f90fee051404980990fb21ee44cc838b00360a144ce857126163cdc1f38383070a1b242c785910a4200c40468406809b269c008c02300c2002c12a80090056042c0088081120e2b1c02283350286006c85190dd019e354c957813080230024005801108e2008c0308255069600dc06792ae808b09540408907160e4e44934403f9aa60742011c00b004600fc022808100364c8483940458016008c990926880631c9c17d85f50bd6510a011c00b04aa241c02d80090016042c45d88f51aa623b43398217003641cc2b8846d0fee3cdc419851702ba1a7a008c07d120e042c45d82170016405c01188908017007c053801f0012011400f801100160024015810b006e0a8c0f086ed120230fc2c98ac302f600c40278fb5063e20a440f9259009a1e2c7e58c53088a48e46c7825918b6354c5f3403182f6240499981e100620c7c0de40318a2e0a8c0f086ed12024ccc56192590042314c03080312046506c0d887350ae23f2c3c087bf0fc607ec8538d8f1602316c7dc8d53260901363128fcf0326437c10f81e10dda164c9998901279e076c7da83551052207c39d8fcb0f02408c0fd8d7f00c22c045f3802102fa08ec0264017802e0022022c01718cd0046008803680671bb42b8847901390046005801f02162b0c0f089010012005c633801100c20a8c7fb801b210a18c45808be7027e451a008c01f0012002c00b8c6702f611dc0f093cf0022006c2448b5280230a8c0ec806d00220d1c26183988023054407582bc8017007c4d04009803e002c480800902d22682004c01f0016268400f800b18ca0904057802b0a4a312c48093cf00122a240088c3f2132208c414883d0f8a33d418f8d5d227a2f6430b86d10db219242f385ef0d66319a008c01f0016312c632800915120904057802b0a4a240401f913106563dac00d86170da22eec5ec863b160210dc1aa80111052210c84e86490ae2179c1ea8c66802311d43a6873b0f7a02b41bf814307da04ba004c00b003e02bc0158c651896042c561887f120200fc0048c530c3200441c380330ba242742c78591008a210c3ed873b026e006c2b7813b015a0ebc0a280d2808b007c005802b015e319401f810b1586312c0048c53006610f458085d10b22163c84e861904821494440887f279e045c96e864717760a2c2f385ef0be217a401b8c670ec61afc331932306e612047e785dd0072068406c836906ce18b42d9930906262ee2019c619048214944808823105220f43a6873b0f16045c96e864717760a2c2f385ef006e319c281866317ce114408c8859015604bc09d806503a900464808045187d0026005801f18ca2404057803f005600244118829107a1f1408b8bbb1ed635748438c3e801300fc005801f18ca00ac05793cf2132427421e8c3f160244c4195843700361b4436c857118ce0f5400486b6801702bc37c803f0056002c00889050bae313c62f84531ff61fd488187bf0fc62c14019805518ae))) (q (q (ReplayFast.packedGroup 6 0xc9c02d8019007a00340f380ef04c601ac036834709864a2c03783cb06c200ba01ec0370012010491b892905a61b5c9f6402f85fe28a200cc037064e03bc0fa81df06921f04007802f019a00640e4801580f6005200dc033006e016c006800302223fdc1a9801b04a2216c0f38b73007a0104301818903ee02242898e7e80830024669892a807b506412486111d75006e00683530006044401b805b02c213cc0a3801b1c0a5064101906b1fbe144c5b984f10eae02244c8400da35a0d34001805b006600dc004804702223fdc0f3925d001a051c0b0828f04a213b442d81831441003602d8e05040601a40064033806607bc02d81f5000601c40ef8eaf1d46079c0c78e89105e3a945b98110806700cc8d6805b03ea000c03880c703be3a84756803d205e49747448ea5107e1d847d98ce51ce6080c006403d80ae0b241408f87271e01d48134033800601c408840278206016c0e382bf0db6025200acec11d1620bc75b400b805a0df4424869709723d3a001c037294e0a2c00182a10016041c085805b0212040400a8ef324023aec01393f700ae50da013cebb1c8207d4036806b1c660d340138ecb0166487c01780db207a3b9c77780510fda34bc76f81ff15f9005601b80030542002c151814700b6002406a8107052e0184a53828b0066131451288a902de4d3c3c887950ef61cec8118a5506ba483c51980e7002900ce01b80030542002c08081090546016c00480d5020e040c14b8061294e0a2c036806b1c66009c05981e7023e0054019948b008242bc02240339fb224ac02b859c802b092413a83490f820fec81e400f849209d403b400b9f32002c081400da36a00f492e82ae8017000c02f81e7000600dc1518147052e529c145803303ce016c8c9800b008e4b2c0068015001d002e7ef800a801b011c92e892b054e003449b80588067002406a86fb00b6433414580571a4205dc2ef807d06a6011c1cd892b14560034570809900f1003e0049207055a0f4442f4003806e019c4c58f9903ce003c01b94a70006019412580331da202040619193236a095c90c922126c22f0c1558083010a0f8473d80730619021691081dd25c24c5c36f923a8107486406182ff061e1e6c3b880bb1ce1019601b800f049600cc001806481030d2475d83fb0f8241c474d406580b6529c14b82a3219a3ff48c982b900ca0d4c7ef807d2916348404d406581c627640038ec1049215c413c40339fea003e09a8037001e016ca53805104be0a5c8668ffd232646d4019884b221a028419140338532433402d803306a63f7c03e8d21064900ce0548007135a51e4019890a801f00dca53804700ca00dc12f81df294e386c70c8e151c023874703863f07de1a642a5814b0bee146c4168835106e13e40b187430f12384c00781f500b60bac14a80f705ad003e2a581df003a070c0e087d5041a003c36a800880cb02040fa80648103007410694a7007a097c10f828b052e0a8c26182a701360074106803d09860a9c0438009008e0c240ef80571a4205dc08680e5010206cc140800d1f0e409c228808306b20214046877d0ef21ef43c682f302de08c407f889c811b09ac4ed8525032d0216169816b05e61e443ca877b0f7a09ac5e7837e8107334413440819df63bf474a80f31dc61a6413481ed23464b7c48c407d9f1a471202fc05f14a501d62438057090101be3018189011101a60bb8397021e0522033c2a102050196150805a80c7099401f827280bf22a406a828b00be015c04f401182ee098438481e90c120fc4075813f1eee004411588e280ab0a8c01f404fa4e20042020c00911220934020828124ed013601a805a8097083400e4049809a0c9c058404580ae051c00488b1111622bc96c842120c2109401b850b114900a600b801d01aa01bc01486f9008a222c0b886ab1fd1011600b806f005200740b680d50b2a011445b930b115501167f580d50d563fea014c01d1162035454e8939210a29b200ec0450051005600a801d039a117a022c05b008a012c024804f0dde11b406b81c5119e15c40b883e70bce04144ac803706960a840678f7e809f016c3b5804500b6005c594404980b601bc022805b0ed62cba022c04b00aa0114292804f032a05c402480650de6018402d806312b611bc24791511e9a3fec1a581450d9215bc3fc80cf0ef6430c577829104da02dc03a824e80c7016c02280550a4a013c0b88062809f012c9e7805b00d22302022c04f008a232a027c04f008a2552027c05b002e013c01b805b00964f3c02a818b05422cac2b8847909123c9a027c0550096016c1458291006e062c7f78b2b15d600cc337804e80ab016c02a80170349015602581ad00b6066402480610dea05c4237848f09460d2c0a287f9019e1dec86181550c360a44137807508a90126022804b00aa06b40d286f50092066202ac0450a4a015402593cf00b6019c465808f165601be0c5803680cf016c025806700d322340b6915108de1b242c98fe3118a1fec41285b50ae2234417b828b1b9a091434488c880cf012c02d817123ca06544ad806385ee0a2c04880c480ab012c07188c1161a47944a6404f95ee0b344aa404da94e05d47d780eb0a3a00641938f870021012e02d876b0052016c0228b13162e115405185251186108493085ef006e062c58c4045802e016a014c9250052) (ReplayFast.packedGroup 4 0x347d881f103be01fc751818f000a3a847578eb101fa02f434c800b046e1d6c75584b90a9218f475283df00763a9a006c13500020d447cc800c801f00b400a400d801a0154000400d800209ec7d894a700a209940f8811500120a2c02290cd1ffa02fc054800d02ce05dc14387910f2a1d743fe800f004e091c059801d0e82225c8e6819b08a23fea00ec7c1207a0d22007c517032600e40db8bf8801b06140138faa8003003c033800d003a000402594a100510076006800102ea3fdc604801e801f003400780370001003e088800d83e2000a000c00d03e2000c332800f1fa6003c00681f1000619942f3800100ce200c010805d09d63e32007c00d03e2000c0298f770cca04fc08883f1294e01ac09680ef008e00f4007932b1a7603341e5802f003a06a42b3400fa94e003c3a0834d05fd00360f8800c806f012401b4011802200da02ac055006d00a60fa8028806300c401b401d83ae0072026c04d006d01a600e8f3b006d00d600e8035006d019e193803680cb4c4401b4061803a434401b405f803a39fc01b405ba89600da02ccdc5006d011e8a3801c808b0a5c01b403d8c1200da019c1c9003900be0fe801c8037038401b4019833e0072006c1ef000600cc02d803721a2006c19382630032079c01e91a100361fbc01980370006)) (q (ReplayFast.packedGroup 3 0x18408883f11e8a1314013804e800b000c000851d0002000c05e8005000e00240268ead07fe3a84176885f02560b9a003c0030002015c00b812d001202f40028011006a001c7568ea105a60b9a001d3cf00060164000c00106a20004002800b009600040068fef05ee05d47e28063007e3ec428b8489004a00ac5988022801700041a8800d000200fc005834104a60cbc096806880170034096806900020014088801b001600cc01780310252054a005c00d01fa0004088801b001600fc7d8801500ca003c02f86e100b5003e0f88001001a00fc0ef803904fa006402080c10086003c1a44015945239ac51e400b8002) (ReplayFast.packedGroup 0 0x4581ef000600040094003800600143b5812d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27222 : (runProg 6 (evenMask 217) (s27222,get4 s27222 0) p27222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h70 h76 h78 h84 h88 h94 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1161 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2211,(R Z5676 u102 102),Z2211,Z2211⟩,⟨Z2995,(R Z6731 u18 18),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z238 65),Z4539,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,(R (R Z5294 u84 84) u106 106),Z1388,Z1388⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z5762 u36 36),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7184 u18 18),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4855 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5887 u18 18),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),(R Z7389 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5125 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1947 u6 6) u40 40),(R (R Z5557 u26 26) u102 102),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨Z2788,(R Z6275 u108 108),Z2788,Z2788⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1247,(R Z5235 u84 84),Z1247,Z1247⟩,⟨Z2254,(R Z5713 u36 36),Z2254,Z2254⟩,⟨(R u127 Z3049 127),Z6789,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4770 u26 26) u72 72) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1432 76),(R Z5311 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2477,(R Z5781 u36 36),Z2477,Z2477⟩,⟨Z3200,(R (R Z7227 u18 18) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4888 u72 72) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R Z5491 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2660,(R Z6128 u94 94),Z2660,Z2660⟩,⟨Z3326,(R Z7678 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z961,(R Z5144 u78 78),Z961,Z961⟩,⟨(R u104 Z2073 104),(R Z5582 u26 26),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2841 127),Z6492,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1283,(R (R Z5259 u84 84) u102 102),Z1283,Z1283⟩,⟨Z2330,Z5729,Z2330,Z2330⟩,⟨Z3086,(R (R Z7048 u18 18) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4803 u36 36) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z5367,Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z5802 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R (R Z7246 u18 18) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5078 u36 36) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1847,(R Z5520 u26 26),Z1847,Z1847⟩,⟨(R Z2698 u84 84),(R Z6175 u18 18),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3417,(R Z7728 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1045,(R (R Z5161 u78 78) u102 102),Z1045,Z1045⟩,⟨Z2109,Z5607,Z2109,Z2109⟩,⟨(R u88 Z2898 88),Z6560,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3682⟩⟩,⟨⟨⟨Z141,(R Z4005 u72 72),Z141,Z141⟩,⟨(R Z1340 u94 94),(R (R Z5275 u36 36) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2356,Z5746,Z2356,Z2356⟩,⟨Z3119,Z7162,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4823 u26 26) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5424 u26 26) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5843 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R Z7268 u18 18),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5104 u26 26) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R Z5537 u26 26),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R Z6214 u18 18) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3519,(R Z7810 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z1085,(R Z5189 u78 78),Z1085,Z1085⟩,⟨Z2145,Z5655,Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z6664,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1171,(R Z5220 u84 84),Z1171,Z1171⟩,⟨Z2229,Z5685,Z2229,Z2229⟩,⟨Z3006,(R Z6751 u18 18),Z3006,Z3006⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z4663 u106 106),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1393,(R Z5299 u84 84),Z1393,Z1393⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z5766 u36 36),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3165 127),(R Z7190 u18 18),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4859 u36 36) u72 72) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1712,(R Z5465 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z5991,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3296 127),(R Z7640 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z908,(R Z5130 u78 78),Z908,Z908⟩,⟨(R Z1999 u40 40),(R Z5563 u26 26),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2802 u102 102),(R Z6307 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3604⟩⟩,⟨⟨⟨Z35,Z3831,Z35,Z35⟩,⟨(R Z1257 u26 26),(R (R Z5240 u84 84) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5717 u102 102),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3057 127),Z6844,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R (R Z4774 u36 36) u72 72) u84 84),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1447,(R Z5329 u26 26),Z1447,Z1447⟩,⟨(R u104 Z2495 104),(R Z5785 u36 36),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3209,(R (R Z7233 u18 18) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z5060 u78 78) u84 84),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1791,Z5504,Z1791,Z1791⟩,⟨(R Z2671 u36 36),Z6147,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3341,Z7684,Z3341,Z3341⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5148 u36 36) u78 78) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z5586 u26 26),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6524 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1317,(R Z5263 u84 84),Z1317,Z1317⟩,⟨Z2343,(R Z5733 u106 106),Z2343,Z2343⟩,⟨Z3093,(R Z7052 u18 18),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),(R Z4807 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1508,(R Z5376 u36 36),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R Z5810 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z7251 u18 18),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5088 u26 26) u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1854,(R (R Z5525 u26 26) u106 106),Z1854,Z1854⟩,⟨(R u49 Z2706 49),(R (R Z6190 u18 18) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7755,Z3452,Z3452⟩⟩,⟨⟨Z1052,(R (R Z5165 u78 78) u106 106),Z1052,Z1052⟩,⟨(R Z2131 u106 106),(R Z5616 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6579,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4154 u78 78) u102 102),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1355,(R (R Z5279 u84 84) u102 102),Z1355,Z1355⟩,⟨Z2360,Z5750,Z2360,Z2360⟩,⟨(R Z3123 u108 108),Z7169,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4831 u72 72) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5430 u26 26),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z5847 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3263 127),(R Z7279 u18 18),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5108 u26 26) u78 78) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z5541 u26 26),Z1912,Z1912⟩,⟨Z2753,(R Z6220 u18 18),Z2753,Z2753⟩,⟨Z3528,Z7839,Z3528,Z3528⟩⟩,⟨⟨(R u88 Z1106 88),(R Z5197 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2149,Z5660,Z2149,Z2149⟩,⟨Z2968,(R Z6679 u108 108),Z2968,Z2968⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1217 88),(R (R Z5224 u26 26) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2236 u108 108),(R Z5692 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3015 u106 106),(R Z6756 u18 18),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z300,(R (R Z4756 u72 72) u78 78),Z300,Z300⟩,⟨Z1403,(R Z5303 u84 84),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5770 u36 36) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,(R Z7194 u18 18),Z3182,Z3182⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4865 u36 36) u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1737,(R (R Z5474 u102 102) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2635 113),(R Z6011 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3300 127),Z7646,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z915,(R Z5136 u78 78),Z915,Z915⟩,⟨(R u104 Z2006 104),(R (R Z5567 u26 26) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2811 63),Z6410,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3845,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1264,(R Z5247 u84 84),Z1264,Z1264⟩,⟨Z2317,(R Z5721 u102 102),Z2317,Z2317⟩,⟨Z3068,(R Z6875 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z4780 u72 72) u84 84),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1471,(R Z5336 u26 26),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R (R Z5789 u102 102) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,(R Z7237 u18 18),Z3224,Z3224⟩⟩,⟨⟨Z694,(R (R (R Z5064 u78 78) u84 84) u102 102),Z694,Z694⟩,⟨Z1808,(R Z5509 u26 26),Z1808,Z1808⟩,⟨Z2684,Z6159,Z2684,Z2684⟩,⟨Z3357,(R (R Z7692 u94 94) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z979,(R (R Z5153 u36 36) u78 78),Z979,Z979⟩,⟨Z2089,Z5596,Z2089,Z2089⟩,⟨Z2860,Z6539,Z2860,Z2860⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1324,(R Z5267 u84 84),Z1324,Z1324⟩,⟨Z2348,(R Z5737 u106 106),Z2348,Z2348⟩,⟨Z3097,Z7133,Z3097,Z3097⟩⟩,⟨⟨Z466,(R Z4812 u72 72),Z466,Z466⟩,⟨Z1515,(R Z5400 u106 106),Z1515,Z1515⟩,⟨Z2541,(R Z5816 u102 102),Z2541,Z2541⟩,⟨(R u127 Z3249 127),(R Z7255 u18 18),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5094 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1863 104),(R Z5529 u26 26),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2718 49),(R Z6196 u18 18),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3463,(R Z7759 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z1059,(R (R Z5173 u78 78) u106 106),Z1059,Z1059⟩,⟨Z2137,(R Z5634 u106 106),Z2137,Z2137⟩,⟨(R u49 Z2921 49),(R Z6611 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3704⟩⟩,⟨⟨⟨Z194,(R Z4211 u84 84),Z194,Z194⟩,⟨Z1369,(R (R Z5283 u84 84) u102 102),Z1369,Z1369⟩,⟨Z2364,(R (R (R Z5754 u36 36) u102 102) u106 106),Z2364,Z2364⟩,⟨(R u63 Z3127 63),(R Z7175 u18 18),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4842 u72 72) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1630 u24 24),(R Z5445 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2577 113),(R Z5851 u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3268 63),(R (R Z7284 u18 18) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5112 u26 26) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R (R Z5548 u26 26) u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,(R Z6226 u18 18),Z2767,Z2767⟩,⟨Z3553,(R Z7844 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u70 Z1118 70) 88),(R Z5207 u84 84),(R u88 (R u70 Z1118 70) 88),(R u88 (R u70 Z1118 70) 88)⟩,⟨Z2153,(R Z5664 u36 36),Z2153,Z2153⟩,⟨Z2979,Z6692,Z2979,Z2979⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R Z1232 u72 72) 88),(R (R Z5231 u26 26) u84 84),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨Z2241,(R (R Z5708 u36 36) u102 102),Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R Z6761 u18 18),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4764 u72 72) u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1424,(R Z5307 u84 84),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5775 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,(R Z7201 u18 18),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4875 u72 72) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1761 u102 102),(R Z5480 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2652,(R Z6102 u18 18),Z2652,Z2652⟩,⟨Z3320,Z7657,Z3320,Z3320⟩⟩,⟨⟨Z935,(R Z5140 u78 78),Z935,Z935⟩,⟨Z2029,(R (R Z5571 u26 26) u106 106),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6440,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3854,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1273,(R Z5255 u84 84),Z1273,Z1273⟩,⟨Z2326,(R Z5725 u106 106),Z2326,Z2326⟩,⟨Z3080,(R (R Z7042 u18 18) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4785 u26 26) u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1494 u94 94),(R Z5354 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2518 49),(R (R Z5798 u102 102) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3228 u94 94),(R (R Z7242 u18 18) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5069 u78 78) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,(R (R Z5514 u26 26) u106 106),Z1814,Z1814⟩,⟨Z2694,Z6168,Z2694,Z2694⟩,⟨Z3395,(R Z7710 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R (R Z5157 u78 78) u102 102),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2104,(R Z5601 u106 106),Z2104,Z2104⟩,⟨(R (R Z2884 u24 24) u40 40),Z6555,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1334,(R (R Z5271 u36 36) u84 84),Z1334,Z1334⟩,⟨Z2352,Z5742,Z2352,Z2352⟩,⟨Z3108,(R Z7158 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R Z4816 u26 26) u36 36) u72 72),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1553,(R Z5419 u26 26),Z1553,Z1553⟩,⟨(R u49 Z2546 49),(R Z5838 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R Z7262 u18 18),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5100 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1875,(R (R Z5533 u26 26) u102 102),Z1875,Z1875⟩,⟨(R u113 Z2732 113),(R Z6203 u18 18),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3500,Z7765,Z3500,Z3500⟩⟩,⟨⟨Z1071,(R (R Z5177 u78 78) u106 106),Z1071,Z1071⟩,⟨Z2141,Z5648,Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4519 u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1376,(R Z5289 u84 84),Z1376,Z1376⟩,⟨Z2368,(R (R Z5758 u36 36) u102 102),Z2368,Z2368⟩,⟨(R u63 Z3140 63),(R Z7179 u18 18),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4851 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5454 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z5868,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3272 63),(R Z7288 u18 18),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z5116 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1930,(R (R (R Z5552 u26 26) u102 102) u106 106),Z1930,Z1930⟩,⟨Z2775,(R Z6231 u18 18),Z2775,Z2775⟩,⟨Z3572,Z7850,Z3572,Z3572⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5211 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2160,(R Z5671 u36 36),Z2160,Z2160⟩,⟨(R Z2989 u26 26),Z6704,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1162 88),(R Z5217 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2212,(R Z5677 u102 102),Z2212,Z2212⟩,⟨Z2998,Z6738,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z239 65),Z4545,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,(R (R Z5295 u84 84) u106 106),Z1389,Z1389⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5763 u36 36),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3162 127),(R Z7185 u18 18),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4856 u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z5959,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3293 127),Z7426,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5127 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1948 u6 6) u40 40),(R (R Z5558 u26 26) u102 102),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨Z2790,Z6280,Z2790,Z2790⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1248,(R Z5236 u84 84),Z1248,Z1248⟩,⟨(R Z2263 u36 36),(R Z5714 u36 36),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3050 127),Z6814,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4771 u72 72) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1436 76),(R Z5312 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2478 u40 40),(R Z5782 u36 36),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3201,(R Z7228 u18 18),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5057 u78 78) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),(R Z5492 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2662,Z6131,Z2662,Z2662⟩,⟨Z3327,(R Z7681 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z962,(R Z5145 u78 78),Z962,Z962⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5583 u26 26),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6503 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1285,(R Z5260 u84 84),Z1285,Z1285⟩,⟨Z2331,Z5730,Z2331,Z2331⟩,⟨Z3087,(R Z7049 u18 18),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4804 u72 72) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1502,Z5369,Z1502,Z1502⟩,⟨(R u113 Z2528 113),(R Z5803 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),(R (R Z7247 u18 18) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5079 u78 78) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1848,(R Z5521 u26 26),Z1848,Z1848⟩,⟨(R Z2699 u84 84),(R Z6182 u18 18),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3418,(R Z7731 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z1046,(R (R Z5162 u78 78) u102 102),Z1046,Z1046⟩,⟨Z2121,(R (R Z5610 u36 36) u106 106),Z2121,Z2121⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6563,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3684⟩⟩,⟨⟨⟨Z147,(R Z4007 u72 72),Z147,Z147⟩,⟨Z1341,(R (R Z5276 u36 36) u84 84),Z1341,Z1341⟩,⟨Z2357,Z5747,Z2357,Z2357⟩,⟨(R Z3120 u108 108),(R Z7163 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4824 u26 26) u72 72),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5427 u26 26),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),(R Z5844 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R Z7269 u18 18),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5105 u26 26) u36 36) u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,(R Z5538 u26 26),Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R (R Z6215 u18 18) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3521,(R Z7833 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z1102 u6 6) u18 18) u24 24),(R Z5191 u78 78),(R (R (R Z1102 u6 6) u18 18) u24 24),(R (R (R Z1102 u6 6) u18 18) u24 24)⟩,⟨Z2146,(R Z5656 u106 106),Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1181,(R Z5221 u84 84),Z1181,Z1181⟩,⟨Z2230,Z5686,Z2230,Z2230⟩,⟨Z3009,(R Z6752 u18 18),Z3009,Z3009⟩⟩,⟨⟨(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102),(R (R (R Z4751 u72 72) u78 78) u84 84),(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102),(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102)⟩,⟨Z1394,(R Z5300 u84 84),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5767 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),(R (R Z7191 u18 18) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4861 u36 36) u72 72) u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1733 u36 36),(R (R Z5466 u36 36) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2632 113),Z5995,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3297 127),(R Z7641 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5131 u78 78) u106 106),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5564 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2804 u102 102),Z6311,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1259 u26 26),(R Z5243 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R (R Z5718 u102 102) u106 106),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6859,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z4775 u72 72) u84 84) u102 102),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1452,(R (R Z5330 u26 26) u36 36),Z1452,Z1452⟩,⟨(R Z2503 u108 108),(R Z5786 u36 36),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3214,(R Z7234 u18 18),Z3214,Z3214⟩⟩,⟨⟨Z690,(R (R Z5061 u78 78) u84 84),Z690,Z690⟩,⟨Z1796,Z5505,Z1796,Z1796⟩,⟨Z2678,(R Z6151 u108 108),Z2678,Z2678⟩,⟨Z3351,Z7685,Z3351,Z3351⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5149 u36 36) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z6528 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1318,(R Z5264 u84 84),Z1318,Z1318⟩,⟨Z2344,(R Z5734 u106 106),Z2344,Z2344⟩,⟨Z3094,(R (R Z7123 u94 94) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),(R Z4809 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1509,(R Z5378 u36 36),Z1509,Z1509⟩,⟨(R u113 Z2534 113),(R Z5812 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),(R (R Z7252 u18 18) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5091 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1856 104),(R Z5526 u26 26),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2707 49),(R (R Z6191 u18 18) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,Z7756,Z3455,Z3455⟩⟩,⟨⟨Z1053,(R Z5168 u78 78),Z1053,Z1053⟩,⟨(R Z2133 u106 106),(R (R Z5618 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2912,Z6591,Z2912,Z2912⟩,Z3699⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4193 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1362,(R (R Z5280 u84 84) u102 102),Z1362,Z1362⟩,⟨Z2361,Z5751,Z2361,Z2361⟩,⟨Z3124,Z7171,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4836 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u113 Z2574 113),(R Z5848 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3265 63),(R Z7280 u18 18),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5109 u26 26) u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,(R (R (R Z5542 u26 26) u36 36) u102 102),Z1913,Z1913⟩,⟨Z2756,(R Z6222 u18 18),Z2756,Z2756⟩,⟨Z3536,Z7841,Z3536,Z3536⟩⟩,⟨⟨(R u70 Z1108 70),(R (R Z5199 u84 84) u102 102),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨Z2971,(R Z6680 u108 108),Z2971,Z2971⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1223 88),(R (R (R Z5225 u26 26) u36 36) u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2237 u108 108),Z5704,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3016 u106 106),(R Z6758 u18 18),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4757 u72 72) u78 78),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1412,(R Z5304 u84 84),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5771 u36 36) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3186,(R (R Z7197 u18 18) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4866 u36 36) u72 72),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1754,(R Z5477 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2636 113),Z6015,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,(R Z7647 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z917,(R Z5137 u78 78),Z917,Z917⟩,⟨(R u104 Z2007 104),(R (R Z5568 u26 26) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2814 63),Z6411,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1265,(R (R Z5248 u36 36) u84 84),Z1265,Z1265⟩,⟨Z2318,(R Z5722 u102 102),Z2318,Z2318⟩,⟨Z3071,Z6879,Z3071,Z3071⟩⟩,⟨⟨Z406,(R (R Z4781 u72 72) u84 84),Z406,Z406⟩,⟨Z1473,(R Z5338 u26 26),Z1473,Z1473⟩,⟨(R u49 Z2512 49),(R Z5792 u102 102),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3225 u94 94),(R (R Z7238 u18 18) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z5065 u78 78) u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1809,(R Z5510 u26 26),Z1809,Z1809⟩,⟨Z2685,Z6160,Z2685,Z2685⟩,⟨Z3359,(R Z7693 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z980,(R (R Z5154 u36 36) u78 78),Z980,Z980⟩,⟨Z2090,Z5597,Z2090,Z2090⟩,⟨(R Z2880 u40 40),Z6540,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1328,(R (R (R Z5268 u36 36) u84 84) u102 102),Z1328,Z1328⟩,⟨Z2349,Z5739,Z2349,Z2349⟩,⟨Z3099,Z7134,Z3099,Z3099⟩⟩,⟨⟨Z477,(R (R Z4813 u26 26) u72 72),Z477,Z477⟩,⟨Z1516,Z5411,Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z5817 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),(R Z7256 u18 18),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5095 u78 78) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1868 u108 108),(R Z5530 u26 26),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),(R Z6198 u18 18),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R Z7761 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z1063,(R (R Z5174 u78 78) u106 106),Z1063,Z1063⟩,⟨Z2138,(R Z5635 u106 106),Z2138,Z2138⟩,⟨(R u49 Z2932 49),Z6615,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4246 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,(R (R Z5284 u84 84) u102 102),Z1370,Z1370⟩,⟨Z2365,(R (R Z5755 u36 36) u102 102),Z2365,Z2365⟩,⟨(R u63 Z3128 63),(R Z7176 u18 18),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4848 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),Z5446,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2593,(R Z5852 u106 106),Z2593,Z2593⟩,⟨(R u63 Z3269 63),(R (R Z7285 u18 18) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5113 u26 26) u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R (R Z5549 u26 26) u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2768,(R Z6227 u18 18),Z2768,Z2768⟩,⟨Z3557,(R Z7845 u108 108),Z3557,Z3557⟩⟩,⟨⟨(R u70 Z1121 70),(R (R Z5208 u26 26) u84 84),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2154,(R Z5668 u36 36),Z2154,Z2154⟩,⟨Z2986,Z6696,Z2986,Z2986⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z5232 u26 26) u84 84),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2243,(R Z5709 u36 36),Z2243,Z2243⟩,⟨(R u63 Z3025 63),(R Z6762 u18 18),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4765 u72 72) u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1426 76),(R Z5308 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,(R Z5776 u36 36),Z2454,Z2454⟩,⟨Z3196,(R (R Z7216 u18 18) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4885 u72 72) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),(R Z5481 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2654,(R Z6103 u18 18),Z2654,Z2654⟩,⟨Z3322,(R Z7673 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z938,(R (R Z5141 u78 78) u106 106),Z938,Z938⟩,⟨(R u104 Z2061 104),(R Z5573 u26 26),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2834 127),Z6464,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3858,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1274,(R Z5256 u84 84),Z1274,Z1274⟩,⟨Z2327,Z5726,Z2327,Z2327⟩,⟨Z3082,(R Z7043 u18 18),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),(R Z4788 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1495 u94 94),(R Z5356 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z5799 u102 102) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3229 u94 94),(R (R (R Z7243 u18 18) u94 94) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5070 u78 78) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,(R Z5515 u26 26),Z1815,Z1815⟩,⟨(R Z2695 u84 84),(R Z6170 u18 18),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3397,(R (R Z7723 u94 94) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z1023,(R (R (R Z5158 u78 78) u102 102) u106 106),Z1023,Z1023⟩,⟨Z2105,Z5604,Z2105,Z2105⟩,⟨(R (R Z2885 u24 24) u40 40),Z6556,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1335 u94 94),(R (R Z5272 u36 36) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2353,Z5743,Z2353,Z2353⟩,⟨Z3110,Z7159,Z3110,Z3110⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4817 u26 26) u72 72) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5420 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z5840 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),(R Z7263 u18 18),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5101 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1880,(R Z5534 u26 26),Z1880,Z1880⟩,⟨(R u113 Z2733 113),(R Z6204 u18 18),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z7767,Z3505,Z3505⟩⟩,⟨⟨Z1072,(R Z5181 u78 78),Z1072,Z1072⟩,⟨Z2142,Z5652,Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R Z6655 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4525 u106 106),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1381,(R Z5290 u84 84),Z1381,Z1381⟩,⟨Z2369,(R (R Z5759 u36 36) u102 102),Z2369,Z2369⟩,⟨(R u127 Z3151 127),(R Z7180 u18 18),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4852 u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z5869,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3273 63),(R Z7290 u18 18),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5118 u78 78) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,(R (R Z5554 u26 26) u102 102),Z1932,Z1932⟩,⟨Z2776,Z6242,Z2776,Z2776⟩,⟨Z3575,Z7852,Z3575,Z3575⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5212 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R Z5672 u102 102),Z2189,Z2189⟩,⟨(R Z2990 u26 26),Z6706,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1165 88),(R Z5218 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2214,(R Z5678 u102 102),Z2214,Z2214⟩,⟨Z3002,(R Z6748 u18 18),Z3002,Z3002⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u78 78),Z4547,(R (R (R u70 Z294 70) u72 72) u78 78),(R (R (R u70 Z294 70) u72 72) u78 78)⟩,⟨Z1390,(R (R Z5296 u84 84) u106 106),Z1390,Z1390⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5764 u36 36),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3163 127),(R Z7186 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4857 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5962 u18 18),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5128 u36 36) u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1950 u6 6) u40 40),(R (R Z5559 u26 26) u106 106),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨Z2794,Z6282,Z2794,Z2794⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1251,(R (R Z5237 u36 36) u84 84),Z1251,Z1251⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5715 u36 36),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3051 127),(R Z6829 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4772 u72 72) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1439 76),(R Z5320 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2479 u40 40),(R Z5783 u36 36),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3203,(R Z7230 u18 18),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5058 u78 78) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),(R Z5493 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z6135,Z2665,Z2665⟩,⟨Z3331,Z7682,Z3331,Z3331⟩⟩,⟨⟨(R Z964 u84 84),(R Z5146 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5584 u26 26),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z6515 u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z1286,(R (R Z5261 u84 84) u106 106),Z1286,Z1286⟩,⟨Z2338,Z5731,Z2338,Z2338⟩,⟨Z3091,(R Z7050 u18 18),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),(R Z4805 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z5371,Z1503,Z1503⟩,⟨(R u113 Z2529 113),(R Z5805 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),(R Z7248 u18 18),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5086 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1850 104),(R (R Z5522 u26 26) u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2700,(R Z6183 u18 18),Z2700,Z2700⟩,⟨Z3420,(R Z7743 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z1048,(R (R Z5163 u78 78) u102 102),Z1048,Z1048⟩,⟨Z2128,(R Z5614 u36 36),Z2128,Z2128⟩,⟨(R u88 Z2903 88),Z6564,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3686⟩⟩,⟨⟨⟨Z153,(R Z4145 u78 78),Z153,Z153⟩,⟨Z1343,(R (R Z5277 u84 84) u102 102),Z1343,Z1343⟩,⟨Z2358,Z5748,Z2358,Z2358⟩,⟨(R Z3121 u108 108),(R Z7165 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z512,(R (R Z4825 u26 26) u72 72),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5428 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),(R Z5845 u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3259 127),(R Z7270 u18 18),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5106 u26 26) u78 78) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,(R Z5539 u26 26),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R Z6218 u18 18),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R Z7835 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u88 Z1103 88),(R Z5192 u78 78),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2147,Z5657,Z2147,Z2147⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1210 88),(R (R Z5222 u26 26) u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2231,(R Z5689 u106 106),Z2231,Z2231⟩,⟨(R Z3012 u106 106),(R (R Z6753 u18 18) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u102 102),(R (R Z4753 u72 72) u78 78),(R (R (R u70 Z298 70) u78 78) u102 102),(R (R (R u70 Z298 70) u78 78) u102 102)⟩,⟨Z1399,(R Z5301 u84 84),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5768 u36 36) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,(R Z7192 u18 18),Z3175,Z3175⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4862 u36 36) u72 72),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1735 u36 36),(R Z5469 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2633 113),Z5999,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),(R Z7642 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5134 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5565 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,(R Z6331 u108 108),Z2806,Z2806⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1260 u26 26),(R Z5244 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R Z5719 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6870,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z4776 u72 72) u84 84),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1456,(R (R Z5331 u26 26) u102 102),Z1456,Z1456⟩,⟨(R u49 Z2509 49),(R Z5787 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,(R Z7235 u18 18),Z3215,Z3215⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5062 u78 78) u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1797,Z5506,Z1797,Z1797⟩,⟨Z2679,Z6155,Z2679,Z2679⟩,⟨Z3352,Z7687,Z3352,Z3352⟩⟩,⟨⟨Z969,(R (R (R Z5150 u36 36) u78 78) u106 106),Z969,Z969⟩,⟨Z2084,(R Z5589 u102 102),Z2084,Z2084⟩,⟨Z2855,(R Z6532 u94 94),Z2855,Z2855⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R Z5265 u84 84),Z1322,Z1322⟩,⟨Z2345,(R Z5735 u106 106),Z2345,Z2345⟩,⟨Z3095,Z7131,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z452 65),(R Z4810 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R Z5381 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z5813 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R Z7253 u18 18),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5092 u36 36) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1857 104),(R Z5527 u26 26),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2713 49),(R Z6194 u18 18),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3456,Z7757,Z3456,Z3456⟩⟩,⟨⟨Z1057,(R Z5170 u78 78),Z1057,Z1057⟩,⟨(R Z2134 u106 106),(R Z5623 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2917 49),Z6592,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4195 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1364,(R (R Z5281 u84 84) u102 102),Z1364,Z1364⟩,⟨Z2362,Z5752,Z2362,Z2362⟩,⟨(R u63 Z3125 63),Z7172,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4838 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1627 u24 24),Z5440,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),(R Z5849 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),(R Z7282 u18 18),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5110 u26 26) u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1917,(R (R (R Z5544 u26 26) u36 36) u106 106),Z1917,Z1917⟩,⟨Z2764,(R Z6223 u18 18),Z2764,Z2764⟩,⟨Z3539,Z7842,Z3539,Z3539⟩⟩,⟨⟨(R u70 Z1112 70),(R Z5205 u84 84),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨Z2976,(R Z6683 u108 108),Z2976,Z2976⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R (R Z5226 u26 26) u84 84) u102 102),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R Z2238 u108 108),Z5706,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3017 u106 106),(R (R Z6759 u18 18) u108 108),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1421,(R Z5305 u84 84),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5772 u36 36) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3188,(R Z7199 u18 18),Z3188,Z3188⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4867 u36 36) u72 72),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5478 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2645,Z6019,Z2645,Z2645⟩,⟨Z3318,Z7648,Z3318,Z3318⟩⟩,⟨⟨Z922,(R (R Z5138 u36 36) u78 78),Z922,Z922⟩,⟨(R u104 Z2009 104),(R (R Z5569 u26 26) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),(R Z6431 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1267,(R (R Z5249 u84 84) u102 102),Z1267,Z1267⟩,⟨Z2319,(R Z5723 u102 102),Z2319,Z2319⟩,⟨Z3073,(R Z7037 u18 18),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4782 u72 72) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z5339 u26 26),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R (R Z5796 u102 102) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3226 u94 94),(R (R Z7239 u18 18) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z696 u6 6),(R (R (R Z5066 u78 78) u84 84) u106 106),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1812,(R (R Z5511 u26 26) u36 36),Z1812,Z1812⟩,⟨Z2687,Z6163,Z2687,Z2687⟩,⟨Z3392,(R Z7695 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z990,(R (R Z5155 u36 36) u78 78),Z990,Z990⟩,⟨Z2093,(R Z5598 u36 36),Z2093,Z2093⟩,⟨(R (R Z2882 u24 24) u40 40),Z6547,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1329,(R (R Z5269 u36 36) u84 84),Z1329,Z1329⟩,⟨Z2350,Z5740,Z2350,Z2350⟩,⟨Z3101,Z7135,Z3101,Z3101⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4814 u26 26) u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1520,Z5414,Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R Z5819 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),(R Z7257 u18 18),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5098 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z5531 u26 26),Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R Z6199 u18 18),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z7762 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1065,(R (R Z5175 u78 78) u106 106),Z1065,Z1065⟩,⟨Z2139,(R Z5636 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2940 113),Z6620,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4405 u26 26),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1371,(R Z5287 u84 84),Z1371,Z1371⟩,⟨Z2366,(R (R Z5756 u36 36) u102 102),Z2366,Z2366⟩,⟨(R u63 Z3136 63),(R (R Z7177 u18 18) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4849 u36 36) u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1649 88),(R Z5447 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,Z5853,Z2594,Z2594⟩,⟨(R u63 Z3270 63),(R (R Z7286 u18 18) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5114 u26 26) u78 78),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1922 u102 102),(R (R Z5550 u26 26) u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2769,(R Z6228 u18 18),Z2769,Z2769⟩,⟨Z3560,(R Z7846 u108 108),Z3560,Z3560⟩⟩,⟨⟨Z1129,(R Z5209 u84 84),Z1129,Z1129⟩,⟨Z2155,(R Z5669 u36 36),Z2155,Z2155⟩,⟨(R Z2987 u26 26),Z6700,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),(R (R Z5233 u26 26) u84 84),(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,⟨Z2245,(R (R Z5710 u36 36) u106 106),Z2245,Z2245⟩,⟨(R u63 Z3037 63),(R Z6763 u18 18),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4767 u72 72) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1427,(R Z5309 u84 84),Z1427,Z1427⟩,⟨(R Z2475 u40 40),(R Z5777 u36 36),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3197,(R Z7217 u18 18),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4886 u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5489 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2656,Z6106,Z2656,Z2656⟩,⟨Z3324,Z7674,Z3324,Z3324⟩⟩,⟨⟨Z940,(R Z5142 u78 78),Z940,Z940⟩,⟨(R u104 Z2062 104),(R Z5577 u26 26),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2837 127),Z6472,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1280,(R Z5257 u84 84),Z1280,Z1280⟩,⟨Z2328,Z5727,Z2328,Z2328⟩,⟨Z3083,(R Z7044 u18 18),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4799 u26 26) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),(R Z5363 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R (R Z7244 u18 18) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5071 u78 78) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z5517 u26 26),Z1817,Z1817⟩,⟨(R Z2696 u84 84),(R Z6171 u18 18),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3399,(R (R Z7724 u94 94) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z1025,(R (R Z5159 u78 78) u102 102),Z1025,Z1025⟩,⟨Z2107,Z5605,Z2107,Z2107⟩,⟨(R u88 Z2892 88),Z6558,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1336 u94 94),(R (R Z5273 u36 36) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2354,Z5744,Z2354,Z2354⟩,⟨Z3112,Z7160,Z3112,Z3112⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R (R Z4819 u26 26) u72 72) u106 106),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5421 u26 26) u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5841 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3255 127),(R Z7264 u18 18),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5102 u26 26) u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R (R Z5535 u26 26) u106 106),Z1892,Z1892⟩,⟨(R u113 Z2738 113),(R Z6210 u18 18),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3510,Z7768,Z3510,Z3510⟩⟩,⟨⟨Z1075,(R Z5183 u78 78),Z1075,Z1075⟩,⟨Z2143,(R Z5653 u36 36),Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z6660,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4527 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,(R Z5291 u84 84),Z1382,Z1382⟩,⟨Z2377,(R (R Z5760 u36 36) u102 102),Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R Z7182 u18 18),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4853 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z5871,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3274 63),(R Z7291 u18 18),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5120 u78 78) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R (R Z5555 u26 26) u102 102),Z1941,Z1941⟩,⟨Z2778,Z6246,Z2778,Z2778⟩,Z3578⟩,⟨⟨(R u88 Z1156 88),(R (R Z5213 u84 84) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2191,(R (R Z5673 u102 102) u106 106),Z2191,Z2191⟩,⟨(R Z2991 u26 26),Z6708,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1167,(R Z5219 u84 84),Z1167,Z1167⟩,⟨Z2215,(R Z5679 u102 102),Z2215,Z2215⟩,⟨Z3004,(R Z6749 u18 18),Z3004,Z3004⟩⟩,⟨⟨(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102),Z4549,(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102),(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102)⟩,⟨Z1392,(R (R Z5297 u84 84) u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z5765 u36 36),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3164 127),(R Z7187 u18 18),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4858 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z5963 u18 18),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R Z7639 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5129 u78 78) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5562 u26 26),Z1977,Z1977⟩,⟨Z2797,Z6290,Z2797,Z2797⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,(R (R Z5238 u84 84) u102 102),Z1254,Z1254⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5716 u36 36),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3056 127),(R Z6835 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4773 u72 72) u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1442 u84 84),(R Z5327 u26 26),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u104 Z2494 104),(R Z5784 u36 36),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3208,(R Z7232 u18 18),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5059 u26 26) u78 78) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),Z5503,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),Z6139,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3335,Z7683,Z3335,Z3335⟩⟩,⟨⟨(R Z965 u84 84),(R Z5147 u78 78),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z5585 u26 26),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6520 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1287,(R Z5262 u84 84),Z1287,Z1287⟩,⟨Z2342,(R Z5732 u106 106),Z2342,Z2342⟩,⟨Z3092,(R Z7051 u18 18),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4806 u72 72) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,Z5372,Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z5807 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R Z7249 u18 18),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z5087 u78 78),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z1851 104),(R (R Z5523 u26 26) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2705 49),(R Z6186 u18 18),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,(R Z7754 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z1051,(R (R Z5164 u78 78) u102 102),Z1051,Z1051⟩,⟨(R Z2130 u106 106),(R Z5615 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6566,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4153 u78 78) u102 102),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1345,(R (R (R Z5278 u84 84) u102 102) u106 106),Z1345,Z1345⟩,⟨Z2359,Z5749,Z2359,Z2359⟩,⟨(R Z3122 u108 108),(R Z7166 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4827 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5429 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5846 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),(R (R Z7278 u18 18) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,(R (R Z5107 u26 26) u78 78),Z758,Z758⟩,⟨Z1911,(R Z5540 u26 26),Z1911,Z1911⟩,⟨Z2750,(R Z6219 u18 18),Z2750,Z2750⟩,⟨Z3525,(R Z7836 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u88 (R u70 Z1105 70) 88),(R (R Z5194 u26 26) u84 84),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z2148,Z5659,Z2148,Z2148⟩,⟨Z2965,(R Z6675 u108 108),Z2965,Z2965⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1212 88),(R (R Z5223 u26 26) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2235,(R Z5690 u106 106),Z2235,Z2235⟩,⟨(R Z3014 u106 106),(R Z6754 u18 18),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102),(R (R (R Z4754 u26 26) u72 72) u78 78),(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102),(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102)⟩,⟨Z1401,(R Z5302 u84 84),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5769 u36 36) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,(R Z7193 u18 18),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4864 u36 36) u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1736 u36 36),(R Z5472 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),Z6007,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),Z7643,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z914 u84 84),(R Z5135 u78 78),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2004 104),(R (R Z5566 u26 26) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2808 63),Z6336,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1262,(R Z5246 u84 84),Z1262,Z1262⟩,⟨Z2316,(R Z5720 u102 102),Z2316,Z2316⟩,⟨(R u127 Z3063 127),(R Z6874 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4777 u72 72) u84 84) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1470,(R (R Z5333 u26 26) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R Z5788 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,(R Z7236 u18 18),Z3220,Z3220⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z5063 u36 36) u78 78) u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1799,Z5508,Z1799,Z1799⟩,⟨Z2681,Z6156,Z2681,Z2681⟩,⟨Z3355,(R Z7689 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z978,(R (R Z5152 u36 36) u78 78),Z978,Z978⟩,⟨Z2086,(R Z5591 u106 106),Z2086,Z2086⟩,⟨Z2859,Z6535,Z2859,Z2859⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,(R Z5266 u84 84),Z1323,Z1323⟩,⟨Z2347,(R Z5736 u106 106),Z2347,Z2347⟩,⟨Z3096,(R Z7132 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z459,(R Z4811 u72 72),Z459,Z459⟩,⟨Z1514,(R Z5399 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2540 113),(R Z5815 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R Z7254 u18 18),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5093 u78 78) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,(R Z5528 u26 26),Z1860,Z1860⟩,⟨(R u49 Z2717 49),(R Z6195 u18 18),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3458,Z7758,Z3458,Z3458⟩⟩,⟨⟨Z1058,(R Z5171 u78 78),Z1058,Z1058⟩,⟨Z2135,Z5631,Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6607,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4209 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1366,(R (R Z5282 u84 84) u102 102),Z1366,Z1366⟩,⟨Z2363,(R (R Z5753 u36 36) u102 102),Z2363,Z2363⟩,⟨(R u63 Z3126 63),(R Z7173 u18 18),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4840 u72 72) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1629,Z5442,Z1629,Z1629⟩,⟨(R u113 Z2576 113),(R Z5850 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3267 63),(R (R Z7283 u18 18) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5111 u26 26) u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R (R Z5547 u26 26) u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2765,(R Z6224 u18 18),Z2765,Z2765⟩,⟨Z3542,(R Z7843 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u88 (R u70 Z1114 70) 88),(R Z5206 u84 84),(R u88 (R u70 Z1114 70) 88),(R u88 (R u70 Z1114 70) 88)⟩,⟨Z2152,(R (R Z5663 u36 36) u102 102),Z2152,Z2152⟩,⟨Z2977,Z6691,Z2977,Z2977⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R (R Z5228 u26 26) u84 84) u106 106),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨(R Z2240 u108 108),Z5707,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R Z6760 u18 18),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1423 76),(R Z5306 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5773 u36 36) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R Z7200 u18 18),Z3194,Z3194⟩⟩,⟨⟨Z618,(R (R (R Z4869 u72 72) u102 102) u106 106),Z618,Z618⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5479 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2647,Z6023,Z2647,Z2647⟩,⟨Z3319,Z7651,Z3319,Z3319⟩⟩,⟨⟨Z926,(R (R Z5139 u78 78) u102 102),Z926,Z926⟩,⟨(R u104 Z2010 104),(R (R Z5570 u26 26) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2821 63),Z6436,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1268,(R Z5254 u84 84),Z1268,Z1268⟩,⟨Z2321,(R Z5724 u102 102),Z2321,Z2321⟩,⟨Z3079,(R Z7041 u18 18),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4783 u72 72) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1493,(R Z5353 u36 36),Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R (R Z5797 u102 102) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3227 u94 94),(R (R Z7240 u18 18) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5068 u78 78) u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1813,(R (R Z5512 u26 26) u102 102),Z1813,Z1813⟩,⟨Z2690,Z6164,Z2690,Z2690⟩,⟨Z3393,(R Z7708 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z5156 u36 36) u78 78),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2102,(R Z5599 u102 102),Z2102,Z2102⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6551 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1330,Z1330⟩,⟨Z2351,Z5741,Z2351,Z2351⟩,⟨Z3106,Z7136,Z3106,Z3106⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4815 u26 26) u72 72),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1522 u26 26),Z5417,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2544 49),(R Z5820 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3252 127),(R (R Z7260 u18 18) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5099 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R (R Z5532 u26 26) u36 36),Z1873,Z1873⟩,⟨(R u113 Z2731 113),(R Z6202 u18 18),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,Z7763,Z3498,Z3498⟩⟩,⟨⟨Z1070,(R (R Z5176 u78 78) u106 106),Z1070,Z1070⟩,⟨Z2140,Z5646,Z2140,Z2140⟩,⟨(R u113 Z2943 113),Z6624,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4517 u102 102),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1375,(R Z5288 u84 84),Z1375,Z1375⟩,⟨Z2367,(R (R Z5757 u36 36) u102 102),Z2367,Z2367⟩,⟨(R u63 Z3138 63),(R Z7178 u18 18),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4850 u72 72) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1655 u94 94),Z5450,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2595 49),Z5865,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3271 63),(R Z7287 u18 18),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5115 u78 78),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1929,(R (R Z5551 u26 26) u102 102),Z1929,Z1929⟩,⟨Z2773,(R Z6230 u18 18),Z2773,Z2773⟩,⟨Z3561,(R Z7848 u108 108),Z3561,Z3561⟩⟩,⟨⟨Z1141,(R Z5210 u84 84),Z1141,Z1141⟩,⟨Z2156,(R Z5670 u36 36),Z2156,Z2156⟩,⟨(R Z2988 u26 26),Z6703,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R (R Z5234 u26 26) u84 84),Z1235,Z1235⟩,⟨Z2248,(R Z5711 u36 36),Z2248,Z2248⟩,⟨(R u127 Z3045 127),(R Z6774 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4769 u72 72) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1430 76),(R Z5310 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2476 u40 40),(R Z5779 u36 36),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3198,(R Z7224 u18 18),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4887 u72 72) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R Z5490 u106 106),Z1765,Z1765⟩,⟨Z2658,Z6112,Z2658,Z2658⟩,⟨Z3325,Z7677,Z3325,Z3325⟩⟩,⟨⟨Z960,(R Z5143 u78 78),Z960,Z960⟩,⟨(R u104 Z2064 104),(R Z5581 u26 26),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2840 127),Z6480,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1282,(R (R Z5258 u36 36) u84 84),Z1282,Z1282⟩,⟨Z2329,Z5728,Z2329,Z2329⟩,⟨Z3085,(R Z7047 u18 18),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z437 65),(R Z4802 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1497 u94 94),(R Z5364 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),(R (R Z7245 u18 18) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5072 u78 78) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1845 104),(R Z5519 u26 26),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2697 u84 84),(R Z6174 u18 18),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3412,(R (R Z7726 u94 94) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z1044,(R (R Z5160 u78 78) u102 102),Z1044,Z1044⟩,⟨Z2108,Z5606,Z2108,Z2108⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6559,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3680⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R Z1339 u94 94),(R (R Z5274 u36 36) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2355,Z5745,Z2355,Z2355⟩,⟨(R Z3118 u108 108),Z7161,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4822 u26 26) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5422 u26 26) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5842 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),(R (R Z7267 u18 18) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5103 u26 26) u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5536 u26 26),Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R Z6211 u18 18),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R Z7808 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z1076,(R Z5186 u78 78),Z1076,Z1076⟩,⟨Z2144,(R Z5654 u102 102),Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4537,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,(R (R Z5292 u84 84) u106 106),Z1387,Z1387⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5761 u36 36) u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7183 u18 18) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4854 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),Z5872,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3291 127),(R Z7292 u18 18),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5124 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1946 u6 6) u40 40),(R (R Z5556 u26 26) u102 102),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨Z2781,Z6254,Z2781,Z2781⟩,Z3579⟩,⟨⟨(R u88 Z1158 88),(R Z5214 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2210,(R Z5674 u102 102),Z2210,Z2210⟩,⟨Z2992,Z6712,Z2992,Z2992⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27222 ok27222)
