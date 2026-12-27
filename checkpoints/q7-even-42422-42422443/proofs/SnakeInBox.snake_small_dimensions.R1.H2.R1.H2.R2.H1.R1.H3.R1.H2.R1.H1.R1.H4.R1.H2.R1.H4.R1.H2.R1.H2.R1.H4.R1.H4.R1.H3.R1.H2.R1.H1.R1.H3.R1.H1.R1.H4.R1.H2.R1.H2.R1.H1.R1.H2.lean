import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s34767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 1044909887320260616) (lf 57349)) (node (lf 127005875364007) (lf 95662612267024) (lf 9002947957855609290808) (lf 127005875364007)) (node (lf 4899528713) (lf 8265105209906579554348) (lf 4899528713) (lf 4899528713)) (node (lf 1925323) (lf 860290892048072712) (lf 1925323) (lf 1925323))) (node (node (lf 5033271307) (lf 13086851088) (lf 7305676342096147333132) (lf 5033271307)) (node (lf 11611234445) (lf 1117010363385823248) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434513) (lf 100061195796534) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147507) (lf 1004413777510744084) (lf 8121147507) (lf 8121147507))) (node (node (lf 5704491029) (lf 107214598144054) (lf 8560117993903508357140) (lf 5704491029)) (node (lf 3825508373) (lf 85770229088284) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278219) (lf 119852807913536) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 945849386612178986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719763613) (lf 113262784577614) (lf 1098999263142838308) (lf 121508719763613)) (node (lf 1548349) (lf 981877083783921704) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 1117010363385823308) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 1098987168514957382) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3178857) (lf 7453313342881852227592) (lf 1335435)) (node (lf 57727112241161) (lf 102259413696528) (lf 9002947960054632546364) (lf 57727112241161)) (node (lf 12175328519691929477130) (lf 837765196524503086) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16175194347) (lf 1004384090159480844) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217707533) (lf 13087244304) (lf 8117414146134136815628) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 756690504942682140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097870) (lf 8265105215404137693238) (lf 15034097870) (lf 15034097870)) (node (lf 66528440393833) (lf 105014769303588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659209) (lf 981891933633462330) (lf 7748569341049868779540) (lf 10134659209)) (node (lf 135802102669491) (lf 774711499716657192) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 131949717749824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 1004418177570586674) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 1080981571400237142) (lf 9002812842170206535722) (lf 778267)) (node (lf 8389107741) (lf 9150666016837537234984) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 8265105228598277226574) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 990906280049344592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 7674755336560062316552) (lf 9463472261)) (node (lf 127555698237606) (lf 5100863504) (lf 9003056051943247773766) (lf 127555698237606)) (node (lf 6241755149) (lf 95665833705518) (lf 6241755149) (lf 6241755149)) (node (lf 17248952553) (lf 909804096918732812) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 92369916002344) (lf 9002947933666353479692) (lf 3154255887)) (node (lf 7583670289) (lf 783712101364776988) (lf 7583670289) (lf 7583670289)) (node (lf 133605361344659) (lf 1008908577555447866) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114409) (lf 115455096930340) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959660571) (lf 123158389325888) (lf 909820588183601188) (lf 3959660571)) (node (lf 66524279136297) (lf 819747495453573160) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 123151745450056) (lf 68725987057749) (lf 68725987057749)) (node (lf 3219847) (lf 936853738202202168) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 85766739034128) (lf 7305739413381651562546) (lf 1564815)) (node (lf 4362575929) (lf 94562832351276) (lf 4362575929) (lf 4362575929)) (node (lf 16577798375) (lf 9150593984532266614870) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 1098999263142838335) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 9002677717688710758412) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 8322121744) (lf 9003056058540317540434) (lf 8633913991695816810658)) (node (lf 131405532717199) (lf 8265105211006091182126) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 747678908379611156) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 95668450951214) (lf 9002758786880050085908) (lf 3422724115)) (node (lf 1089971177395601554) (lf 85767007764508) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248672326) (lf 123151745351744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329235005) (lf 1004413778718703654) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 131954482479176) (lf 909830483788398628) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 92364614402088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15034196124) (lf 136347764326472) (lf 15034196124) (lf 15034196124)) (node (lf 3391773) (lf 1004418178241675324) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 1080956277062172688) (lf 7453331383668640809016) (lf 1400995)) (node (lf 47834058006599) (lf 963864884029259820) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 115461539487826) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490127) (lf 6567707497755597504520) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3342685) (lf 7674593206973476683784) (lf 155655)) (node (lf 8486322021408760414342) (lf 1080959575597105168) (lf 8560280143281303289912) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 9150666019036560490540) (lf 7047094345) (lf 7047094345)) (node (lf 16846250187) (lf 936853734980976648) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 13086916624) (lf 7674647252368028483596) (lf 10403029131)) (node (lf 3154468903) (lf 1080987063388209168) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1116992771199598646) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 945837291984273428) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 981891933365026870) (lf 7674692292762348781588) (lf 85771907383428)) (node (lf 7852236837) (lf 1116978477548601372) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608357357895706) (lf 8322187328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 1098983323848310826) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730829) (lf 1080977173353726030) (lf 9002812839971183280166) (lf 121508719730829)) (node (lf 4094124077) (lf 92367298854952) (lf 4094124077) (lf 4094124077)) (node (lf 15101206689) (lf 1080987063388209228) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 1004417079669555274) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8560117987306438590472) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1080966172666970128) (lf 9003056046445689634876) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 95663149285422) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 747674510333100044) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098442) (lf 107212853280796) (lf 7674737324360576057356) (lf 81000834017453136398098442)) (node (lf 7583686701) (lf 6715389547731715719196) (lf 7583686701) (lf 7583686701)) (node (lf 16107962577) (lf 102260219052090) (lf 16107962577) (lf 16107962577)) (node (lf 113643749955258445950943288) (lf 101161445556260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1515671) (lf 4832362531) (lf 8117513229723985657876) (lf 1515671)) (node (lf 135801968418983) (lf 9150359772062875484200) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 117653516157000) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 1044932977064927282) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 1080983770423492698) (lf 8560118005998136262698) (lf 1319067)) (node (lf 12685099180) (lf 783720897994670124) (lf 12685099180) (lf 12685099180)) (node (lf 1089999768120737954) (lf 9150593980134220103758) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3506497) (lf 1098992666072973375) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3219847) (lf 8117513223126915891208) (lf 1105927)) (node (lf 127555698237576) (lf 119852807815184) (lf 9002947967751213940810) (lf 127555698237576)) (node (lf 61028197556295) (lf 1080959575597350958) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731804368) (lf 1004418175020449804) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892706443) (lf 107213658685480) (lf 9003001976861882023948) (lf 13892706443)) (node (lf 7583834129) (lf 8855220867485170778140) (lf 7583834129) (lf 7583834129)) (node (lf 1089990970752647314) (lf 1008908577555513402) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712016057) (lf 122610311200804) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361547) (lf 10939760704) (lf 846774590507466788) (lf 10537361547)) (node (lf 66524816023593) (lf 8264961092519480180776) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 981902372551442504) (lf 68725987057693) (lf 68725987057693)) (node (lf 3457287) (lf 990896933730746424) (lf 3457287) (lf 3457287))) (node (node (lf 6509830173) (lf 1116978477548142608) (lf 9002857882564526833714) (lf 6509830173)) (node (lf 1630403) (lf 1080958476085624876) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8855446081551400173658) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 1099005867393450088) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 107213658325008) (lf 846753699786424332) (lf 1122313)) (node (lf 1417261) (lf 1080977167783411728) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 8265123225404600696878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 860285395295158292) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 6936777493816350752788) (lf 5570453523)) (node (lf 3825623077) (lf 1116978477548437532) (lf 3825623077) (lf 3825623077)) (node (lf 16577650899) (lf 113254932774976) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227422780) (lf 1004423674323501094) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663780156267462668) (lf 13087244360) (lf 1098981670956531748) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 1116985074618204200) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 1080977167783411788) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 1044938474623066172) (lf 3440927) (lf 3440927))) (node (node (lf 30239724199943) (lf 819749693805658128) (lf 9002857885863061717048) (lf 30239724199943)) (node (lf 12027736546106405347334) (lf 1116987273641558060) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835915945) (lf 630578720997998600) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162451) (lf 7674512142180183867400) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 7674611221371986198536) (lf 1204357)) (node (lf 31338833174565) (lf 100060390408208) (lf 8117459208518689669180) (lf 31338833174565)) (node (lf 12101532530700077023240) (lf 7896026214343152943150) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1966314) (lf 1004418174752014344) (lf 1966314) (lf 1966314))) (node (node (lf 13624270987) (lf 119859854393360) (lf 7305739392490930634764) (lf 13624270987)) (node (lf 96218744414351) (lf 131949717749776) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 1080963973643829302) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 1044940126843371540) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 107214598537270) (lf 9002857866071852417044) (lf 1237127)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 117656066375744) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 846774592856358962) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939724) (lf 123156241842260) (lf 8117396146029278461990) (lf 8117414157133615939724)) (node (lf 4362575917) (lf 1080956277062533160) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 131949717749836) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 990902975072010314) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 8117414143935113560072) (lf 2483101701)) (node (lf 7046897705) (lf 113254932676624) (lf 8117504250012521594950) (lf 7046897705)) (node (lf 8634058124478159274122) (lf 1116988373153087534) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 860285394758287372) (lf 16040714415) (lf 16040714415))) (node (node (lf 95118293049477) (lf 1008913529384468508) (lf 7674755338759085572108) (lf 95118293049477)) (node (lf 4362461201) (lf 774704902915325980) (lf 4362461201) (lf 4362461201)) (node (lf 50033618214931) (lf 102262903406650) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710125199416) (lf 108864469516324) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1220745) (lf 113260637044800) (lf 9003056024455457079316) (lf 1220745)) (node (lf 9076653869361651826838) (lf 783718698971414568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 136347495530568) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 1099000916571226162) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 1117015863829921888) (lf 7674692304856976687146) (lf 1826977)) (node (lf 1564735) (lf 8855220876281263800364) (lf 1564735) (lf 1564735)) (node (lf 958565) (lf 119855089664084) (lf 958565) (lf 958565)) (node (lf 3195205) (lf 1004423677276291154) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 9003056017858387312648) (lf 4765048839)) (node (lf 102816082665643) (lf 8322088976) (lf 9003002010946742485066) (lf 102816082665643)) (node (lf 114912858300615) (lf 8265069182209072152622) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679219) (lf 1044957718492545036) (lf 7852679219) (lf 7852679219))) (node (node (lf 927837190347636870) (lf 1080971124227833896) (lf 891794094777729044) (lf 927837190347636870)) (node (lf 1466419) (lf 819740899189112860) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 9150548933142830039098) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 134148203995172) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 113260637044808) (lf 1098976173398310948) (lf 14698111123)) (node (lf 16711622825) (lf 837761894768394280) (lf 16711622825) (lf 16711622825)) (node (lf 68725718491165) (lf 117656066375752) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326217) (lf 1044936275599810616) (lf 3326217) (lf 3326217))) (node (node (lf 1319069) (lf 819747494782369808) (lf 9002920932959310135346) (lf 1319069)) (node (lf 6778691661) (lf 94563637723180) (lf 6778691661) (lf 6778691661)) (node (lf 9076870068535266164902) (lf 105012488036360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260747) (lf 6272523563778688778248) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205152082650513412) (lf 107214597963792) (lf 990868890009763852) (lf 9740205152082650513412)) (node (lf 33538124898341) (lf 119852807913488) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523156041) (lf 9150666020136072118318) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566549) (lf 828743701672427540) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 981891932828155950) (lf 8560090972305744085012) (lf 14161191059)) (node (lf 4094058517) (lf 1008892084880998428) (lf 4094058517) (lf 4094058517)) (node (lf 135804116164807) (lf 123151745384512) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 860285396771553322) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 13086916684) (lf 936859778536783908) (lf 121506572230805)) (node (lf 138001260109995) (lf 92364614467624) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 119852807913548) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 1004413780866187334) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 94563637493776) (lf 8560181064089500958776) (lf 88859811084653856798556166)) (node (lf 127007486173319) (lf 8043708252224643252268) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355080093864) (lf 1004384089891045384) (lf 136355080093864) (lf 136355080093864)) (node (lf 3359063) (lf 747672307484622856) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 8560090965708674318344) (lf 1204359)) (node (lf 2751782921) (lf 1008906378532012048) (lf 8117477222917199183932) (lf 2751782921)) (node (lf 58829979639883) (lf 819750798014988334) (lf 58829979639883) (lf 58829979639883)) (node (lf 1966252) (lf 1098983321566609416) (lf 1966252) (lf 1966252))) (node (node (lf 7453250302387237781643) (lf 131954482479120) (lf 8560117989505461846028) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 6715371533333206204444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 101553310987325458780586000) (lf 1116992771199696950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 1098959680724262932) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 102265520750650) (lf 8560181044298291658772) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 6420241649148895789096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 1080987063388209216) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 909824987639660594) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 13087244372) (lf 7674755353052736733222) (lf 270359)) (node (lf 68723839311917) (lf 981877086065737768) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 1008919572671791182) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 1098989372571549770) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3375481) (lf 7748524298456525225992) (lf 106501)) (node (lf 128105521160359) (lf 123151745286160) (lf 8560235114981610897478) (lf 128105521160359)) (node (lf 5167996941) (lf 963865983540854830) (lf 5167996941) (lf 5167996941)) (node (lf 13577380161132323209296) (lf 1004403881369075724) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 94568470126730) (lf 783718705078321192) (lf 9002920912068589207564) (lf 94568470126730)) (node (lf 3020234769) (lf 8264916049926136627228) (lf 3020234769) (lf 3020234769)) (node (lf 12470512453668972421138) (lf 1080966172667084858) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 136905775456441) (lf 111057050353700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1515681) (lf 117660831105088) (lf 1044926379994693668) (lf 1515681)) (node (lf 3825655849) (lf 8264925063722461151272) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605901) (lf 1008919572671742024) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018081) (lf 1004411580903374904) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 774704900767711248) (lf 7674737340853250474026) (lf 1826971)) (node (lf 516143) (lf 8855256905078282829868) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 131949717749844) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 1098993765584724050) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 7453151215494289850380) (lf 11208302727)) (node (lf 129205167038635) (lf 119852807847952) (lf 9003002014245277368400) (lf 129205167038635)) (node (lf 114912858267791) (lf 1008901980485746734) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 105013292859412) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957261) (lf 107213927120940) (lf 1044916484390027284) (lf 5435957261)) (node (lf 133602945163411) (lf 837755298235498524) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852499029) (lf 113254932742208) (lf 7852499029) (lf 7852499029)) (node (lf 16846250203) (lf 1004400584578973734) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 117660831105096) (lf 990893079265738788) (lf 8043618171440365453450)) (node (lf 33539064487963) (lf 837761897989619752) (lf 33539064487963) (lf 33539064487963)) (node (lf 123160135155868) (lf 1117015860944044104) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326221) (lf 909830485197799484) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 92364077334544) (lf 9002956961756329164850) (lf 319523)) (node (lf 1459221259950292996) (lf 1116987273641525292) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 62129453998121) (lf 105014769737770) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 7453115184498247565320) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11342520453) (lf 13086752784) (lf 7674593209172499939340) (lf 11342520453)) (node (lf 4094009357) (lf 8322187280) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412361) (lf 837769591349788726) (lf 53331750412361) (lf 53331750412361)) (node (lf 16645005554) (lf 891794096455729172) (lf 16645005554) (lf 16645005554))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 7453313349478921994260) (lf 14161240211)) (node (lf 7852154901) (lf 963856087936237596) (lf 7852154901) (lf 7852154901)) (node (lf 2040023) (lf 1008919572671742016) (lf 2040023) (lf 2040023)) (node (lf 1007727) (lf 909820589593149482) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 123156241842252) (lf 1044949469739221028) (lf 88521223348365)) (node (lf 9224227824150620029098) (lf 1080956277062434856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600452128) (lf 8322187340) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162407) (lf 990900776048754758) (lf 3162407) (lf 3162407))) (node (node (lf 127005338443943) (lf 819750793317302288) (lf 8560199078488010473528) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 1008900880974118956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 860285394489851912) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 846751500763168776) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3178845) (lf 1098953083654012936) (lf 90117)) (node (lf 6715398561535624495238) (lf 95663149137936) (lf 8117513249515194957880) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 8265123224305089069100) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925291) (lf 846751503112175624) (lf 1925291) (lf 1925291))) (node (node (lf 5033385995) (lf 113260637044752) (lf 7674611223571009454092) (lf 5033385995)) (node (lf 12684992653) (lf 117656066375696) (lf 12684992653) (lf 12684992653)) (node (lf 53331750395977) (lf 981884780365217846) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 936853735786283028) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 927848737836482614) (lf 9002839851673342902292) (lf 10182981046450943836164)) (node (lf 7852204069) (lf 7896134290838605381660) (lf 7852204069) (lf 7852204069)) (node (lf 67626206978123) (lf 123151745450048) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 990885382885965866) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 963883583041880142) (lf 1099005860212703268) (lf 103914386137229)) (node (lf 4362575931) (lf 1008898681950797864) (lf 4362575931) (lf 4362575931)) (node (lf 17248821469) (lf 117656066375756) (lf 17248821469) (lf 17248821469)) (node (lf 3326251) (lf 1099000917913403462) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3211625) (lf 7674674271766769500168) (lf 1597579)) (node (lf 3825541157) (lf 102259682131984) (lf 9002956967253887303740) (lf 3825541157)) (node (lf 12175328519692063694858) (lf 95662343979054) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194343) (lf 105012755988492) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217805837) (lf 878301993364799516) (lf 8560136003903971360780) (lf 42334217805837)) (node (lf 3154485289) (lf 9150341751067296202780) (lf 3154485289) (lf 3154485289)) (node (lf 16107839694) (lf 8265123229802647207990) (lf 16107839694) (lf 16107839694)) (node (lf 70926621122665) (lf 105015306240036) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237141) (lf 1008913531397734458) (lf 8117504222524730900500) (lf 1237141)) (node (lf 101717107859607) (lf 774711499985092648) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 136347764326464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 990889780932476978) (lf 8658067577) (lf 8658067577))) (node (node (lf 778263) (lf 117660831416406) (lf 6936804527508742930474) (lf 778263)) (node (lf 68723570745373) (lf 1080956277868068904) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 963883578277150798) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 990906273606893648) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 8117504215927661133832) (lf 10000343173)) (node (lf 127554691580040) (lf 113254932742160) (lf 7748569370736682729546) (lf 127554691580040)) (node (lf 12249052440094493458444) (lf 927837185985052718) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175145169) (lf 1004413776973873164) (lf 16175145169) (lf 16175145169))) (node (node (lf 5301739535) (lf 107213658587176) (lf 8117513225325939146764) (lf 5301739535)) (node (lf 4362412049) (lf 783712102170083356) (lf 4362412049) (lf 4362412049)) (node (lf 1089990970954113218) (lf 1116994970222952506) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114361) (lf 122609640030244) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107144219) (lf 131954482479168) (lf 936842186350477348) (lf 6107144219)) (node (lf 4362543145) (lf 819747495990444072) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767837) (lf 131948912214088) (lf 53332555767837) (lf 53332555767837)) (node (lf 3227907) (lf 936849883938816056) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 85767007469584) (lf 7674674294856513683506) (lf 8191210140627507527822)) (node (lf 4362543137) (lf 94563100786732) (lf 4362543137) (lf 4362543137)) (node (lf 15638257863) (lf 1008923972597448790) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 1098999263142862940) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 117660831105059) (lf 765688905285795852) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 113255335444496) (lf 9003056064037875679324) (lf 8633859947400709554314)) (node (lf 131405532684431) (lf 8855401021365870575662) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 1004393986301149204) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 107214061240366) (lf 6936741465019331723284) (lf 5570207763)) (node (lf 1089973376418857106) (lf 85767544635420) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248672278) (lf 131948912115776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619420) (lf 936839988334166054) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51131384569869) (lf 136350381572168) (lf 936852081955274788) (lf 51131384569869)) (node (lf 94905178124557991190806554) (lf 981877083783823400) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 113255335444556) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 990895278490615868) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 1116985074618007568) (lf 7674692312553558081592) (lf 1466531)) (node (lf 47834057990151) (lf 981879282807177260) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751456828358694338600) (lf 120959097626716) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178833) (lf 6789068426640514777096) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 9518673074317735018500) (lf 3318163) (lf 8560036922513145774088) (lf 9518673074317735018500)) (node (lf 8486322024707295297670) (lf 1116988373152940048) (lf 9003002001051137835064) (lf 8486322024707295297670)) (node (lf 5436416009) (lf 819750793988456494) (lf 5436416009) (lf 5436416009)) (node (lf 16846250155) (lf 936823495659749384) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 117658683621392) (lf 8117369110137863028748) (lf 11476770955)) (node (lf 7449468971) (lf 1117015860944044048) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 100063880151094) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130803) (lf 1004418175557320724) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 7748479269057321205780) (lf 1237015)) (node (lf 7852236821) (lf 85770229153820) (lf 7852236821) (lf 7852236821)) (node (lf 121510733439179) (lf 1008923970718318656) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 1098971775352168490) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 113262784905294) (lf 6936804525309719674918) (lf 6936696433977169445004)) (node (lf 4094124061) (lf 927833887852838952) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005126304) (lf 1117015860944044108) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244337) (lf 945866978798223434) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3408241) (lf 9002839845076273135624) (lf 1089541)) (node (lf 57728185999397) (lf 102262903357456) (lf 7674755370644922777670) (lf 57728185999397)) (node (lf 981897982089117834) (lf 963865983540789294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 1004393985764278284) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136196747268) (lf 107212853313564) (lf 8117459182130410602508) (lf 81000834017453136196747268)) (node (lf 4362461225) (lf 6862963500321660567580) (lf 4362461225) (lf 4362461225)) (node (lf 1728595) (lf 1008908577555349562) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 122607894986788) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805747849) (lf 10939334720) (lf 9002956945263654748180) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 774711503206318120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 119852807848008) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 1044957721042681906) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 119859854671962) (lf 9002839863767970807850) (lf 1319063)) (node (lf 12685099164) (lf 783720898263105580) (lf 12685099164) (lf 12685099164)) (node (lf 7852597349) (lf 1008923970718318676) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 1098992671106433104) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 9002956938666584981512) (lf 2617319431)) (node (lf 1400875) (lf 123151745351696) (lf 8117513259410799607882) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 1116988373153185838) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 990868890211549196) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 963877533915988008) (lf 801722100888141844) (lf 11745222791)) (node (lf 11216124835161132335144) (lf 9150368772665060474908) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8929206034056095482002) (lf 1116994970223018042) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 127556167467044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 13087244352) (lf 891810587452260388) (lf 12550643867)) (node (lf 12416639145) (lf 9150404808059149271080) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556749) (lf 1008923970718318664) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211529) (lf 990893079467360312) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 85770228695056) (lf 7453376416366379712562) (lf 4362346513)) (node (lf 1663171) (lf 1116987273641459756) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 9150593986731289870426) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 5460866824533992112136) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926016521) (lf 94568939094032) (lf 891789696731217932) (lf 40134926016521)) (node (lf 3020251173) (lf 1117005965339246608) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 8855446057362144362542) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 801722103908155412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 95668451049518) (lf 7305712375291212873748) (lf 10134659219)) (node (lf 3825623061) (lf 85770228989980) (lf 3825623061) (lf 3825623061)) (node (lf 14430134423) (lf 5637767232) (lf 14430134423) (lf 14430134423)) (node (lf 14020088513050675216444) (lf 1098983323579875366) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85837127663781805736230924) (lf 113260637044812) (lf 936857579513495588) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 92367298756648) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 1117005965339246668) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 1098983325056270396) (lf 3490079) (lf 3490079))) (node (node (lf 56628540203047) (lf 94562295316496) (lf 7674737348549831868472) (lf 56628540203047)) (node (lf 12027736550504854511622) (lf 94566322110508) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136905372803241) (lf 1004379691844468744) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195219) (lf 7748299118475156291592) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8560054936911655288840) (lf 1335429)) (node (lf 22542605918217) (lf 100060658843664) (lf 8560181066288524214332) (lf 22542605918217)) (node (lf 1663051) (lf 8264961095818015064110) (lf 1663051) (lf 1663051)) (node (lf 16108044460) (lf 990866691188293640) (lf 16108044460) (lf 16108044460))) (node (node (lf 11476885643) (lf 123156241842192) (lf 7453313345080875483148) (lf 11476885643)) (node (lf 131403384971431) (lf 136347764326416) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 1116992771199664182) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880279) (lf 1044916484390510612) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 102265520652346) (lf 7674737328758622568468) (lf 1499287)) (node (lf 93694038668630720082395158) (lf 981870488995971100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 1008926169741606976) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 1004406082942500914) (lf 2056383) (lf 2056383))) (node (node (lf 8117414155484147122316) (lf 123158389325908) (lf 8560118003799113007142) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 1116985074618368040) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 136347764326476) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 1004423676739420234) (lf 3506487) (lf 3506487)))) (node (node (node (lf 73733) (lf 3506545) (lf 8560136001704948105224) (lf 73733)) (node (lf 7046766601) (lf 5637668880) (lf 8560226107782356140102) (lf 7046766601)) (node (lf 5436448843) (lf 95665833639982) (lf 5436448843) (lf 5436448843)) (node (lf 8855513644349823500462) (lf 1004400582834143244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774704907278172292) (lf 1116982328255512604) (lf 7748542315054057996300) (lf 774704907278172292)) (node (lf 7583834159) (lf 774704903452196892) (lf 7583834159) (lf 7583834159)) (node (lf 12470512453668972429395) (lf 102259682246714) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 136905775554793) (lf 108858027065380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1515669) (lf 113262784528448) (lf 828753594659684388) (lf 1515669)) (node (lf 9076653868811560468630) (lf 783718699239850024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 8322121800) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 860290895269298232) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 123158389555296) (lf 8117414162626811232298) (lf 1269911)) (node (lf 532543) (lf 819749694476828716) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1080987063388209236) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 1044950569250971730) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79187223900077411688054791) (lf 3506557) (lf 666609713080860684) (lf 79187223900077411688054791)) (node (lf 96218878664843) (lf 113254932774928) (lf 8117513262709334491216) (lf 96218878664843)) (node (lf 131405666967755) (lf 9150512897748741242926) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 1098983321835044876) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973577) (lf 107213659013160) (lf 936830091722522644) (lf 1140973577)) (node (lf 3959873587) (lf 9150404801462079504412) (lf 3959873587) (lf 3959873587)) (node (lf 7852433491) (lf 981886981670387770) (lf 7852433491) (lf 7852433491)) (node (lf 8255135803) (lf 134155384815652) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 113262784528456) (lf 846777889042399268) (lf 12550627467)) (node (lf 136351858475176) (lf 837761895305265192) (lf 136351858475176) (lf 136351858475176)) (node (lf 105180088500219139439820828) (lf 1008926169741606984) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3178765) (lf 1098983324787834936) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 837761893560287248) (lf 8117504239017405317170) (lf 15100813469)) (node (lf 5704884229) (lf 981879282807144492) (lf 5704884229) (lf 5704884229)) (node (lf 1908841) (lf 105012756471820) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 6789032397843495747592) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205152083120300038) (lf 102265520603152) (lf 1044912086343516172) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 123151745450000) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 1080959576402952238) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434676557187077582389332) (lf 860290892853379092) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 1008901984982138926) (lf 9002812830075578630164) (lf 12013723795)) (node (lf 7852236851) (lf 1080949679992668188) (lf 7852236851) (lf 7852236851)) (node (lf 9076798001593970114710) (lf 131948912148544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 860288695306485802) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186381) (lf 117658683621452) (lf 990902974870536228) (lf 103914386186381)) (node (lf 138001260109979) (lf 963862685005971496) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 123151745450060) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 936857580520210502) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 1008900880973791248) (lf 9002902921859335503928) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 8265069181109560524844) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549880488) (lf 105012487553032) (lf 136355549880488) (lf 136355549880488)) (node (lf 3408215) (lf 765686706262540296) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 9002812823478508863496) (lf 1335431)) (node (lf 7046766631) (lf 1080963973643681808) (lf 9002920938456868274236) (lf 7046766631)) (node (lf 12175328519692063703115) (lf 837765192497971246) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1957999) (lf 1098953083654496264) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 136350381572112) (lf 9002839847275296391180) (lf 1155085)) (node (lf 1071961176664260774) (lf 756690503600504860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 101553901350691461298454544) (lf 100063880249398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 1099000914557960212) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 107214866579514) (lf 9002902902068126203924) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 6715389554328785485864) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003407855771) (lf 1117015860944044096) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 1004413779524010034) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 981902379597906006) (lf 9002956955159259398182) (lf 778273)) (node (lf 68723839311901) (lf 8855446054063609479208) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 1080977167783460942) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 1098989367538212938) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 8117459179931387346952) (lf 2483200005)) (node (lf 128104447402121) (lf 131948912050192) (lf 9002956972751445442630) (lf 128104447402121)) (node (lf 51132458688525) (lf 1008901980485648430) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194345) (lf 846753702135431180) (lf 16175194345) (lf 16175194345))) (node (node (lf 774704907278172292) (lf 878297596123529256) (lf 7748569336651822268428) (lf 774704907278172292)) (node (lf 7583670313) (lf 8855211860285916020764) (lf 7583670313) (lf 7583670313)) (node (lf 133605361377491) (lf 1116994970222919738) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130745) (lf 122609103093796) (lf 16712130745) (lf 16712130745))) (node (node (lf 1515657) (lf 119857706909760) (lf 828755793682972708) (lf 1515657)) (node (lf 8120639543) (lf 8855220874082240544808) (lf 8120639543) (lf 8120639543)) (node (lf 51133398229021) (lf 1080977167783411784) (lf 51133398229021) (lf 51133398229021)) (node (lf 17248952545) (lf 909832140437930040) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 783712100156669968) (lf 8560181056392919564330) (lf 1237135)) (node (lf 1564859) (lf 9150404810258172526636) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 136347764326484) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 1099000918718709842) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 7674512144379207122956) (lf 13355786375)) (node (lf 102816082649227) (lf 123151745384464) (lf 9003056057440805912656) (lf 102816082649227)) (node (lf 131405666967695) (lf 1080959575597416494) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 81370236092436) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 878301994572759086) (lf 1098959680723779604) (lf 5435957257)) (node (lf 133603213598867) (lf 8264979100320919928860) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820693) (lf 5637734464) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 860288695038050342) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 119859854393416) (lf 1044936275599491108) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 92363809095720) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123160135155868) (lf 123153624596552) (lf 123160135155868) (lf 123160135155868)) (node (lf 3457297) (lf 1004413780195098684) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 92364614205456) (lf 9003001997752602951730) (lf 352291)) (node (lf 1459221260487163908) (lf 94566322077740) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 66527500509225) (lf 105015306608690) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408207) (lf 7674476113383164837896) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92368171745412) (lf 10939334672) (lf 8560036924712169029644) (lf 92368171745412)) (node (lf 33538124849165) (lf 981902372551442448) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434569) (lf 100060390490166) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007282) (lf 1004411578487455764) (lf 2007282) (lf 2007282))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 7674674278363839266836) (lf 14161436819)) (node (lf 4094107685) (lf 981870486714155036) (lf 4094107685) (lf 4094107685)) (node (lf 2040033) (lf 1117005965339246656) (lf 2040033) (lf 2040033)) (node (lf 1007711) (lf 1004413778987139114) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682645) (lf 123158389325900) (lf 1098992666072973348) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 1116985074618269736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 981902372551442508) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211559) (lf 1004423676470984774) (lf 3211559) (lf 3211559))) (node (node (lf 100616656707719) (lf 837765192095219728) (lf 7748569360841078079544) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 1080958476085788716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355992209000575352874) (lf 801715506838388744) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3539287) (lf 891787497707962376) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 6789149491433807593480) (lf 155653)) (node (lf 8486322024707362447522) (lf 963865983540641808) (lf 8560235107285029503032) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 8855446056262632734764) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 891787499385962504) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 113262784528400) (lf 8560054939110678544396) (lf 5033517067)) (node (lf 103365704237196) (lf 1008926169741606928) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843418185) (lf 1008906378532094006) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 936830092729516052) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 107214598209590) (lf 7305757411287486660628) (lf 10537312403)) (node (lf 7852204053) (lf 981870486714220572) (lf 7852204053) (lf 7852204053)) (node (lf 67626072694859) (lf 131948912214080) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 1004423674591936554) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 981897981551394894) (lf 6789203551122010554406) (lf 121506572181645)) (node (lf 35738222026781) (lf 1080956277062467624) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304993) (lf 1008926169741606988) (lf 15101304993) (lf 15101304993)) (node (lf 3359023) (lf 936859785985917002) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3309929) (lf 7748461248061741924360) (lf 1335443)) (node (lf 2751766537) (lf 102260219002896) (lf 8560280145480326545468) (lf 2751766537)) (node (lf 129207314800843) (lf 95662612414510) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 76972189581324) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 89620667170844) (lf 9002857861673805905932) (lf 80999653353768227677749252)) (node (lf 4362461229) (lf 756690507627036700) (lf 4362461229) (lf 4362461229)) (node (lf 131956429430990) (lf 102259413745722) (lf 131956429430990) (lf 131956429430990)) (node (lf 66528306077753) (lf 122607492284452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416376969) (lf 1080971125435793466) (lf 8560226080294565445652) (lf 12416376969)) (node (lf 135802102669479) (lf 774711500521963560) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 113254932774984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 1004423675128807474) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 1008926174237950042) (lf 7674674290458467172394) (lf 778255)) (node (lf 103916399599773) (lf 1116985074887098408) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990851) (lf 9150566958536455831630) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 1004423677142073424) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 8560226073697495678984) (lf 10000375941)) (node (lf 1044936279962468488) (lf 5637734416) (lf 8117504252211544850506) (lf 1044936279962468488)) (node (lf 1695823) (lf 95663149383726) (lf 1695823) (lf 1695823)) (node (lf 17248952529) (lf 936825694683004940) (lf 17248952529) (lf 17248952529))) (node (node (lf 5301985295) (lf 107213658619944) (lf 9002956940865608237068) (lf 5301985295)) (node (lf 7583834153) (lf 7600842270470639566876) (lf 7583834153) (lf 7583834153)) (node (lf 981902380672499858) (lf 102262903504954) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018089) (lf 120959097602084) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 136350381572160) (lf 1044928579017981988) (lf 6107389979)) (node (lf 8120705081) (lf 819747496258879528) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057741) (lf 136347495596104) (lf 68725987057741) (lf 68725987057741)) (node (lf 3285391) (lf 945857083193573432) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 85767544340496) (lf 9002839868166017318962) (lf 2214830097)) (node (lf 8657575993) (lf 94563637657644) (lf 8657575993) (lf 8657575993)) (node (lf 15638257831) (lf 9150666042126304673878) (lf 15638257831) (lf 15638257831)) (node (lf 3375433) (lf 1099005865245966440) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 89620666875920) (lf 801717702841630732) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 963883575726948368) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 9150548926545760272430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 860280997248581652) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 95668450983982) (lf 9002776801278559600660) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 1008892084880932892) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 136347495497792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619388) (lf 1004418176765280294) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736280084) (lf 136352529055816) (lf 990895278289027108) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 1008898681950699560) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 963883575726948428) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 1004423675799896124) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 92367298560016) (lf 8117414170323392626744) (lf 88255274378863047984037892)) (node (lf 12027736550504854519879) (lf 1008900880974053420) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803303) (lf 127556167467103) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211601) (lf 6936642379230459625480) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 6936741458422261956616) (lf 1106053)) (node (lf 1384489) (lf 95665833492496) (lf 9003056044246666379320) (lf 1384489)) (node (lf 7047028745) (lf 819750794793762862) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 1004417075240370184) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 117660831105040) (lf 9002812825677532119052) (lf 13624254603)) (node (lf 7449468967) (lf 123153624596496) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418129) (lf 100060658991158) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130791) (lf 990873288258060308) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 8117414150532183326740) (lf 5838921751)) (node (lf 7852040213) (lf 8043744272225569259548) (lf 7852040213) (lf 7852040213)) (node (lf 138003542139091) (lf 1080981565829988416) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 860288695843356722) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 117660831105108) (lf 7305739406784581795878) (lf 8117288054694580748428)) (node (lf 8389107771) (lf 927833890537193512) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 123153624596556) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 1004418179181199434) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3441009) (lf 7305757404690416893960) (lf 872488965)) (node (lf 57727112224777) (lf 4832362512) (lf 8117477228414757322822) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 1008901980485582894) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 860280996711710732) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 107212853379100) (lf 8560181039900245147660) (lf 81000834017453136398098436)) (node (lf 3154452497) (lf 774704902110019612) (lf 3154452497) (lf 3154452497)) (node (lf 50033618231379) (lf 1080966172667019322) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872496543863466164280) (lf 105015977410596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319061) (lf 13086818368) (lf 8560280123490093989908) (lf 1319061)) (node (lf 9076653869361651925158) (lf 6862972514117985091624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 123151745384520) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 1098983324385181746) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 1080987066810892384) (lf 7305757423382114566186) (lf 1319055)) (node (lf 103916332482716) (lf 783720898799976492) (lf 103916332482716) (lf 103916332482716)) (node (lf 860261) (lf 1080981565829988436) (lf 860261) (lf 860261)) (node (lf 3547567) (lf 1098992666073096272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 8560280116893024223240) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 131948912115728) (lf 9002956974950468698186) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 95665833738286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913395) (lf 1004423672578670604) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706439) (lf 981891932425502760) (lf 828743699055018004) (lf 13892706439)) (node (lf 11216124825265393434640) (lf 783712105391308828) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 6241820755) (lf 102262903570490) (lf 6241820755) (lf 6241820755)) (node (lf 2056315) (lf 127550328922148) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 10939367496) (lf 936846584397053988) (lf 14698127515)) (node (lf 136901614297257) (lf 837761893963087912) (lf 136901614297257) (lf 136901614297257)) (node (lf 51132995575837) (lf 1080981565829988424) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227913) (lf 1004423675531460664) (lf 3227913) (lf 3227913))) (node (node (lf 6509830161) (lf 774711497837576208) (lf 7674737345251296985138) (lf 6509830161)) (node (lf 1728707) (lf 94566322012204) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1008926171620704346) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 630578717038575624) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740061023700435124228) (lf 107214061027344) (lf 909804095509135372) (lf 9740061023700435124228)) (node (lf 4094009387) (lf 113258019799056) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 9150593962542034059310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 1004400583371014164) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 107214061338670) (lf 7674647256766074994708) (lf 10403094675)) (node (lf 7852204083) (lf 85767007830044) (lf 7852204083) (lf 7852204083)) (node (lf 16577650887) (lf 117653516156992) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025498824769596) (lf 1098969576328912934) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86322065875085) (lf 113262784528460) (lf 1044943972181000228) (lf 86322065875085)) (node (lf 138001394393243) (lf 92364077596712) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 113258019799116) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 1098981670956818492) (lf 3522847) (lf 3522847))) (node (node (lf 88858040197222780681601030) (lf 94562832187408) (lf 7748524324844804292664) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 927836086876094508) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549880550) (lf 860268901815189512) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227987) (lf 8559955857719852957704) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 6789203534629336137736) (lf 1597573)) (node (lf 57727112241189) (lf 100061195714576) (lf 9002902924058358759484) (lf 57727112241189)) (node (lf 50033081294923) (lf 8855256906177794457646) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108044460) (lf 1004423672310235144) (lf 16108044460) (lf 16108044460))) (node (node (lf 13624369291) (lf 123158389325840) (lf 7674674273965792755724) (lf 13624369291)) (node (lf 131403384971407) (lf 6346436651858344083484) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 1008906378532192310) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 1044957719029415956) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 107214866481210) (lf 7748524305053594992660) (lf 1761431)) (node (lf 93696104730989123407855654) (lf 1008892086760243228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139035) (lf 1117012562409111616) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023663) (lf 891817741525762098) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615890572) (lf 131954482479188) (lf 9002839861568947552294) (lf 8117414157133615890572)) (node (lf 8389140541) (lf 92367298920488) (lf 8389140541) (lf 8389140541)) (node (lf 13060808272824844976162) (lf 963883575726997582) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3522871) (lf 1044946171204460618) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 9002857859474782650376) (lf 1409392645)) (node (lf 57728185999369) (lf 117653516058640) (lf 9002947965552190685254) (lf 57728185999369)) (node (lf 44535388921869) (lf 95662612480046) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 860288693293219852) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 107212853706780) (lf 8117477196528920117260) (lf 85771370446980)) (node (lf 7583686673) (lf 7895981168451274506268) (lf 7583686673) (lf 7583686673)) (node (lf 12470404365078758055954) (lf 102260219117626) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712130805) (lf 122608834625572) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416458889) (lf 13086916672) (lf 846767993437601828) (lf 12416458889)) (node (lf 1515577) (lf 783718699776720936) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 113255335444552) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657838145) (lf 891817741928415288) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 136352529088632) (lf 8560136020396645777450) (lf 1269903)) (node (lf 516155) (lf 819749695013699628) (lf 516155) (lf 516155)) (node (lf 827429) (lf 123153624596564) (lf 827429) (lf 827429)) (node (lf 3260741) (lf 1044957723190165586) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 6789068428839538032652) (lf 9597689991)) (node (lf 129204361732267) (lf 5637767184) (lf 9002956978249003581520) (lf 129204361732267)) (node (lf 114912858300559) (lf 927837189072076846) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 1098955282677751820) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957193) (lf 94568939257900) (lf 945837291111481364) (lf 1140957193)) (node (lf 102816619585683) (lf 837755296893321244) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 1008908579434659898) (lf 5704933397) (lf 5704933397)) (node (lf 16846315739) (lf 860285396503117862) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 10939433032) (lf 891813885987192868) (lf 14698111115)) (node (lf 1531963) (lf 8264979106917989695528) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 1080983764853276744) (lf 123709890977949) (lf 123709890977949)) (node (lf 3244301) (lf 891816086688284732) (lf 3244301) (lf 3244301))) (node (node (lf 1843361) (lf 92363272028176) (lf 8560226096787239862322) (lf 1843361)) (node (lf 1459221260487196744) (lf 1008900880974020652) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 66528037642313) (lf 122605479125012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342667) (lf 6936606350433440595976) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152083120300036) (lf 107214866432016) (lf 1098955282677268492) (lf 9740205152083120300036)) (node (lf 4094009381) (lf 131948912214032) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434573) (lf 1116988373421981742) (lf 62127843434573) (lf 62127843434573)) (node (lf 16645005554) (lf 846758100181942292) (lf 16645005554) (lf 16645005554))) (node (node (lf 14161207443) (lf 1008913530592428078) (lf 6936804515414115024916) (lf 14161207443)) (node (lf 3422855189) (lf 85770229055516) (lf 3422855189) (lf 3422855189)) (node (lf 16711950551) (lf 136347495530560) (lf 16711950551) (lf 16711950551)) (node (lf 1056863) (lf 860290894329774122) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 117660831105100) (lf 1044946171204288548) (lf 121506572230797)) (node (lf 138001260044443) (lf 981877083783888936) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843297) (lf 131948912214092) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 1004417079401119814) (lf 3309861) (lf 3309861))) (node (node (lf 100617059377319) (lf 1080958476085461008) (lf 7674755362948341383224) (lf 100617059377319)) (node (lf 963883583311200390) (lf 9150512896649229615148) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 74773166325768) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 801715503818375176) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 6936804508817045258248) (lf 1597575)) (node (lf 31338833174537) (lf 1116992771199516688) (lf 8117504244514963456060) (lf 31338833174537)) (node (lf 12175256455500821782538) (lf 8264979110216524578862) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584211023) (lf 860268902083624972) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 136352529055760) (lf 7453331359479384997900) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 756690504137375772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353743) (lf 1008906378532257846) (lf 132506252353743) (lf 132506252353743)) (node (lf 9150697582724241866934) (lf 105014500835364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 927848738104918074) (lf 7748542319452104507412) (lf 14429642887)) (node (lf 101717107957927) (lf 6862963506918730334248) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 123153624596544) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 936853737799548978) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 1008923975214694486) (lf 6789203553321033809962) (lf 221207)) (node (lf 4094009373) (lf 9150593959243499175976) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 1117005965339295822) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 945870277333106768) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3424633) (lf 8560181037701221892104) (lf 172037)) (node (lf 128105521160329) (lf 136347495432208) (lf 8560280150977884684358) (lf 128105521160329)) (node (lf 6241787981) (lf 1080959575597318190) (lf 6241787981) (lf 6241787981)) (node (lf 16175194321) (lf 891789698409218060) (lf 16175194321) (lf 16175194321))) (node (node (lf 94568470126724) (lf 878301994170105896) (lf 8117504218126684389388) (lf 94568470126724)) (node (lf 4362444817) (lf 9150359765465805717532) (lf 4362444817) (lf 4362444817)) (node (lf 120410953375891) (lf 102262903472186) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283625) (lf 114362027737124) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828750302433935496) (lf 119859854393408) (lf 846770192460890148) (lf 828750302433935496)) (node (lf 35737953558569) (lf 9150368779262130241576) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 117653516222536) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 909828286174543928) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 837755296490422288) (lf 9003001993354556440618) (lf 1564823)) (node (lf 1564855) (lf 837764092986343468) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 8265123247394833252438) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 1044956066809110620) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 7748299120674179547148) (lf 11208351879)) (node (lf 129205167055019) (lf 131948912148496) (lf 8560280157574954451026) (lf 129205167055019)) (node (lf 131405532717255) (lf 1116988373153251374) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 122605478903828) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 878304193596047406) (lf 6936723450620822208532) (lf 82209907356971112272592904)) (node (lf 837769598262853778) (lf 837755300919853084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 117653516124224) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 1004403883113906214) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 123156241842248) (lf 1098979471933243428) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 92364077531176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160135155868) (lf 1117024657037197384) (lf 123160135155868) (lf 123160135155868)) (node (lf 3490065) (lf 936852082962071612) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 981877083783626768) (lf 9003056040948131495986) (lf 417827)) (node (lf 1459221260487196676) (lf 927836086473424940) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 108807751488355205487820872) (lf 105015709261880) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440975) (lf 8559919828922833928200) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1138699) (lf 13086818320) (lf 6789167508031340363788) (lf 1138699)) (node (lf 103915460059277) (lf 1008923970718318608) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523123217) (lf 100060658925622) (lf 44535523123217) (lf 44535523123217)) (node (lf 2031861) (lf 909832138022010900) (lf 2031861) (lf 2031861))) (node (node (lf 7748434236364146507923) (lf 107214061666350) (lf 7748461254658811691028) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 1008892084881031196) (lf 4094107669) (lf 4094107669)) (node (lf 16644833494) (lf 113258019799104) (lf 16644833494) (lf 16644833494)) (node (lf 974959) (lf 936853737262678058) (lf 974959) (lf 974959))) (node (node (lf 103914654638221) (lf 136352529055820) (lf 990907372917112868) (lf 103914654638221)) (node (lf 9224227824150619963546) (lf 92367298822184) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 1008923970718318668) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162411) (lf 1044943972181205062) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 95661806960656) (lf 8117504242315940200504) (lf 127005875314855)) (node (lf 5436416071) (lf 1116987273641623596) (lf 5436416071) (lf 5436416071)) (node (lf 1958123) (lf 860288693024784392) (lf 1958123) (lf 1958123)) (node (lf 3359067) (lf 936823494652755976) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3277149) (lf 7305658325498614562824) (lf 90119)) (node (lf 8486285992611741450374) (lf 1008901980485435408) (lf 9002956965054864048184) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1008900882853265452) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 909801897895477256) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 10939432976) (lf 6789203536828359393292) (lf 9597722763)) (node (lf 1433647) (lf 119855089664016) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 1080963973643763766) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147447) (lf 945860935041040404) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 963877534855512118) (lf 7453331363877431509012) (lf 10537312389)) (node (lf 4093943829) (lf 1008892084881096732) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357961242) (lf 136347495596096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 1044928579018416170) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 1008919579315667022) (lf 6936777503711955402790) (lf 121508719730837)) (node (lf 68723839311931) (lf 1116985074618302504) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821457) (lf 119855089664076) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 936859779543466058) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3391851) (lf 8117396129536604045320) (lf 1597587)) (node (lf 7046766629) (lf 1008908577555300368) (lf 9003002003250161090620) (lf 7046766629)) (node (lf 120410416439435) (lf 927837185984954414) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 122604942032908) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017446539126980612) (lf 89620667236380) (lf 7453376395475658784780) (lf 81000834017446539126980612)) (node (lf 3154485265) (lf 6420241642551826022428) (lf 3154485265) (lf 3154485265)) (node (lf 131956429430990) (lf 102259682181178) (lf 131956429430990) (lf 131956429430990)) (node (lf 13872528070710259515496) (lf 105015708942372) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1237129) (lf 107214866972730) (lf 9002947938064399990804) (lf 1237129)) (node (lf 100617327796375) (lf 8855211866882985787432) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 5637767240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 1044940128856637490) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 8117396148228301717546) (lf 86441664369572614215221262)) (node (lf 103916332482716) (lf 783720897457799212) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990819) (lf 981897976786665550) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 1044949469739343952) (lf 3440961) (lf 3440961)))) (node (node (node (lf 81373256810629) (lf 3187075) (lf 9002947931467330224136) (lf 81373256810629)) (node (lf 1044936279962468488) (lf 117653516124176) (lf 8560226109981379395658) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 1008901980485681198) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419314385) (lf 945832893937762316) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11745222795) (lf 927848736896958504) (lf 8560280119092047478796) (lf 11745222795)) (node (lf 7583637521) (lf 8264925057125391384604) (lf 7583637521) (lf 7583637521)) (node (lf 1089988771729391762) (lf 7896134307331279798330) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17249018041) (lf 120952655151140) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 136352529055808) (lf 828760191729549348) (lf 10537361555)) (node (lf 8120639529) (lf 819747496795750440) (lf 8120639529) (lf 8120639529)) (node (lf 53332555702301) (lf 8322187336) (lf 53332555702301) (lf 53332555702301)) (node (lf 3318163) (lf 1004418177973239864) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 1080949679992307728) (lf 7674692309255023198258) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 1008900880973955116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 1080981566635507798) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 1099005860212703327) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 92369915805712) (lf 828739301008506892) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 1008919572671741968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 963865986091106350) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 1004396185324437524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 107214061273134) (lf 6789203541226405904404) (lf 5570256915)) (node (lf 4094107699) (lf 1080949679992602652) (lf 4094107699) (lf 4094107699)) (node (lf 14430134471) (lf 8322089024) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 990883183862710310) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 10939760712) (lf 1044938474622779428) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 1080956277062369320) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1008919572671742028) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 1044940129527726140) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 783720896249823248) (lf 8560136028093227171896) (lf 1368103)) (node (lf 12027664488512367419398) (lf 1080958476085723180) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132506789404841) (lf 134153237332063) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244369) (lf 7305577260705321746440) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7305676339897124077576) (lf 1138821)) (node (lf 2751782949) (lf 100059853537296) (lf 7674737350748855124028) (lf 2751782949)) (node (lf 57729796874249) (lf 819750795330633774) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175161517) (lf 945830694914506760) (lf 16175161517) (lf 16175161517))) (node (node (lf 11476787339) (lf 119857706909712) (lf 6936804511016068513804) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1117024657037197328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 1008906378532159542) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 1004423673115541524) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 1116992774085738550) (lf 8560136008302017871892) (lf 1237139)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1117010363385823296) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 860290894866645042) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 119859854393428) (lf 7674674288259443916838) (lf 8117414157133615939732)) (node (lf 68723570860061) (lf 1008898681950863400) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 1117024657037197388) (lf 876645) (lf 876645)) (node (lf 3408183) (lf 990902981514461258) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 7674692286165279014920) (lf 1409359877)) (node (lf 3825541129) (lf 5100797968) (lf 9002920943954426413126) (lf 3825541129)) (node (lf 1053962173196812426) (lf 1080959575597252654) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 765688908842614796) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049483) (lf 981891931620196380) (lf 9002902897670079692812) (lf 95118293049483)) (node (lf 7583686697) (lf 774704902646890524) (lf 7583686697) (lf 7583686697)) (node (lf 63228026216531) (lf 1116994970222854202) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259417144) (lf 122608163455012) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416360585) (lf 13086851136) (lf 9003001981259928535060) (lf 12416360585)) (node (lf 9076653869361651925142) (lf 783718698434543656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 131948912148552) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 1098976173398679602) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 1080987068958376032) (lf 7453331375972059414570) (lf 1564833)) (node (lf 12684984476) (lf 8264925065921484406828) (lf 12684984476) (lf 12684984476)) (node (lf 7047258149) (lf 1008926169741606996) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 990907373118521426) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 9003001974662858768392) (lf 4764917767)) (node (lf 90068884532266470469812234) (lf 136347495497744) (lf 8560280153176907939914) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 927837186387722286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 1044912086343999500) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 1008913530189774888) (lf 846758097832935444) (lf 13892968591)) (node (lf 11216124835160998084624) (lf 819740898383806492) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 64327672045651) (lf 8265105217603160948794) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 134153237332004) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 13086851144) (lf 1044932977064558628) (lf 12550627475)) (node (lf 16711622839) (lf 837761894499958824) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 1117010363385823304) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 1044940129259290680) (lf 3293449) (lf 3293449))) (node (node (lf 6510092321) (lf 783718697226534928) (lf 9002902918560800620594) (lf 6510092321)) (node (lf 5704884297) (lf 94563100852268) (lf 5704884297) (lf 5704884297)) (node (lf 15503777959) (lf 1117024657305698416) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 6124949611188743929864) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605864921497911300) (lf 100066497314832) (lf 936825693676011532) (lf 79791760605864921497911300)) (node (lf 3020251149) (lf 117653516222480) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 1008901982364893230) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 860288693830090772) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 963877534318641198) (lf 7748434233061047418900) (lf 12013707411)) (node (lf 4094058533) (lf 85767544700956) (lf 4094058533) (lf 4094058533)) (node (lf 14430036119) (lf 119852807848000) (lf 14430036119) (lf 14430036119)) (node (lf 1056891) (lf 1099000915765919782) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 5637767203) (lf 1098987168514752548) (lf 103914386186389)) (node (lf 102816351084699) (lf 927833887450136616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 117653516222540) (lf 1827035) (lf 1827035)) (node (lf 3178789) (lf 909835982755938374) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553314) (lf 94563100622864) (lf 8117459206319666413624) (lf 88859811120685952419553314)) (node (lf 118211393151111) (lf 7896134299634698403884) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582760) (lf 666607518017028104) (lf 131957033582760) (lf 131957033582760)) (node (lf 3277139) (lf 9002677715489687502856) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 7674647250169005228040) (lf 1138823)) (node (lf 3825541159) (lf 963870381587218448) (lf 7674755365147364638780) (lf 3825541159)) (node (lf 58829979623499) (lf 9150404811357684154414) (lf 58829979623499) (lf 58829979623499)) (node (lf 1917100) (lf 1044909887320743944) (lf 1917100) (lf 1917100))) (node (node (lf 13624500363) (lf 131952334995472) (lf 8117396131735627300876) (lf 13624500363)) (node (lf 131403384938639) (lf 6420223628153316507676) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298487368) (lf 1080963973643862070) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577781975) (lf 1098983322371915796) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 107214866546746) (lf 8117459186528457113620) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 1080949680798302236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 119855089664064) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 1004411580500721714) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 136352529055828) (lf 9002857875967457067046) (lf 270363)) (node (lf 35738221912093) (lf 8265123222106065813544) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 981897974504915022) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 1044957722653294666) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 7674737322161552801800) (lf 2483134469)) (node (lf 101716168335497) (lf 119852807749648) (lf 8117513257211776352326) (lf 101716168335497)) (node (lf 6241755211) (lf 95663149350958) (lf 6241755211) (lf 6241755211)) (node (lf 7584161873) (lf 828739303625916428) (lf 7584161873) (lf 7584161873))) (node (node (lf 94567463469188) (lf 774711505823563816) (lf 8560199054298754662412) (lf 94567463469188)) (node (lf 4362444841) (lf 8043555121041219354652) (lf 4362444841) (lf 4362444841)) (node (lf 12470512453668838203410) (lf 1008908577555415098) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16712130793) (lf 111063492804644) (lf 16712130793) (lf 16712130793))) (node (node (lf 1319049) (lf 117658683621440) (lf 936839987327189028) (lf 1319049)) (node (lf 4362543159) (lf 8043564134837543878696) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 963883575726948424) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018097) (lf 891813887665029176) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 756690501989793808) (lf 9002857878166480322602) (lf 1564827)) (node (lf 516151) (lf 819749695282135084) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1117024657037197396) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1098993770618060882) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 6936642381429482881036) (lf 10134560903)) (node (lf 102815948431499) (lf 117653516156944) (lf 8560280156475442823248) (lf 102815948431499)) (node (lf 131405666967751) (lf 963865983540953134) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 1099000914021089292) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 94563100622883) (lf 990873288056274964) (lf 44531361882121)) (node (lf 133603213631667) (lf 837755297698627612) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 5100863552) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 801731999512805414) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 13086916680) (lf 936849882931986468) (lf 14698373275)) (node (lf 33539064487979) (lf 8855274917277769089064) (lf 33539064487979) (lf 33539064487979)) (node (lf 15034196186) (lf 1080987063388209224) (lf 15034196186) (lf 15034196186)) (node (lf 3293453) (lf 1004411581171810364) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 92363808899088) (lf 9002947954557074407474) (lf 303139)) (node (lf 1459212463857270788) (lf 1080958476085690412) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 66528037642281) (lf 105013293342740) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391821) (lf 7305541231908302716936) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11342520455) (lf 10939269136) (lf 6789149493632830849036) (lf 11342520455)) (node (lf 3020201997) (lf 136347495596048) (lf 3020201997) (lf 3020201997)) (node (lf 44535523155985) (lf 837769590544482358) (lf 44535523155985) (lf 44535523155985)) (node (lf 16645005554) (lf 1004406080929234964) (lf 16645005554) (lf 16645005554))) (node (node (lf 12013756563) (lf 1080971124630487086) (lf 7305739396888977145876) (lf 12013756563)) (node (lf 7852154917) (lf 85767544733724) (lf 7852154917) (lf 7852154917)) (node (lf 1843415) (lf 8322121792) (lf 1843415) (lf 1843415)) (node (lf 1007735) (lf 891817740988891178) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730843) (lf 119859854393420) (lf 990906273405468708) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 1008898681950765096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695248) (lf 136347495596108) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326245) (lf 945864779774967878) (lf 3326245) (lf 3326245))) (node (node (lf 96218610196615) (lf 1116987273641295888) (lf 8117477220718175928376) (lf 96218610196615)) (node (lf 1035941177349128326) (lf 927836089560449068) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960523) (lf 122604673597448) (lf 7449960523) (lf 7449960523)) (node (lf 3473751) (lf 828737101985251336) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 7305739390291907379208) (lf 1204363)) (node (lf 57728185999399) (lf 102258876825616) (lf 8560226102284798001212) (lf 57728185999399)) (node (lf 12175328513094859710474) (lf 9150422825756193669166) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7449731119) (lf 666609717040283660) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 10939760656) (lf 7674692288364302270476) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 756690504405811228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131956429430990) (lf 1116992771199762486) (lf 131956429430990) (lf 131956429430990)) (node (lf 2039929) (lf 122606686879780) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 107214866645050) (lf 9002920916466635718676) (lf 14429905047)) (node (lf 101717107957911) (lf 774711499179786280) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 1117024657037197376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 936846585403932722) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 1008923977362178134) (lf 6936777505910978658346) (lf 221199)) (node (lf 8389107757) (lf 1008898683830009896) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 8043744299713359953998) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 1004418179583852624) (lf 3522875) (lf 3522875)))) (node (node (node (lf 303109) (lf 3449251) (lf 9002902895471056437256) (lf 303109)) (node (lf 101166412513416) (lf 8322023440) (lf 9003002008747719229510) (lf 101166412513416)) (node (lf 5436448781) (lf 1116988373153153070) (lf 5436448781) (lf 5436448781)) (node (lf 132507192074449) (lf 1004411577950584844) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 878304193193394216) (lf 8560226075896518934540) (lf 1171471)) (node (lf 7583834157) (lf 774704906136551452) (lf 7583834157) (lf 7583834157)) (node (lf 133605092909203) (lf 963872580610654266) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018101) (lf 114355585286180) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 123156241842240) (lf 891806189405683748) (lf 1269787)) (node (lf 66524816023607) (lf 783718702461075496) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 119852807913544) (lf 53332555767885) (lf 53332555767885)) (node (lf 3187075) (lf 1004413779926663224) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 85766202163216) (lf 6936804531906789441586) (lf 1826967)) (node (lf 1564847) (lf 837764097012875308) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 8855446079352376918102) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 1044957723861254236) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 8117234002149041668108) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 136347495530512) (lf 9003002015344788996178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 95665833803822) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 860278798225293332) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 107214061174830) (lf 7748380189865518874644) (lf 1204243)) (node (lf 1089973376620322978) (lf 85766739329052) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433429) (lf 119852807815232) (lf 7852433429) (lf 7852433429)) (node (lf 1130536563082215610) (lf 1004406082137194534) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51129237020685) (lf 123158389325896) (lf 891816085010481188) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 927833887450071080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832844956) (lf 131949717749832) (lf 14832844956) (lf 14832844956)) (node (lf 3326229) (lf 945859282216828988) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 1008898681950502928) (lf 7305757431078695960632) (lf 1368227)) (node (lf 1630279) (lf 94563637755948) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 105015977697340) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 666607514057605128) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885787659) (lf 10939367440) (lf 6936741460621285212172) (lf 2885787659)) (node (lf 12684992683) (lf 1080981565829988368) (lf 12684992683) (lf 12684992683)) (node (lf 53331750412305) (lf 927841584031465526) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 909808494965243924) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 100066497396790) (lf 8117396136133673811988) (lf 1220629)) (node (lf 7852236857) (lf 1116978477548535836) (lf 7852236857) (lf 7852236857)) (node (lf 1794139) (lf 117653516222528) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 936842187357421610) (lf 909407) (lf 909407))) (node (node (lf 121506840682637) (lf 13087244364) (lf 1098993765584617508) (lf 121506840682637)) (node (lf 9224227823600260169882) (lf 92364614500392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450596896) (lf 1080981565829988428) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195179) (lf 1098987173548294214) (lf 3195179) (lf 3195179))) (node (node (lf 100617059360903) (lf 95662343831568) (lf 8560226100085774745656) (lf 100617059360903)) (node (lf 7047028807) (lf 94566322176044) (lf 7047028807) (lf 7047028807)) (node (lf 2056427) (lf 828737104602660872) (lf 2056427) (lf 2056427)) (node (lf 3391835) (lf 990866690986508296) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p34767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b462e792d0a5bf073496f52e78bf24b9a966c3cb25994b5633292d4a5870f2c961529d83c64a7295fc3b5257d4b1e1e592c6a5370efc94d40ed877603b214dc3bf05350a861df82a088db15cc236425f83c2097a131c1e104c509860f082608a3f15bc28f4431879610c2215c3cb085510a61e58428a50b078c94244678ae6119a232c57308c911ae2b9846a865b0ef41964331877a0cc2199c3bd0665130e1e684c286ff0eec1bf437987760de21bbc3bb06ed08260ef8208840b077c102420b83be082a132c1e104c90b760f182dc85c3078c17044cb879a132a262c3cd0989080e0ef820287f30f241fc44f38ae213ca195c3bd06550cbe1de832e85cb078c17242df83c60b7a171c1e305c5099e0f0826687f70f241fd43f787920fda1f9c3c907e50fd61e483f4885b0f2c216442f879610ba264c3cd0991149e2b785268a4715bc29145218ade1482292c56f0a4949fe1e5927e8b1715b42c5533d87924cf299bc34f266d4c461e69310a5f3078497c52b983c64ae2951c3bd25450c8e0ef8322a69f189c324534d80ba081a9a5c16f03854d2601e83daa68f166433b47f9902e1fe23c8c83f0f214d1602e81c2a337052c0c550dfa1be466a9a1c05d2676081a9a0c5cd0b8a1b2a99fc71f052e070a99ec0650b9e0fea99dc0cb018e00a299cc59b003a081a99bc3bd0d22044c19753358aca1cd42bd533385720aec51d44c7879a131a86fc4d309be437a998c1c9103205943b2c7ad0ec94cbe0a286d3095a141a2bfc5650afd4cb62b8856d09f94cae2e285f0a653188c31085a8a64f0ef4089832aa64b07242a185650e5a15ec991c6a72643204441ec83f10794c7e89784d524bd131e33284c6a63b0524057818aa337438426a919a9f773a6c26a8fba898f03ec263531b879618342d4437b87760dea98cc1a9036604f23c1c7a10f054c5e0d881bf02794c56987931380b20822988c56f0ae2130a987c5cd0b921c7a986c25106f14c2e0e8813ca6130ad461853079612332c1c28d06a60b0f3407884c6a1af4c1486a84cd21ad4c1626d84d522f94c0e1e684c6904b20943a7c80b0e9d4c060898330a5ff0f242e183f6a15f42bc85c844721814bf60ef85c504090df61dd837ca5f7052c0c852f98c1a025c13252f78e4619b4373429f877e0a7a97ac5ad0bc54bce14d92f18c5e18ac2d44aed94822bb404e8bcea5df10342d683daa5db30fc67282b1149d4bae06c80db1fa54ba61dd86570cb60dfa973c1db010a093a3dbc80b0f6d1d7e3d0875ea0934124269904ea5cb165c2cc86dea513173c94452e382020592970c729078d4b7e2b28731092a15f2934c0af24d2017401452dd887e035c52d52db879215cc2b883faa5b3021412652d784a6095421742af855e0b144fe52d581f6132a18bc3b7062d1d2e3a587b0a5a700cc1ec52d1863a4a22967c029022e0b6419752cd811a10aa965c571251a00a40a381c28f0b21643c252c9901e213c3b040bd8a622f8a05cc0b9001e02f2103c1df040d4b1e046842ca513077c94452c582861422234c573019e11a2961c08d085d4b063d48815902e205295fc6d3028a0d7a95ec3bb0db6188438f52bb8ade0eec36e871ea573199407d82e0832b19542d4868d0cf1064e0c981a903294ade10992b583ae01bc959c7710e9721243a552b1809a01c2957c18901754ab611681d6a5571cfc3d752a9844e09ac0eb52a7830e157a952c36903854a8e34d811f065d1f2e3e588470f5d4a862d8803d09be0f7294fc6410c761c7a94ec6630dba0b8a359c6b30d7a1c7a94dc627053d4a663c6885910714a5e2f692958d6e1b1438f47d387961f4a191c5c504720c8c03082088fa7183404b842c81db1b6c1bc40eb81da03ac0e147798fa61de2234c63108d10a761df829ca52715cc318846ca4d305b40bc80af038603ac0ef80b5005205b40bc9268a507078c94148238ae611a23e0c80b0f811eee42387ca8e7f1cfc3dd47ef8f761f4e42388208efb211c3be47bd8efe1f323c0c11503851d163a287ee8e831d04411477f8e821ef23a3c7470f010a661df82988e8f1d1c3e9477b8ef621243bf5291908e1de2947c8130eb720c43ad528d8232047401441178236045c014528b8222043c014528980ca0822943c79710b2212a942c0ef05c12d2e9428345066e0d0c5a55285a50a322419c8b68a50b0cec1a38b40a50703bc32d82e0a50306ac0d98190a3ef110421c91f6a4ff05240a6842ea4fb077c00e859b041549ee905830922b1079626c84cd240d075e0eb81e4a4eb077c2cc82d70415250e93b894324e949be937927b05ce0bec8a6527ba38e0ba48b14943928645a417491c8a4ef49dc17f82e705f64542936c70b0e06052c1bd494385da0c0c8a4487991ee250c43c82b511bd23de93688f705622262911c3cd0796486c9119227086e14044bb5275a4ea49de93b82f30612451a93bd15d05de47124fdc2b3059227ea93ad153237e0bdc8f45271a4ea49c493b92799a5a12545205277891e11ec6b35275a4ea362452e84911a5d49d69398d579aae122c52652738906121c2388a66a4e3121424484751a7149be8e1915705de478a936c2b3059221b2935c05d24d301840e1526785660b245054fcb808a0422017c02f1f9600b401890529f9700bc7ef80371f9500be017803500763f32932c1cf078d) (ReplayFast.packedGroup 6 0x43ec900830d22ad515e1a2866d240151562c084a0a7cb00a499d93e4a8a7027c0e28166a8a30a7414f825503f216a2a27c6850d4d51363018610a76b03149da54078a5e1b3c39381c927460e849fd47f1839a030ca03857e8de7030c3fb87f10fbe203422786f32885512e0ab86dd0a454ff639393fca8931b441af54478e4e14bc2be54458e6a510e0e684910afd0c66344810d06311e6e3c8879aa88315449b7543f8b6a0f6aa1ed2e10dd94dbe1c7936ea87750ec119822522b550ee81482271fed50e608f84f2a86f1b3c9b354358d0a1aaa07ac0f901ea070aa19c5d9082150c62a285470a5a2c4aa17c5450a8e14fc585542da85a2a2c2398a6aa85b122c23b8da8a8570eec0a581c2a85315542c5542782960df2a12c6d70db616a2a11c631019e11aa9f7c10d27dd50869ff8942a83f1e643d2541d8116506e3018262a83311cc245848314854b8e19b8a1c902f050c29b92e28f2718c498a80cf053e205c0fb81f907f211b20d3c10d0d12069c3c98316a82f032c0ff829e83e7012c0f9541589464fce31893f2a82709fca08d3150945503e3058264a81b0a0498a540b8946162aa04c6cf0dd1501e22694058fbe204aa01c32b0d2a0b8aa00c2d3257d4ffe07782dca7fb4d449fdd2e10dcd4fe606180c118a54d9e3939366a7ef4cec14f53f5879a0f2c29053f3819e0a7a9f8c65b0ced4fbe3448316a5f311a497c9314a7db19c4080912ea71b4e343ee52cf821a1a2496753eb82a2070a9f4c76502cd4f9e3b1879ca6df0504368936f02cd02ce02280b28ec315243b053e584a60a72085c3b50f2e1d0c1af810b05a20cba9f1c1b50a494f860fa829b05321c549ee53df83ea0a7c9eec1bb06614f6e1289315819e4c529ecc7590f714f5e3a087b0a7ab189c140829ca7a7074c9cd53b387764eca9e8c04300ae00a29e7d2e126a14f360a6855503214f2e3fa8810a793059c3b187a8a78f07440c553c58e1e4dca9e1d37d0fe220342bf53c1822a13ca9cec14127394efe0a3814900514e761c7939ca77b1ffc3ed53bb8da20e1c37453b98d261c7a9dbc415276b187c22653b38dae0dec9d8c65f0e3d4ebe3a08770a75b49fc23653ab807202aa9d4c6db06f94e9e40887c708214dee0e293a3071e4dea9d2c28101714e8e2a487270af94e8612887030e0e0df40da9372a73f1c3c1be539d8da20d829cdc73b0b154e663018260a72f09dc8415395839e1cd42bf47818ae21e029c9c8290f491f263e48812a72308ec09e538f820e0414014538d8fea1392315c299053e18ac132538b8eee1ee29c4d28f0afd4e1e0dd813c8a131b4c20a8508a70b045c1985383818a113a9c0c1d50b154dfe36e8526a6fb0f84344810d09c94dee36885490e4e4bba9bcc113065d4dde02280b4a6eb1b5c0a782db06fd4dce128829ca6e3055c292536f8dd21d963b28854a6db05143698360a6d702fc0e153698e4e15149b3d2ef0af94b6696c87a4a6cb17141035363829a14929b0c5cf07f14d7e36785088f431e84429535d82ae1b74292535b8f5220542bf5359a58215f29abc08d01754d560b392c90af94d4e30e83e1089d4d0e36886e8a67f0f84208533380ae01ea283c1430d9e12b4283532f8c4e0a7298ac63105394c363a287b4a6031b3c28352f39052207a977c6e925c320a440752d990521ba23b5c7830ed54b5e3b6880c80af015402b81c2a59f069c40e480b8d9e202a962c62705354ade3cf8818a55303ec33282e2a4d3003400c8108a4cb20a43764861808a49a242fc3bf267d21761de92ce90b70ef49804859877e4bca42bc1df2629213e01892b6909b077c9a1457b8e5a15ea424c2b72665211e2b3932e907f00cc9774837877e4c32157c2c7055d20d61d992e0906317e496c481787964b5a405c567258920062d792a8849f076c127424d83b609322bec5650af90c661db831883e707640f941ef83b207ba0f8c1d903e107b60ec81ec86370edc18d4315876e0c52189c3b706250d761da835c851f0ee414747ad876649921e3c3b3078d14262b38508889b15ac22647678f5a1d9a3d5c7ad0f551e7e3d6879e8f2b1eb43ca41a7902e069a3b1c8170ec51f8640b87e08f43205c400475d902e1d723bbc7a10eed1d663d087588ea31e843a8475790161d5a029c83100a520be418882e8fbf20c43ef47c990621f223fac83f0fe91f1e41f87c68bf7213c2fd4829909e21323ffc84f0ffd1f5e42787d68f33213c3cc476d90b21db23a1c8590e851ff642c87fc8fe321643f847d990b21f623cbc8590f2d1e3642c878c904f20a441a48079052201a402c83710091f9e41b87e68f9f20dc3e7478b906e1e2a3aac8370ea91f9642487e48f1321243c44595908e165239ec8470e791fa642387e88e032184380481f90b61c0240ec85f0e01206e42e87008edb215c38045fb904e17ea2cac81b0b291dae40f85948ed320742ca41a78ed6069a3b3c76d034d1d263b481a68e871d9c0d340538e92014a005c74300151cf639e800a8ec307242b2857d101e213c3b0814102ca213436886e7101a21643cb82f906bd0d8e1da836286b70ed41ad435f876a0d7a1b0c3b506c1141e2b3850689c315a427044e38ad2138a272c56909c9112e2b5844a889f15ac22753518aca15ea2bbc5650aed15e62b28578a66b073c99a531383be4c4a98dc1e12635)) (q (ReplayFast.packedGroup 6 0xc3470e40d381a60c341dd83bd060e0b74a588011003e3dac14180b681cf005c05b40d387760ef474882df28fe3a1ca398e6f29623a5c32784d305a21b242cf8f091cca16647378dd7007e03840ec83b1041e0a2413581d70ede1dcc3be92910fd21e2c4188e7d258617b42f884ff0c6a08f425b84b31f6e0b346f6800901ce072c06981a703d951cea3982fb1ce551cea3f83bb077a51ec7438e9709a603841df828328e63994144826b1759394ea588e52a9ab102ca6654b187760ef4a3d54a987760ef49ff4fb785120b2a784c3bb077e52c272fc3bb077a4ffca3f83bb077a3c247438e5f09a63eda72fc03f01c2085472f8ded00961034a544e5f87760ef472f8fb7a8f63a5a72fc13b1cbd3e66008801f01693c2601f80e10b7651fc1dd83bd077e0c3416e82df01be007c325859f0cb6099c7298f091f6e135440080e103b21dbc3f48595096e17e427f94911f3153261dd83bf0c0652c2a62c40f0b7201342f0806f09020fa2a4cc5b9080649f631b85e09eff13ec2534f0d854e0af46174ec58b72178275bc6592605397e181830d1cdd37e61dd83bf2925038672f83bd077e038497e823b1e1a5324a628df9007e00cc6f94df9877a0efc2e2820b0032005c00692fd0476525c6fc8eb11be63b3c2008f7f1d5a0f04a4c80b5030a335c1de83bf24fa077c38981b71d8a10dc75b94910c02148c32c85a8a9330f046f994d514593dfe1de92831d4637cc1dd81090306061ca6a8e231d8a110451182d3142537e61de83bf0b8a082c00c8049001a4bf4106823b292e16d417d82e9296a3c3c7bf8df9080204240c194991c61534e36085eca9930ef41df92fd047208eca6481bca9a34ac43a583daa993532478654cf830a02d2a64c3bd077e171410580170092003497e820d047208eca4b94c9299e13641818ec4a99f16c4a6794d1299a534c18194d581aa388aa69c66907760ef405a81832841534620083031d61533e1818df2a9930ef41df85c50416006400692fd04725322a66c03307b61d2c03754cb8b02190c25454c98cd20eec1de8109030e5082a49c2850c06099a7a4c64328f93c361de83bf0b8a082c00b800d25fa083411c823b292e3a9c6fe8f350b6a00fc200949303ae1dd43a787b71e1a0f6c05a94c91ea6137c26c8e6f030a3d22a64c3bd077e4bf411c823b1bfa3a9c01f820d292e3cd420085c5041601242da949303ae1dd43a7806f01b63d0436094c78c8617b2a49c26904d6524c77954c5877a0efc97e8239047606f23b4c7c10ed11dae2fc876b25cd530e33c869f25e93c3679a8e35009a3c32a60c5970c2d524e1dd83bd077e0984a49825e81c303842d685b51d9503860708e5ea97f1e443a454bd877e2c6658c82b1163d52ee2cb8610a973167c30854b785920ad461454698c6a17829ecc33d193d3cce30092c69e1b03540374ef18c221d4e2cf867681c3525c7788eb1296a3a8c76583ff1e1a3a9ca5b8df3009a00cc0ee83bb0266396407082f11d5a0eac1d4815b04d209fc1418ea11c4601fc06a873d0ea6029278ac65926093c361dd82eb05ce396475683ab0752056c0c3818304d209fc7628e231d42110401c83d927b23baa778d49707760ef41df803f1e1a3bc417782f505d23c54a348f33075209a413f828303ae1dd43b887570e8252eca5c8059296e082c7a78f350b3251c434f8676a97352e46fe54bb87760ea413483ab02b652ec0c381331e923bcc71a84411dd552ee70e8e6501aa01fc05254b9877a0efc33d867d0b320d441024f339e6604cc73954b7846e519aa34ce9702663d4a78ac3bd077e083410294670b3219ec7e2822d1c313bc6a5a94971e5a3dfc7938ef1041a08b4a338df89de33bc401f8f1503ad3bc61dd82691d3a3bc413883a91e1d3c563b8874128e21a7c33e4f0d807e52d4a4b866905ee0c341818f0d1e2a3c9c73483ff28d20834a5b87750ee21edc3a083db0cde51c2a5bc1d7100209a474e8ef0a8d30ef4a3454b587760ef41df94b385be0b742cc801904153dfe1dd83bd1e2a51ec7bf54b18116099aa57c5970b6e4b1c22283e8a95b01fc05354ab8b0212a2a52d4a507b152a6a52883ea94f183404b8266a94b1ee43a88070a5674acc0eb441f8bf2107aa51c2c9056a3092a50cc45056233aaa4fca2f14020acc52e549d8b2e10b2a4dc44714a54ace9598070a933035413b92b4a8334acc0eb4d39a83249cc69c84771495525e1de83bf292b173c032820aa927165c00b820aa9231804961548f802e02d2a46c0810eea1d5c055548b88a21f4aa44c5b907c9521e28592c2a90b139ca41c05b07f1520604285f9084151fe1dd83bd01f61994172547d8c021842a39c3bb077e51ca74ec3bb077e4e6272fce5f1d3906f60de81af027951ee32d82de9dd701fc0554edb8b02158276ac7550ee5397e7758ed505ea397c1748edaa8f3196433c5477830a3f2aa3ac6590cf551ce045825ea8e30ffc2dc92f4a8df04c411f546d89ce4c12a35c4e70b860fe2775c3bb077a0b7c9ff865b1cbe0c34775546986a61c2c38c81330d953b6e0998edaa8cf0ef41df8059040551961ca8834a8c70ed4368876ca8c30e341ca8ca4a8bf0e1c086868905a60cdc18b88350f1a1e8a9c5d38b03ad12fe2cc83f7097d51760f081df053512fe25f84f2a763198c9d8545b8d0e0b4c19d8314a8b3) (ReplayFast.packedGroup 6 0x4cc0d841ef8ae215cc1f140718362013c74a856f1c8601c47618e272922542c75d8ec90b5a10dc26683d50f5e1fa473981dd1d4901c60d881ef00e2542c0998f4d05d20bec7928db91ec901c6027807083df3a542d781b1009e15bc03894911baa1404282803f099a0f6c3d787b90f624a443bb87411be2383479f8f5b042a0bbc0eb8f1b04d209c49418efb061e180c04581ef04c538362b79491100253ac77d4df18a0a16bc11582e90bc63c6c34f93f083df0a1c0f74dd59c8604cc7a382e905f63c847b08db981de306e0c18fca8a0314042b6856f1a7e354c29f8d2a92df1d443e1484f899a10dca7641b1809e3a5471081b11cb919ce18e82de836316bc0d8803f109e1ec43a087b90eee19cc4008e66909f15bca488e8107b210dca858e8e904f16bc113927c8ce716bc33986030502089ca348614903b0b841bf47598cde36e239ec04b109d06c60d883ff1cf5013ea87804e8e2300dc2d78277044e075a384c44726591b8665682b518351a8e20692d28d4316ec025822103e117de2d792ac8b2b16bc0eb45038c06099220cc40d07fe10247ba8f971c190f8e2dd85b904f73a7c99e8eb483bb196c33d404faa16013a0d8c5710ae610341fa805b1be102ae0e69366809f3a5413d83e31d023a6c747809b036206e40c6804f1d363a3c26c843b0ade35c2027c67309b216ac01c94190f6a209c3dc87590f5e1cfc21d80811baa15c42b1856f0a02140c74583cd25aa39b40ee865101561a8435185950bee106440e87f90dc2138427183ff009e0fa2370c56d0ae215cc6d08531160519ce2b885730b7616e4731933d1cf502ae32886730dc214f473b80ab04d20eba1f1c27b07c514162b885730b7616e4770933d1ee112c62d6840d045a178a257c5710ae63bbc99e8f82884315b42b985e10c6a12921f1c7090e2e3ed213dce952a3a3e34388843900723a542d68e4d1f6202042b8856f0ae609ec6b78d711ac625bc1ee84af096210643d7873d0b2a01241f192da84f710e401c8e950b5a39347d88669084209ec76444218ada15c428284ad1afa360c39386e310a6205499a8cec84f709ec7c9809b0ade361ca77827f08423c12a77c1b1037215bc0c88f6507422bea7c9c5710ade2f8c2568be084f73b24139827b1e0a53ac7b247119f1a1c44a77951f1c9a00e42d6843b010215b42b781311c2210341ec87b90eb23e4ca90951b0155547e21d951ea9df1334a7755218876020472685010a6e3e4c2d6803901561d643dc83d9081a04c47084f9384ee3b0a7c6ce4d1f1a3e4c22084cd2a3f15b42b78d711ae614bc6bc551d9c9a026c0d881b90ade3a3c740818d1d161404a8e84cd160954767408e8f1c9a3a2c280843b0e2253bc2b6856f2a37150c6c24e738a0239ca96dc5b725b63deaa8cc65b2a2f03bc1714f3f9eb60bbc7708f3f1e360c74941532d80a216f41f44fc98ada15cc2504fbfa6421aba7dac1330d964cb27cbc5710ae6541a795c6490c213a562b8856f1f2e3ed41e692d51c8639347958e9505f23f227cbd50b1f7e543c7cb8501099a543c7cb856f086e35c2a8ac43907b9544e2cc82e0aa23167c2655509907a1abaa82c03f27160f72a0cc44107b9002e3aa800aa62306642bf4e65805a035413b8e57a83201d2728c28903e101c60388e509c8715c42b78e429c9b19649884e4381e21312038c071044e389a038ce431c9a54242d683d90f621d04a82869f00e2388433e8e57061a389a71fc5e11cca01ba038d5091c9a16b41ec87b90ea201c2715ce2b1c7d01c62b88573026237ac95880711c7e012c715d33d1c55393601f8e269c87543c721950b1c99543e2b785732a1b1804214550b8ada15bc2ab55098ae215cc20683ff1bd638fca83c05b07e954162d685710ae651c471f933d1c5616ec2f1840d07ea016c6f54e43886e110472155038e4e1bb2a80c6dd02ae0df2a7fc283017153f60ef8240a6c301949b0457b8aca1504335857b29f74c8435554f986960cc29ebd3d70bc153de07a9302a9eb127432454f380a207c2a78c6c90be151ce2e294729fc31e641af4fdf9fc20bdc17c8fde9fc33f841868ff4884317e403f827308421f543c187590eee093405382ad03ad53be25585290a3e140421d8d70a9db14046b854eb8c0609fc30b54e98c061852a73c601085953962cb8206a9c7183421754e1a75e075aa6fc1390252070aa6ec557029a1582a6dc5570ac253660a68526a9af0024038547f8b72101c02683e8a8e70c7410441f38b7607caa1cc5b9080e178a7dbc31d05c13dae34d94389e1f005c2164f09808a042400f80ba9d474c341ee4e5f841e075a718c72f078e21143554e1d803e02da1d3c189074d07b672f81d901a607b471882f51c393a1e32c8e7d8d8219e21d3c3bb074d39ce0748653096d397e0ec80d31cbe3c3c17a8e729cbf07640698e5e9cd3180430b4e65856a07c272fc30705de39a272cc6c30cf1394e361867c9c471b242f648458f5621120ecc0d31d46388c0ec8e5905e23ab20ecc0d303b204cc75343a785060e9a711ce2303db0eec0f641d99d4607647118e5907760b9c7568183075537b62e1948483b30bac75140d381a6076471143b188a251520ecc3bb077a4ffc16f865b03b207b614183a883b33b3c72c830b1d59069e94881f081a716d472f94a901a6394ca548e5f01a6))) (q (q (ReplayFast.packedGroup 6 0x293415e8ce29e1b3c3451d82a5141148ce919884913c137c66f89130a7db1c8c33686aaa7d741bc06a8ffca6a745ec176914c97774d4c5dd8337179545568aa8ff686330c6408694be8ef71f8442141f18ef607c29f2c457279b01941fb40bb811205cc05d516b880245aa8aac40122a91f263e4857ea76f036ca6a462b86d2024c31553a3878e54243d3535386760d145d9534987c21392420c1cf265920be4178840a5834cd496087aca65b1cd49ad87ac904b209403749f7859227da96dd2db056a0acc4f552db974e0b244f34189831202e296ac0f509953efe7df857ea55b07d478b46af88a61f4a056c6870d5d02a6056800301511d2e019874aa4fb055c293527380b64bfa919c2bd05722d9a81ed03d13d60b144e6503d858e0b2458f474b80de1d2c9695037a64215fa7ddc72b0d0e18e43578fb5907a20b27d8c813105f20bc31c4f9f8d9217ca5dfc66d068a47a25decbbd072a0e0c5df4bbd977a0e345e64f93811602da784c1851e113e3607982e09f07010405b4f7588a64b1a7b8cb2b072a2c7a7b2c05b07ed3d869eb83d89eb70b0c5e44e3f80961ebc3dc87b125221d443a08e3e9eaf0ad42f04f4d828e03f2430c1df10c1393672694f69e8f51749f24f3fa5e2514242ec5a510b939961128e648af71c8c2bd4f398a5e50da379c47d0de51fc623f87f09e63153c9f64761871a1d8242bd46710ad375607b8dd48e2f072438b4f25807254520d8c5ad03613c8601c94189e3703149db4509828a142229bc47b26a5141e29b85069dd316d47744ec384763b0a721c11b1c8517de01885f683e708840f94f17822653e2789c1d328513c160e993cc9df707249d1483183b620c23d6c7350f593bbe140941c9dd300fc1ec4ee584ea09ac8da4ee184ea09ac8d84edf87523b761d7814b06fd1a8e2d686a29db350ec111823120013b4e285842e9d9303ac0844ec38d824caa75dc5bf0b821c7a75ac687062d3abe1d282512a013aae2aa93d29d4b022c043829c9d3f15f4a02844e9d37007c008817f01693a3e0a685229d17166c2f64e8180c60fd225fc1b30356063208cc019023212fa73dc605086139de2fe85a89cdb171c1fb4e6780be070a72ed2731cba296c23e8d669cbb124423c8a529c933924248848f09062972724ce491512121452d4e498926121c6c44e4383f60cc271cc22f287538ce67c847d19c138ae16082c9178137c626c84df225937ae6f5840b1be1389e1ff840922d5388671083ff07fa496a710d241081248d2708ce1105ea0c348eb4e11a24e0bdc8764e0d9c1a0bdc17a911a9c1b43ac18691ce9bef37dc8ee830d21e137de17b82f5226137c62068401246537ae6f5904507fe40da6f5c40907fa40f26eac1b9036e1f069d882e28e2f14c49a845058aca15a46e04501a24645dc1869258895f18a42d4449f812a144c217442181160992138c56f27d507be0e6847f288d06fe396943483630ffc9a44071850202da027c83d0d5500d601a84210ba607bc038804f036200d424f842104e20ffc2d684af007a038c1ed87b90ebe0c040df41b1826206c2038c27107fe174c038803304e20ffc2d684af29a1013e2e98deb1bee0c0402741ef846200d20dfc1030ada15bc0ad855d037d00d67298034837f389c0af8ec8806b3aac113842104e20ffc2d685d3006a00fc0df8e39009e12bc1ed87b90eee1c420dfc035007e108413883ff0b5a06fc2e986c3026606c425783db0f721ddc17a81ef0e2238cc2828dea83df00d401f85ad04e20ffc2e98133036212bc1ed87b90eee07bc3d887410bc2075c02682c1299900d62108e271d5609c41ff85ad0ba6013c01a84af07b61ee43a8813b0e2d127e210827107fe16b472685d31c92013c01a84af07b61ee43bb87111d8510861388e4d0a021f04257803d08420ffc2d683db0f621d040f7856d0ae608c42f094990c6a127c7cf442184e214043e0803d095e39347a3842102763842210c3ff0b5a0f6c3d887410f721d443d7873f03de08cca6284211f3d1f062e981b11c863754761450184e20ffc2e9807104e20ffc3e085012a163b22280c56f2922140475d47c1844e00f413883ff0b5a12bc1ed87b10e8207bc2f185e10d3e18d46f893f10f8137c633b82830b3e184a3e0c7c11d4a0c1c78947c185ea0bc47574717a56237da0dfc5d30f8206c474f81bf1dde0c0c0998edc837f06fc38b81331dba0cc41748e0c8f831f04772856d0ade155c774884f2a1e3b823e0c5710ade0f3496a8ed91c9a0be47774505846e3972257c4af0a0a0c0472684d51ca63d1a282c4af01fe15c42b784df1f760f3496a82f51e6112be25784df1da512be26a8e4d1d8509ee3e0877484e309c42b8857304f509c628284af0ba60c3418182711be114162e98e21009e06c428281331c5637c2710ce6705ea3882733c3011be21b0c9f84e2b808a0bec1748e2b1c42060c731c0ef0211397618e83529c5715c42b98e2a8167060c0594e218ae215cc7104e0da5063b620f7c5b90b7616dc7068e5d1be2398c18081ee9cc716e42dd85d3009e06c428281ef05d20bec78b8db91ead39762e982710b6e38342dc85bb1cba12bc36186790cb63c5c17a81ee9cbb0c340f74e2b9eae4cf476f4e219e2e4cf476c4e0d8ae215cc1f94df18ae215cc79c933d1db914162b885731c550f8e2cf861684e3) (ReplayFast.packedGroup 6 0x113c3ee87d90fea20349889348abff1c7438d95e98112021c0e1462b8e3a1c6c14982950c554a9638e871b2bd2563495255fd801a003c068436581ee0d9416e55fb80be0fdaafcc60704c557de16993eeabeb024c0e155f3a61e082a7adc1c91eb557c62df85c9048d3b8677095beabdf302c61386f1185557b609b81c2ab2711e4ab89592aa870b8c199527d8722550a770c6210c2d24f6770916304da450a48ac3cd079624f493e8914abd707840f1893b29aa244a50bc7230cda1bb4428883d27da50d43438a16a6ab151c9aa55e98c0e0982af3c68729f5579638a8e432546047c73695b309e540268048225226d4f962e393e4abc311e41f095e10afd578e2df85eeabc350149c155df9c223f7c2028e0caad755ac4f755dd838e0e4c1e355afab5e2f02aedc4bb0ccd55ee2a0957aabb3071c1cd8835108a56f2979c6d125e656aaaebc5990b3e18caae3c56b0a121b4cae355d58cee250aae9c32f065a046c10355d1841e43820b2c54f02c9573639195ccab9f082c123482f8e5619b441786a8ab9b0724ac855cb83be078c1965321a6421ab2ac8c3a10a9219b4ac89350ab93212c37355c78ffe207aae2d2010b02482aae1d0ff0b0243eaae0c5bf0bd956fe2fe8614895f18b425755bd8e4619ac35555bb88fa4e32adcc3a1155956de0869348ab6b07dc03352db866e4b6aad9c1e3079a19942d450d1a1a23f7a358c689021a1c3c38a87f50f221ac276cc40122d91bc623e80c327191ac627193ef09560b4433346ad8d621bc43564e399c723b62acfd5b1054a567aad8cc23054e28b2ad7cba9056227b25d7cbaf13e555beab782a71859569e2a095a6ab371c9cacd55ad829a0632ad5c3870da219ac37355a981a2070aad3c5772ab2203aad2c1c9137d53ee396866f0a7e53eaad1c395108156861c18840a6b315141ca93591069567e61182bd13fd5676a31884aab3715142bb55998cde19b45ca55938e5a19b4ac955978da2518c42592f6ab2b14fc2a08beaab2715dcac8c811101e20f441486ab2b1f1bdc97b558d811e098a6b0cd610cde351aac5c509277b4ef478d55898a4e06cc279558788e203149c6c10d2719552639195488ecb1b3c0a181658dce1d940b25585882a485aac1c66d0ce23172ab4c7232ad21ac2ac0c6d106b94f3e9e79342aaff20f4414955aaafb152c33886ecaab719b4aad538d87c21a249c6557b872a4b02abcc227041e402aabbd1ff07fe47aaa7dd4fb0aed5526335953b2a9250d2abac2330432089489c53cd9bd64f34121553b8e4619aca9d557387c248d2ab8c541146555be51c956d854a281aab5cbc305622eaa5d7cbc705622ebaab4d5490dd950b6a168a5eaacf18942505565aaca311c23b8c50aacb11fc2458c42809f013c42855638e5a15fa557c09f155d558623e848717b90c4e3c68312974f007c58cc01901a127ae0c38e1086271e5c18989e785120d72151cb19174e279c15b82a313f9279e4f582ab13cd2e9e58c89cd139e0a944ea4b1996320ae416182ad174d2c6658c82bd054e2cbaaafc11f06653d6e1d08f5aaa074f3ca81555d8e5a19b4a1e54bf821a138aa1ec5491df60e84a1e4fbb891e3eea998d3310af9453e0fa8240a1a308cc11290d09bef37dc868d0d1229e460a708ce1122f6434c17c914c9fbf3f7ca5f555b8dca1bdc35555599052540aaabd0bf0d4a430283ed55720ce09ac83e555784ee09bc89d4fbb8baa3eea7dac6391f6a1ac28a7c2f9061a453a7d8c48f1f615556393854126a14e369c6844eaaa7389c8bc55518a920e6c960554f86a21b2aaa6d54d0466089c7fe554da2f20894822554b8e6a4d643d65549905220eaaa3c7310afd43466fb90d89c1b383486852db872621024fac2a925b627d2aa2cffd081a45e208ec11d04153ec62ea8fb08c5718ac0e1554388f22102aa0c03f07b954fe02688251d8954f61b781c29f631cc47d8857eaa77152c3764bff97fe15145ef553981ee070a932d2650f49395e0188e56979316f41f54bb182ae053c26449f593ea2ec41588bc8aa6f047c19855359fa242042039084aa6704ec120553181b627b20d3c1a70edd54be16489eeaa4300fca90552d839a15fc947d28f01b953ce2de94f2aa570b841bd5529a04610048f55527a3721004808541d81ee50723c4c7890ee2075aa92c1c72a470e6c41a5521a7163ba2a8fc0371daa52b2054c03701523b5676a81d6aa3b050c9f494089fbf3f7c7f782f52035065e080816982d2065c0b552c98076075a81ec84b0dc93d6e2a48efb259205aa593c849207a2c9c7ad89f48ec31c9c3b0551ba9a201943188e6caa2b0cec5075509857e0b0451954f9857e0b0451e4f0d8462085c89c42a99e1a0afc16082a913f953de0308208a9db45bc814821b200945be11982192325452e11782171fe143468b790d105f2452aa0cd419057e0b045165233811a02da424d23310920afc16089d4a86f53b415f82a918450aeea1b82bf05520aec59754ef880e41aaa76cc3d054a338aa6ac15706fd53460328206a99b3fc410d9000a98b012c3a547798b761a843bc85e0a97f3f7c801516ba2d63ff2a33c66d28cd51a63379467a9f615fa3acc66d0eb15146343857a8c5706d43158298a87740fc1ff9050a86f50dc4f082a3141150de15382b9167550a603184ef07f150761b282e2a833)) (q (ReplayFast.packedGroup 6 0x3b847df85750d620664ac8872d2b4a15fc40687d90f0a189431a8269041a186c38a8241190e079c9bc961526b60d144fe82cf146228d43c380c5089a3dac3be828f25520d54973535b95921ac2515c1cf26b6073c5155591833218942ba8c6703323efc3128623066a15d4250936b02764f329b5ca2d2b462942564d5a50e5a2b2451f9591137d28ae9969465070628aa564c94726590666358872d1f7e026c770871d0e3621e40cc94fd2bde2b2405880af03a250b4945963700d201dc014952d028e4daa564d5ef2c6e57bc0e681990d621cb47df809b0afe5904409875b15920d1461780c11eb73d6c06e4ac9abde3efc0cc9641039a1ac4396857f10261d6c40c87ab0136092403480dd018230bcaee8ac8ac8357bc35881cd0c363ec461e55ef9f7e0664a7e88790d6215d4770871d0e3657bc05880af03a24a2ca1680771a1a00a49c78147038603442318e490aea12a4686964114760d14abb564189523434b2085d5224a0c048bc542d816253f4057928b0e3a1c6ca1655efabde1ac4b2283451475591635895a50c363ec468655ef8aea57bcad286b10e5a15fc40c87ab2c7e1ac47df81990aea590668684a90baa47fa0ccc6b1066a0d2c0cc88fb015b1a1c0e6872d2c6e15fc408883d015a4fb4b208c7397920ac4639564185920ad42ea8c22833306642ba95ef9c9234320ccc6b11dc2590419a870f033228ec0e7932d2bde590e1c096338502509a0ccc34b13f20cd4396870f2c66210c41c88150f1a551c0cc81cf1d6a0b441698a1f02960e941bd5633869627e419a9632941b283451f56418d6256941a589f9066a1cb42bf88192c821eacb1f5641902220f4b19c0ad2c3717546864cad871a32b2af7d32d070627ec5144c878492090402c95f2982b20a437148fb990e0b2460a46b19f7e3b8463886230c4a227447d80b1015e074435894fd26b22722a16d5ef2616091c00c8860a6b31c54721937901a254e401446b186960cd477088fb18e2188431280af085a22743878acb039a23e46b58c75251e1c9c2a2857d1022203440c87d90f5651946188cfb19123c6c68a814d0a4e19f499486b10976343a565c575147a2a4c52f942d039e1cd49ac49c98492090403b820a91f73efc6388625013623ec19a89c9039a4fe46b58acb18ea1c9c2a48d231eb701a412449c98c4a15d451e89c915261cd4a168f5b060a50f247dcc710c4a026c47d81cd1ad62b2c63a8f5b1df6040440c87ab28ca341a47dc575147a2a4cb1981cf0e6a51943d48815285a15f244ec8fb11394d1638e871b2c364d141054d6b891611fc6b5528f99ea312e1588c4a95972ba41588aca9a474a3c2be4c7598ea0ac4691563d8512463aaf7c0af271e4c2a4ddc2b313754d2607d84c8a62310048154a35947a28b44fe8a31147228d406284790e5a4d22505ca4f141629ac5458a810e6a4c42addd16b0606545691a8401208d4e8eaf78c22a71b124c2438cf2a5c70ac419b8c16990f56ec6434d119a22545451e4d11868a4b8a633cd391cba290262acc8b186633f49c68d108de3306462a8c410de2319a560cae7056a2b025e4cd21056a30ca50dc687067e4e8a507c051179127e650789f9143556ee15a8c0a9d3f1c9c74f55878cda19bc53c4fbf8c76570250ec1cd0e5a12447df49cb949e282c50e8a6b1502561c52f4947872a0e4c4e548fb928e0ac447d538d818a56ea608c687182130fe9fc8c3f05624e3467d847d19c930fe9fc8c17187e314cadd8c6491f3251415888f891c7238c158892cac771cbc3958a3a982b0ac460a49f9856627e2b1ccc2f159231ccaec8c5aac6f122c24a930998920ac46794a0d941a0acc5484c3dac6e30f2933c76302d134365169267149929fe6158a0594fe2812635c2b3145d318e6319308985730ac15a82b11a19318e63582c92c7930ae61582c918c54c26b1d8a8894ff28d41598a7e987733841588c3a9a3733941588c3e98db31b41588d1a98d734641588c6aa4cf0acc4ff4c71ac72499c68f82b118e1499e9339308ac7358e4547563f947657744e3563d856a30b2ad2c1cf2b4958ee50382b3147158e69338a3cac6f0b2415a8c228043004c01080b4ac471c5442e832f2c464ca2b1acc3b0562292aa47c00d291d30f661e82b119c558ce5458a930a922722ac4c70f0e2a5622b18c3ff1d8958be1ff8e0cac5b1c8c68e562b886e110485b53cf8a924f3aa9cc71d0e3603cca9c47338e660f1a3e4c7c9082158a639783c6ac4f2b94655838f1a3958968eb82ef22f5471e8b191c705ee48827dac5d50e563ed2b11c02705c558862e383faac33196c17052998d0e02b494c8314ac1b5834b0c561f8e5a1cbc68c53a38e5e4e8ab0ec5610a494ad602680312569586e03095f2ac3334841d08ae6ac2f171c1f9561580ca39b242ece4310b92b761c18393072a2b7256dc38319aa0e8456d5613868a324ab08c72f0e663572ae6cadf19ce5734670560f8aa214f46c24bbf872a2efa9e4c1c707264f24aee55e79a12322caf38cf6abe3044409495f0ac1b2c5c159960aa71b33946878cfb271a3222b05c393072a2b3258bc393072a2c5ab00c71d0e1e1c6c3839600abe71c74387871b0e0e57cab04c6050859581e931960587fe48fab01c401247958061248243069657caaf8d5f12b9d4d2634287dca623073caf047dd87c2) (q (ReplayFast.packedGroup 6 0x4ed4367813f0956104c2938cde859f186c15881cb068a0b3a499c70f0c361e5c3ec92bf089a344c209893292731cb40e686250e1e186c6198cfd0afe1fc440684130fb227f4499c1550a4d245681580d5213523be33688ef18ee32041c686d1145123be396856528a20d7c65448df8e5a07343128a27158a309c34394691a11206e40d8c171a1e043464441ef8e1e186c2b2872d11de24e449989151296237c34286cf03de0ee496b48ef856223f420888ee98cb3194a324caf907a4fb2618c68706761cb4a3349e78c361c5427983df1a0e150474f47018e2a5854279435f871a1c02189c7a30f2e0d7c189481f8e5a40dc0df481b95162a4c5738505182e1c9c6578c311a1e32241da86d105a61a2440d881f0f221e644f3831a8e031b443804099836606ec04c928a834718142298428832f31c4b1d8d1102d60b4c38081a30342065c75a479f98e22834336963b0f4e20f46d84701876a1a1c19d82d30e021e543cf8e439d6a0d7e0ce835e98e71c3c38d871503a2052c1d2942703160dec12b8107020a4e3c9458f5b28552f2663982c91791281647d8c6318e20e343688fb51f7e23ec7f086d1071a1cb42b2870f0c361c543cb94630d0a1a1c502816b022a4de472182d125524afc1af84f3146e04fc736845d0a4d3f86368838d0e5a159430d834b02d61a1ca318fbf909655c497b4fb591f61b441c681cf1ada1ac27adc05d019a3c5caeb82e09b6331c468886ab0d0e05aa4ddc9bb138d31d60e68c749adb19ac514c54127f923ee47d8a2899f71ca41c385090f424d0a656c38d194d322e414934288e72214239888095972b2c5454c75813e4d52637c55124c9211642286ac8ef70f843bd943498cb21149f64c55a12a03548114c53813e11dc84f4c19928e30461d08a3e94d729ac62982b119f52a4e63a8a928ef71dec9c14ac5891611fc6b64a679a3a0ac46374a2799160ac460c49fb872a32b24fcc2b505923094416809f0a9a416c2c0905e937726ec4df48fb93f6287a3e3c7c7137e0e3c50f41979fc21e3a0b5c8fb13f10316770871b0e2a3efc0b58625032e02c405781d1018a0d2c08994fd1c860344a159622818b03140cb81d11dc202bc0b58fbf0c7a4f4c643817518fd1bc662a8ce6859f1bc433694650f4e20f460840c5832e074477080af016205ac3128623018a3efc387861b151623d44798c650c7a0a0c1409427190e31fc0a3814d0052289c03b8a66832f3efc1678113158a07540cb4ac59f7e0b3c38a834b1c862b14a7e816b0c4a031447a8c65026e0922632c113069657fc9ac42cf9f7e0b3a60fc38b071a2baa60bc2b1039631d460b8c1f28be3192167c2cf190d30ee2aa936298230ac4397943518221aaa573c395071a32ba479c893127e0ac4479494185a6333a47ac89511ea0ac44a04a67a79a30ea513cc851472299c5468a5b14322a1451383b315cd3216397962c98db030c0608c50982732141588c12951731b45454c6b808202d2615ccf10aa23472573c6870a72571a4dec5510a7615346d8482b945e15444df47c7870e0e6c4de416b818a3efc38e871b0e0e05ac2378c7118c607542c584f70f8e20ac0ba867d03862b9c615882d187a1d647104c2b941a34343368e2095cf171c23183f2832f57fc0cb482d85920ad42468c24905703146318fbf03aa065caff87c78226049caf84197a91e2b1405a416b818a318c638816b032e31c46398c3d09ee29fc2088cf3079e3412208c66d0e46072c1a29465108a50d20cbc2c9179219b461e872b0c36175431c882d107a513c27b8c2a82d705ac52e8a75079e34320b5ca0d02d631c43368d0d18e258ec77080af01623efc43c861b0e2a17547da8639066a344441694fd285a4de472187c7107a01a4014944f082203ec50283df1ed505ae7df80c518c607544158c710136523c0b58ac5016a57fc08988fb0676065a562c0792c01065e63880c518c631cc33687232c1a026c27b8a7f0d0a50d4b1c884305621d8c5738cf31a0a15440cb416b85921cac15a8bc91582309433681c50742154437688530ec605ac08094b6905731c4b1d8a0d1056271cb068a3b14ba15441a2963f0f4e1e9441e88292b1e4fb2415cc71141a58ec30d8ac51a1a19b42ea8fb50c720d1441589bf10520e842a886ec958b31ac50048e9860e449a3c2d4b70f0a3412409c83927d91e161588c5a8d6328cc53a82b3140506662fe8610818b066431286b10e5a3efc04d8ee1018a07343c38785102602c405781d1271253f41248c8700d24d6406e80c3018223a2409cfbf0332189406287870f0a0734358872d013615fc40988190eb61eac5628f5a984f0cec6454ac58c4a030c0608c27158a0d14aee4c83839a558a3c3c48b08fe310c1588ce88f0b03140cc86b11f7e3b840e6872d0afe20643d5880d102220f431282cf03a202bc1a583350f0e579c63f87d9029a1e1434393ec98ff0d2c31286230e3a1c6c9a2824300ee0494ad44787839a1c3c99696430f0d302e0e682b12c164cb2167d48f2c02010409a8125059d27f667b8cfd1e36345a3c3c1cd05624cb4a32838318411e1663e8c0b18fe3c6c64142cfabfe02d2062c1990c4a15d463380c4851f43d48df82f522a50316ac881990c4a3efc77080c5016202bc0e894fd0e361c541248c8700ee044c9bc885d01a254e4a1582e2818b) (ReplayFast.packedGroup 6 0x534a565c3ff22252b2654d8b6b071e2d32563cadb2c4d1deeabb877b07fa47c2395c72b2c3d04663498118958b1a6ca9b4ac18b9e5342545c6051ee9272e4e58ac1151633d2560c33d06923262545c34118f9279e4f38a8b06820d2463d4a938b92546a545cc93067a3392536c4571cd929ae31d95e294cf110421e9094935326844d484ad132928d6302842894632de45bb848916d90dbe049836f01ee0562515c05b1cd9289e1fe84092425286602c88de942f20143d94a0b886e42c2502d06f086641b24fed26109aa44c2417c9fd105e436a4fec4d309be43524fdc33f168d27e62e4820493cf2d6c5bd833f1685087e7ee821f1f9d272e5c38b5d067e2d124ddc40d1fa5252e0e781c9153524e67eb83ff1fb924ce20684012481107e042841e9057437c109882a91f755d4abc94cc91f316c48c148f3a206134c87e489d91e608448008ff1043e3fda108c89d04560844805489d913a40a2479d16f046a0874114913891df08b4109919291bf1724103489d842a401244bc4df09aa481a421c8431fd6134c7f7484389be1354825482f89aa45fa415d0df0442460c26f90d88ff34f0427e47f1a3fe463c11090228fc3408c20691fe8fbb1f748198409205d1f76206840b243d1e7e14995f88f0f19949a4477b881255da38dc71d0e361c0607a84c48de3134c89446338b6a548218ac6870629186e20090ac89c709cca8f435f887a10cc90c42cf84a2052c1d2837c83df14e467d40c59df64adc9ce40ad82a25872027c61b0e2a013c05681ef06963c5c9bc95cb03fa0314312863b0c7a13dc1f993f1059e0d7c71088e326520b5c2268cd919ce337466d8cd7194a15ac39194610d0a5674abe444d856231042088c3886bf19b43378d090562317a167c71526f24fc454982cf1c42346a167c6712b060ac468340c583de1c5478b81fd0696572c9bc8113015a013c0ea85fd018a1c7438d8c7110f25704319881b09ee30f49b08e772b661e1432d82d910ba032433781c31c42052404a81090b024c7c1678ac1020215344fc8cf2859f0b241588345189247dc84d41ef815a013c770861b0332188c312863b0c7a13dc1f9867d187e0b3c9d186f10cda388463d8cdd19b2335c19d847709c61fe43bd41978276090a056c04f03aa1c1c30d8715015a0d2c78b93792b9607f40cb86250c7618f427b858b07e614a49f881ef26520b5c1af95871c4228b45218a51148e291451083b30e5e15ac34292f286bf2a4c5278a770ce238820f7c89d114221f4444866b1c41065e686949f079e1ac2056c04f03aa1c1c30d80ad0c46189431d863d09ee162c1f98d110a5219f44e595871c4228b45288395142d02b67708d1118e258ec43c80c50c362834336819711f61f844dd879f015a3064aee963f0c6e20acab441978da20e340cb40ad941a3444638816b0d0e58ec30d879f2c7e586c417404f8bfa1c5405686230c4a18ec31e804f06be0d2c9bc95cb05a256cc226881b03de23d46428a6718da4ca432d82d710ba1c04ab282b11c651c06336945719f232ac368838d126640f20f7c0ad0c760d7c1a5881b089a1c5478b8625022617f431193792b661c0499e95cb009e18f4062861b0e5a1e1c9f887dd068a555c0f79623127219b47108cd919ae10e43f8481b80f209220f7c35505ae07bc2d447dda12a0354811813128b11136056862506be044c38a8f170bfa188c1a593792b661c04ae5804f0c3622745458a6b251e2a4c6b593f9265207342a2872705ae2b9c9b386f70da232ec3ee8cd086bf013c05680c51dc211341af881b0676304a40dc35f068a309c3918625039a1e1c19d955d18fa2b3c2a287f90afa31dc407838d19150d7e312861b103623d44798c8514ce304c994866d0d0e210c67c856b112e0d7c65548978c4a33e467884770c7a1fe457281c518560e8404f8c532a3a430413f8d1302ae4ba2421ca670c4a186c15881cb28ca314462387a30ad61b84a318ac70ff2307240dc6250c3607343c3881b11be557442187f911dd210e567945115c5206e15886250f0e2104605839507061fe4610444d815a013c3128a8b251e2a4c6b581cd0a8a1c9c2be88190f5611349719464889b02b43128a6b009e3b8494793f90c362a2c6b58a930e4e15140e6857d101a1f642268415082623e444e93290e1e3454421881b0ff215849b84843822a12ec4f346e1872a31bcaee404f815a18f431286230bfa186c38a8c670dc2013c1a58f1726f25794b0a93f1146a0d14a2b91eb14a22a0c1f08a6c809f1b8477080ad1a22210c6428a8d1472296c50c866d072a1a1c027953b14e5210e3128c670e5a2b249b587f91456287c51f8a31071a564a3fcc1d10c761c3c1d2814b284e095c63f8c868dc302b431286230bfa186c5658a3d066a3444af28a0a815b186c05687f9179231c43368c63039a1cb461e94431f62204440789fb107a20a4aad86e5068a1b443704839887247d23fcc0ad140a2832056c8790bfa1c54056834b1e2e4de416b95cb03fa16a23f0c70f18e60e940f09426815b05ac63887e118c60cec05647e182d63444631887918e20314770861b1a1a3eec44b8a3b18e626ec72492da8ef71a142b58723286a210c41c87f928c63294adb8c7689c70ee4061856b0e461c3c30d86850ef650d463d8adf108620e408681c50ff21f843b6874309c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3694727861705063b341848f6881a715941dd8dd32992034c6ec8ddb19920e9c1ab8dde9b4b0f2c30085110aca26443f28d730ac64a7c67ccdb3090a350265ace990fcb170434985a88f63121c53945f59b4a19ac6d3449b9cba11fa24bc8070aa50f56257846508d602340668028805718042d4400388120f5c2fa800309360f5421f843d092e023401582830f621f8e76383091ec51ec63009487240e0c24760402b8b5644a4015803f007a3b1ca678e5a892f000c24d86010b56392c24b8e47225200cc01e8de90262387a24bc50b1da6007c04880951ba6158c8be84c509be13ac70f812d03850f561eb8003093618043f1803f007216ac2b585651c4a18dc24b87e50f620f5492084d3290e3b023f1c3d70b5615ac2b28f6c800716ac2b5856508663db4219856b0ace1594001841d19f21f323d9c03923261f2c1ec449b8b561f8c720843f0072126c3d983d88fc70a0c75c83091eb117d61eb85f5087e10f421987e31cd23e4430b86031eea3d642cf85ab251e3e2c65a84df1cfe061498284f70ac132d62d5928f1f1632d494383db0f5e1cfc26390fd09ce3dba65ac3811df23c64076835719694a3e8949287807e3ae2935c5d30c911f8e7348e408beb0f5c2d5856b0ace159430b86190bea167c3008635092e1f8c3f2873f0f761ec487e841b25420f547b78e7f09a651b47c5449b8ad6159431b80d9093502162b58567010a17e4211526589ce3e2a930c45f2bf520063bb8800a4833ba41ea84d91d8d481e1418f59290e3d7a8c9c56b0ace464a8fac1311d2545f62b38d3ea253134c1ed930d1f73159c2b4864f09653cbe0208f2e9bcf02340144499826239e21ebc49907ae379c2b1840b08120ff421f843d0866386c7e38f811caa3f0c7cd85c329061804a4884ed0a223a6694f861089330f5c24c8e990ace15a401e843f087a10cc72a8fc31f361804a438fb901c6135425a87450f6a44a41ed5139810e023441150fd8ad615a4a444f6d87b21ec467cc7e521f90f5e24c8e99227200f42b3856519f23f0c26d83d70f6a201c2a9815b02be058472a94ff1ed933e624c8e99227245f47dc856b0aca33e43d887e5092e18d46f385670ac615a42b28d2b1a5a34a4286858309d2066438f51938102107267cc4991d3244e48be8fb9007a379c1ec85ad1f8e159c2b185690aca34ac6968d290a1a160c27a84e9253e33e28bec03d09aa0f5c8b7d30d222544e624c8e99007a102c20483fd1c363f1c7c085c32906139c7dc84d522261d143da83dd225316d4768511582be154a889c5670ad2038c25a50fd8c6e125a86cc04d07cd12662b585691da216d40988e1b081612647c0804d07ce1cfc3d792d3087e10f42198e551f863e6c86ac045030a3cbe04680b489333b440988e1b08163cbc06d84989e5f3b440988e1b21aa3bb403283c903be10fc21e84331caa3f0c7cd8045030a02349ab8029050603bc7b682ef1e5d12662b585651dd21ecc24c50d58b6a102c109804b01b61cf43a5826904ee10f472a8f091f85397e2da8e5ea16300b40374c67839e552a23fcc671a7234b423f8d24a15b0ef4348871ea117183c2d450658c4e2d1282fc6030c2d412e04b94e2a0170194805503d8bca16a270ec0111c3940de935820a955f02845574ff1a0e20bdc8454ed99fe2103476c500b8b9e0fda7f8d00107fe3fea7f5c4f70d393f865ed866d17b13f761b5940e9faf165c2f84fcfa7620b7a6b0c141273a4f9ca294d459ac219c43368d44936b3f3c4cc866f13693f3e338866d132d3efe3e98f4108591976330865d0e3d3eee349871f0cc213ca7dac4d322f93ec66bc866d1aed3dd614181889eb7539c3e98f41818e0a72427d0b92192213c8624d639a4e358c1f08d6e8f134bfc2e195fb00ca4a6a165c78905953c5e2e282088fcf1c8c368939d250e1b9a3d9c7e70f653bee32b86550e3d3ad611c932a9d3f1b3c29a86e29cef507c1ae4e338e4e150433886d127f615da715c68d0d1616a26f8c34f10b536c61a882409ad71a449564d1b893a189439d86489a2b11bc32449e18e62278259dc42708d927860e684950afd1e1682982f920c913067a0843f1c6901d60c6809b03d901ce2608526800301d4000807285670acc59d89e105622d9a358c7850d61343e1e4805b00f24b2a686c3f32c2e33f62e5871e99f33aec2f64c49989217ca5d2d5991749334619d816a98e751846394cbd987a343265dd31123e50ace65d82c90566273a65dcb2f056a2752649d361053e18c4b0b4c8b820e04141df933b038605249c74c89a8ba00a499d8059053d27f64fe84df1be12e965c9867117492e865b489e305922e82643c20f0446464a642c013003601ea63fc0772b6930866108b7c98ef0e341ca8ca898e7339c1c18cbc98df14d4256925e98db044c09e4acb95964492629d11509b648da624c23f0b8a17b25fdc5990bd90afe15f8c4905920af45fd42bf857e28ca628d41913da38ac5eb4c09951e0af460442bf94ea0afc4f84c49978a54246824bcb979653e468f4c3f987e2f041ca8bda987f0e441cf8ce698671664afd4c2b8b2e184a613c07b00aa016c2354c2196e62dec4eb841116b530761fc805f1045306602d807a982f18242144c138bfe184a605c113066500d601a8e94968b17ac573c7370c912b962e185ee95b708e47cf45bf8b7e) (ReplayFast.packedGroup 6 0xefc317871e942f4ca4324499d8b860fca001c99d09ee000c532415582aa37424d2c0411bcd2676001856b0aca34e46b34991942e154a4b9d3e90dcd25766a48d408b7f1b9c0cad3932c51000e0ca80030d7e26922b1cda908d5065600185bf12ba06542b28d730ac6189467c45638cb6158c2b28efb077a03846ed8c9d0622394c6ee45bf933a25740ca856508de2be44b98991095e34a421285a90d2e16fc5414973879a0f2c1e4897295f325742b381951aa126760ca895d0aca15a46d5495d8ad2065427b8dd31add141619f95d887ab15a457c4195832a1a7c4d2419587aa000c33486fb0342066c37a85690aca25740ca8b0f020214141c081651b8525062b0944a8a0b25742b483d50aca065458781010a0a159c6de80030ac625046ef8e751e2a328499b899d01de04ac7e58a7d1c06035c71d4ca18ace15942b48dbd19424a0c78882d3199e26b60ab86dd06f5267634893370226196ca8b815708ba4aec23081c292830e4c6854195800619ec32b85650ad225741ea85050006158c2b38dbd133e26744d6867b0cb64cdc65094d91afa10940ca8ca31b7e189477d92bb1282376a651c5690aca12146a549ada8ea000a4aec3d50ad2257427d83cf1b0125762b484fb1a9d118e2e1948287ab15942b383d509ee354c1ea84f70ace15946d243d580060f5427a867c87ab118c1ea85bf0d1e07042b180031df619d22dfc1c10376158c237871f0b7e0f241f6856512ba1f8a2dfc4f30a2e1192231c71507aa06ec23184f3000619641e684f70c4a15947248d2d0c4a159425789ad091a224a015c65900550f562df846f00060f542128ca30d823cac21286250c21328e0018ca30c4a3bc2651c5bf07aa109c1e584f70006158c237846b09ce0fbc33a85a70cae3bec0db8de10a4613542b0938f1bad0f5623783d51045269633e80028b7f11bc2df882309ee18942b38565199116fe1e585bf08de269426484e7004a12bc23549a589ee2692541c62d07da11aa4d2c5bf0aca159c4d2846f022a34ac23583ed005516fe2df80031506196432d85670ac6159427b81151a563bec1de80e11bb6375c651831102663772541c0030cb2158c08a8d2b1df613546f045bf8ace15942378469104618942df84f71aa516fe00185bf0812000c32c865b0c962a0c2b385691f2a3ca47d980e909721fb43e7808523263c1c7778e4e80570f2c0154dd182a200a26e4c7370bd61c7c64287e29b4f06d422f852695034b641e340039502159c2b280031b4d371623284670e2a36a60dd84f287af06d4293400380060f5a6b2c46508ce1c3c9f1445d82ae4dfa1ebca8108ba0f5c2b2856b0ad2368427c866f1b5135462b28dae88bb2a042b385651b5e2a042b585651b32000e2378003150211742b283d508ca0f24694895d92ba224c24389789a9336cc2428d7288bb15a42b2845d150313ec5404a8388663e52540c4f707ae15a46a48dd315020f5c3358a82950315a46a7848715012a0e1eb85691aa2121c5414d499b02360c3358d6e8beb15ac2b385f49a6f19bc3388d929a53119441184e707da06d43f1852692e7562423247e38daa1b642d443d58c4a0662069c6251045000e00184f70796000c2b287e301a60f5c23783d512e615ac2b28d670ace361421389790006034c1e583d70ac611bc27384bd0a3212ec6b984af09be13642358e8d1bc6392c0d692dd27a2384a1eac56b0aca359c2b38d8512f234a427384bd097635cc1ea84df09b201147464d298aca25ce6b984d309b23eba3f1c43d01a60f5c21f8e4b0c02185c14187e2800737242b480031a7a11bc069800312e612149c085690e7636b24b9c5691add000e53280d30796000c1eb85670ac615a42378d491a6e35944b98d7b1b0234a421287390d6e162c0d78a57092635fc312903d0daa1c7a6b2c56908de075427d858b1a9e1cec2428dc49a6f11bc33581d50b161cec6c18d51090a371a532c56b0ad2359469b85690ad6121c5324d4989b23ef21abc5b12251034e06985670ad237241ab8d491af537262b4856508bb11746be435781a60f5c2b585691b920d5c6ca83cf1a6d0d5e06983570a1637441eb85110b0637246ec862509f657026ecc5630ad211bc23581c10e3e1adc6e98a83090e35443358d4e95072a0c3358a809ba734f42438a6e9ba3000c1eb85691f663df426983fd1a7937262b48d6f0ce2360a1abc0d30ace15a42b28dc91afa0d5c6bd4dc981a615a42b28dc906ae11766a5848714f90d5e28985110a16034c00183d70ac616142c18dd308be11746ec94292906070c1ab80331ba137662b185c30b96379438f4dd38ac60fcc68685c31bc9372606985670ad235266a4848714f5369e6a98da59b0a121c5424cc99aa636142428dc8996b18046cb40d381a618046648cb51b2f02542174d2b8e2a11742794cc981a616142ab4cb581a618042148cb509ce11bc66481c10e3a11aa664ccb509d618042b181c301223b4a65ac0d30c020f5c2b38563258610a466484d31ae210fc69f8dd307fa32d471e4cc98ace158c6f08e47196a10fc7bb83fd1a5532d6277845f03850e9e2b585671b2d034e27b80d286af16c46f08dd1081644a2069c3d700061804288850b01a6137c2698e891f6637841e585630aca0d5c723843f12f232d21abc1850ac1034e1eb80030c0215946b9843f01a6)) (q (ReplayFast.packedGroup 6 0xdd64ae8db314ea36dc6a181cd26e1030606082af01822b041ba8c8693a31144a73494ba5a630941568a2e86eb0dd42e18a2b190a3e5c1e485f11e1a4a7c6e49425152d0dd606080e1042e083c09d8ea6818303041598a2b0e6e0a8c786805b00f601040078c851f2e0f2430789d11bf2524c142871f0dae0dd44a549d1a74e016c03d804300820e044ee81b7035e0eec0f68b2d256e1b441d589d10319277606082b314561cdc7cb8f0d0e3e1b341c082a300b601ec0218041190a27741d581d1152e05349dc818d0b8634544e84a97a5ca4d5a4e8c2b3274e14a44e893dd26ce073c0e689d493bb1cdc38f860f07921b5c1b6894ba07a390c3248135024a4e8c0e140c181822cf44f182b116d1030606082a28667197426440c180d20f7c19989dd27ba4e9c9f48b331662252c06083c1152d0306245872d01812a5e1588a96929715144a5872d091615f440c87ab101e20a49f686ec96632d6c1588b30a7db122c4a5872d0f921a943d680c1965e2a6c060809f2a594fa64a5872d13ae26dc4ea89d907361524aa88483049a1a943e453e796662762596cb2d13a54f769f189dea77328ac1e4948321161f8c2b84b378c92170c2f849dd856628ac39d8de50b86192424e937e86670acc02d807b0086010400781d12336524c1c093a7066606340a689dd19924dfa4eecb3713be277429793dc966f4f8c9dc852f16c60ac459b433385662b0429493dd066627449f1cb3905622d924e8ca2b0e7637942e185810c910cce515805b00f600447cb89df13a61cec3c689d1077a044c2e587c106654f769dc89d5068a4b029dcc1cd165a1b449dc53cd89224f061a28840a77319b49fe4b2d969a0ac459653a7967e27928cdc3a523354e769ce818aa7471164afe539d8296524a9c9d55115394e2e54f95511711172e2e5869b29054e2639885d50f914cc60e4853126614e0e89384d524a94dfe27b9506a6e3176c3e452078a9207249b34f0d8b961a3ca414c878276321c7869206a6d7143436f4f3196fe2e247988a9e9f1f110421c8f8ea6b7151429f8b94a6b3170c9abc4f9290528ae3128a2aa6ab1524a91839b2ab21e929a5c5fd0bfe1c7a599cb5d05622cca59fcb3f05622daa9a4d551136d22e64608867056222e29a2d5e92b512a5eaa88a96974316d45d04d218c6a302416489d887f74fcc562962107f60a7c2e593dc95232a441618d209a330b145194a8995120b0c68c52d9a5e216a4301829c864f0c9ca9e4bcba7e658245e54d05858a0b0c52e4c09945e4b645ae4bcb8fa60a6a5d0c03f27160f6a3b0c4950ec128f65d08bcb058e0b1451e4bcb951e0b0c68f49f797963024a7c89f6972329d45c882c31a094cf616382c916c14cb61d08cb0a6231c3c14d5309a6122972986c43f00720f62979d3af0e214ba639b8a16a5cf4b9c15682ab14654b9e61482c314054b8e056855ca5bb09bc01c92dca2fb180c8be52dd81b252b2957c27f28353e9604080a6985f0a0c9574a098b3e3e92157c2af185e282296cc2c719e54b4e16182ab140130be15682ab1475282650482c3185d4ade21f80d913b14ab601e83d8a54316c42d6920ca51f47fc21f9098a50f419c21f9156a48300e42d685bb1ec1481e64391330436456a591cb2317860b0c4f74c87844e321a8ecc627009d46fe38287150c9145f62818261011e0a7a4f0c6252c4114de0618537280a2782210c60305021082894c48f274e551a877c48f286543a608994f69f971a6caaf4fb18db60dfa7d2c25510b11e6e1c682d328021e6c9f74aaf955e27b27c2c42f1ed253927bdc6090a2210ba7b6c45120153da6825931508553cae048845508553c662888c169e23082497e805d05393c1e22883f69d33196428584c89d2b0bdc184830d21d10bbe17782f5060e4722177d11105de43ca73ac1f5053d397626f92269be31a446f84e43a07a19ec3654e3b874219b4376416782820e3c0b34e158c4a0fbc2354de78b3e19ea6f2c4f7290528fe51f89e505922daa51fc2c5058e28fa56acadd183e2b526f1c6430c21378626c8f209bbf167c2644ddd85a646fa01ac0351df515c62b893b89bb716642f84dd9a7620b92075c0eb0212048c9a5495d92ba3764248848f14e9376652284951a8531d62458c749baf166433d478d871a1e3212fc25f011e57d2479c50d0985225e44b88f29ba7165c2cf82e32ba534de69b8fb09ba31e1c7b54dbf887e10e48b84dbd8e2a28641984da58c0210ba2f4c5e90b51360621f84391f0935462d186169a9f1c342794839907242542199092907310fc41c48f98b5a23e26a4c5a30c2134e62d086109a57165c2f64d29877e1cec313871e99f31a441974ccfa77e062a664c49d27a5328e228927299432edc5e1833f17d1327613f8e9c8c9f1b042f8458f82260ef438f833306e637522b9caf71af215246b9447f8c86186220ccfc90ada15cc7d2847f0ae63e9420c83fd08163a547bd92731c2912de3948345106a1e9cabf87a4849b1c9ca8140e381c6135c32784b683e307c487984d321dd07c626f84d523b101fe03f8c9d0b1e16340f8824c993b075c0d3876f0b261df412648138b5e08b42fb93af2871069e0d381d68f1b0cec16986870da2204c3c687971c852be656080cf20152a0e2a481c927f929960a681d30aaa063a3ffc535108d1fce3ff87f28c5f) (q (ReplayFast.packedGroup 6 0x4fa643e848b129d11e623c848f13114f760e78345103d1c5e3968716a7730e541a287aca74f4cd449653a3868a24b2478c8dd08ba23c29c5c61f2bc14e261a4955092170f241e686850d0e242a9b8c5690ace266a488c5a10c2d240e1e483cd12063dac4c141bf8e5a0f241e686ab037e1a1c488535993363dac4844c15982a203a3b2c53103921c9c3b2535788ba155a490c6d10d9e2482803c20f200d4d0e164892c9d4726cc308480b8872486a2aec45d0ab917e620a880a849f020413985f9049d06e60dc871e9ce700fc2da84371d4639ca196c69106594c1e0a58376897315a42b384b8a5a716d4a8252b788ba157a949c8e310f901fe01b807ea4bb0b0c496523d878224b291cc8cb07c2231a30ac6430c2944b62da81d6a2532e1425049a3856223f2488c9111ed6268a46dc3b70772236a74ac3c9079633ea4d9c3c90796189424e8464914722d43c688a2915f22bc4d988b485df3a541774a37864a08224cfc5650ad215ac51b898692b722fc22e88cc922f0f2c1e6891708ba256a485c90b1ed6267a88bcf6b120143be20a898088e72e1423950d78e5a15da81cd18105ea476a7f8c3c9079a48f426692389f0b1e3448549b39f0a26ca7cbc3cb079a4fd428f81b50e1e0a727c2c53113553cc67f890c8916309fc14e48af915e14f42a489a6915f22c429788ae926b432406a904e925f0944142492d925e24d41e7892c82cf027c0b34f0d820219c40b24db78aaa27f2690c38f26852e163188b849a2b0f84379937c970b0f241e580cf08d922ee45d82c3055621b245dc869056222ea596cb850da62cb468a8db709fa0f241e68e771e1a412469084d3080248da690c3c91a413c3600e80151e1a17ac03d4f0d826239b273bc5a50cf539b61e483cd1cda0ffc91b84d5222d39b692e84d5225936de27c8db69c87482420690269b930f241e5862508d936de68a85a50cea0f346db89b5263d36de2d2867507920f340989049136a3486200923e9a2b27f468a89a70a6625ea68ac9fd0a7e14ac4bb4cfb8c4a1192596cb2d0da5314e38687f8970b1b4c50f88a9165b0f3c4554a1f999227f4596813109ee2e1450f894e970b0f3c1e483cd12ee25b44ba84ad07c2314a596ccc9165a25b44a78b85173713dc4ba4b8593fa25dc2d283c9079a12b41f0923720721364206923b1cfa48e2596c9fd19920f3c50f4a3789ee260a50fc3cb079a254c4ad8533082a492c25684f712b127f60a693f4931b152c29989aa90ab0f24908840120611b4e45686d30296053448f898f10aa264c4c6893490ab24d436989fd029a263c0a5891f13320e1c42a49fd8da6222449a814b036a0ac416488ed132a1084997498d933225c469c853919f633244c04905819e4a4a42ac3cb0a5e428490c843912e11f1e4828f6b13191b4e4cc86d3072a24d2369c5a50cf64fd4369899309f626d491146d38b4a19ec4cc93f5131e14bc91387270a5e1b3c374916510aa0c0c3d587ad1269172e09989428a0f1b3c28387230cd61ff4ae44513a7162e0a1b1d28927e50c9e0e8942a85cb27b41618bc0827f2be414e40c1827e53040604159955a0b0c4dc40c19f2e03047b293f32512172c09f93150c06287c06789fd04ca047c1df815902760cba0acc137064d04fe09f80c105ca2be4997827f0b9e28aca2e83c92116287c27c85f10da6095494489fd26e6402c1df805b00d20f7c03d80430cfa056459b88230e421cec7c284bb026e1e0493f851306c61f1c53c82c31a111f1e59687c7146d2cb668182c314e528de51b921d0a8a2cb251bca3714aa120c5224a37858612442458cd68f8f51849838ad5158e1f1c2ed81c9146d056602d807b00860044140849d0c8a05625abccf705862982599ca55058633aa596ca890a8215ca54bc1d12b592a2652d82c319e127762a78afc8da7030409f82e515f24cbc9448a1f145651744fe93730b9e402c27c83bf00b61b4c59b849d00f60044020804302b33e5c13f93b90aae27740c98158946f12443e446d3827603041728af9143e0efc09b86d30f0128c61c38d6c8da7030409f8a1f09f20b9402d807b0082010c57c932f0cfa1cec5d2827f0c8a53740c98f3107f64adc21e90c887f748048bd82fb24410b96060813f143e13e402d93f30da64b141fb81b5035a01ec128859900220104021813b07f619d41728a3104fe062a518d2c504a20eac4a14a1fa6c24fcca83413f827e4d642f949fd801e3062395c6d11ced04fe06083bf1f2e016c09f93f30da6541c1fb8e6d036a06b42cc829b266600440218b2704a20b8c27c84f7094e49c433c8e10827f04fc39549dd823e57b2395d36101822a4c57c806907be13dc395495d9a422e12395c95d09f21caa4aece4914611cae59393730e562e6c4ef82c916c91cae51e895d0e56275c4ea81cf271125765b38b57068a5682395c1cd05924e245ad42f185e20c2417742f185e2436c17990ca85e30bc418591508da74fcc736829e86eb1c7c28b833286c7435c11389fc827f0304643900b262a092c9b09289023e172c57c83bf1f2e01a41ef8131027613e427b813709ce4de40e182d1064e28f4395813f12ba0dd209fc13f058a0b1c2eb8a2d143e28e489490ef03921f144df8797029a0d8c3698a3692bb1cac544895d147629341a485db22021354902495d85860734671849126e1) (ReplayFast.packedGroup 6 0x15da2d0c3c912a60ff4205911b026240fa2bbc5a50cea008c4b2897f0aae25dc3358577095a2e6a2bbc02307920f3491d83fd129d145601182cb07960f3495b891a882f169433a83cb07a20f2491783fd082b008c4a743d180462594335897e876b008c16583cb079a117448d402385960f2c1e68d39004611bc74a83b509fe117448e8471122d0ed61da80230b4a19d428a83d107960f342af8415087e15dc9268417217115de1e583cd09a6265a20ac43300450f4e1ca892c87a310cc20a4023876a14541e88023076a0b2c4b285a507960f3433a84150aae11744be8923124e1b34396866b07a5105e26a8185223d10561e583cd2496134c92843d180460ed42d283d1082a19e4145441587960f3420a858109a6492a20ac3cb079a134c921428b879649242c0925080470ed416589650b4a008c00a83cb079a0a2c1e8841508ba36dc33a89270cd602d420b441585160f4469c89b3076a25942d28675082a19ac20b8023002a15dc50f80b48aef0f342af8581030a4e0a20bc6830b0210e43404415935610544c543d18a2a0ed2145c3b50a2a0f3414583c918a50a2e1da82cb05160f3c48b428b876a0a2c1e7895e8517159c69c83d11b9206d41e48b85076a0b2c4b285a50046168400a83cd0e5a15dc40686750aae1fe427e867f0e1a3dac46d8911082e02d436989271242099c46e866b0eda0a2c8de46d38b4a009c1d2952a882f105c2698683887243221e8c6830da60f444c246ab8d0e0cfc35543d192ca1cb41da898b0cd61b3c1e846d392ca0ed420a904d22391a0e4d38415130d1a061e68ff08a2b24d42a585151169141e8fb9096882f0f2c1e6924b0872430a1dac99907960f34165891f08ba263c20b85a50cea141c1da8d391366260420a888908ee16044da92488a0f105c165891f079a0f2c22e898f0a72008c00a815b0abe3e5a20bc2cb123e259439183cd079611744c785391326155c1da8717101e20a420b9408876b169433a83cd07960b2c48f845d131e14e44da83b4882f0e6c49642cb915625cc1658507115a105c6db898f0a721f1c4b287230da226d43718851107a4e8c3554417859622ac4b289730e4626d420b4509a7764b8499a44179326151436883d38dc6214c40a93a687a315142198c152b350ed645685a107960f3492886d313fa10e442782830c2d0b2e1da82cb12e625944968a311f090ed64b2850712e622ac16588a31b6e0f441da892c87a3152c33587230da21a14343904d028a0f421dac54b0cd61c8cad58851107a56f419f890909ee348448342cb859622ac28383b51b6e22a21dac3c9079a3dac27e42cb87920f347b5830f115625cc2a589650cd61c8c36885a50cea0b2c34286810d0641344318145076a155c1e8c3d1213a4d7a1e8c5a1082a3a8c48143b587920f2c928923f082a105c1e883cf0ed20f92165c3c9079a3dac9b888ab12e6152c4b2866b0e461b442d2867506aa0ed42d083cb0a124c7c928843907a20f4c219884f0dc6496421086170c220a0c6f1884b026246f413486352446498c8c0876d20920e1c1458233059514261e483cd1ed625cc4b288ab0aae34e44d98509133624b420888908a13152c33587231a42260c28487fd109656ac4964d218a961b4485748ab92ca25cc39186d107920f3473688ab1b6e25c44bb866b0a6a34847b58975215f1ffc84ec7fd10961b8a455c507115539b64b2897312e225ec518892c9a4325944b9878d120128c636881cf1461263685987f30ffd145629489fd1319141e4b289350a2a25cc368838f1a4225dc4b893590a0e2e6a690c973071e1b440ad85150abe24d42d2867512ca008c00a8d21131e39b47cbcf97016a0f2c69c90b5136643ba7cbc09f111139b64b9838f12ca1c8c4c981c9279d348639183cb079a19ac928925f0dce10e426a926710a525ce4bf89731331145628a86d112fe4fec0ad85a50cea009c00a83cb079a266428a86cd0a3e04244da85810202449c219911e92e70f3c4b44935926a15442a68998926b25fc2a789708a2b4fec1e583cd12e6145438689350a3d25ce1e583cd0e06160c28f4515a7f614549fa893582b6169433a8965004600541e483cb016a24d469c89b312e6222445088850cd616048578439087e49224b9cd391366160404f85290282169433a896527f2514c3b1885312e626643918d2092e70f2c1e483cd2a76262c23b90af09a642ea49ac5290282169433a8965079225fc4b888810e460e3c33586e7038a21444b9883d09ee25d42c080d90d0a48d44a783ff0d4d14569fd815b0b4a19d44b28023002a0f340d493f9016a14542c58e6d12fe25c4440854f0cd624d4098931e9cdb008c00a815b016a169433a85a10796185c6f18e6d013e50047cb827f214210dc84e4e6d911221f42a68e6ca80324b415888e3079e23b228ac3c9036e4fec2b785a50cea145438f85811a724a7c4da8e2123b221f492e88c2a7f70f241e68c52a7f30e14496535992ca25ec4bf8971039235b288ed3a329f522a61e788a88f8f25941e483cd0f8d3fc67f890baa16712b4a5f47c78d0a1a1c3e3504d87920f34342868726b1314e629897d87960f3429394dd0a3d25964b2897c932f137c8598185223925964b289969fe3134c8604965879e2592736c3cd1cda04c4824840d08023fc281dd03b07fe41329f6c04f08c9)))) (q (q (ReplayFast.packedGroup 6 0x1b4e47288e1079e23aa35ac1e303c20e9498343c982ae0f22353c6ed0dde1baa341c2d506fd1a062e2823b2625169627393608b431ad435f871e8b3702349bb45798c7a191477d45778c4e36f228ac68d0ba113960d681b5031a063c05883a8891f1cdc364864888f30e545804473802a1b5c36d903c879b189457343cb8392071c0e28a388793078c0f086dd06fd0ace0e485470916027c69142af855e0aca1e1c5610a410ed61ca839316150c5e5c8933d1a32276a085cc091a0a2572013c40107fe40ca011c5b107b500560118317004e13ec00a848f0795009e013831707860ed40858023079204c409d877b0d8251621e5c49311290f0e01183c900d237ac364840109c90c5e00a934310f9009e01184fb002a18d42538b8510f10076b178df6802b24b418b83cb07920f0c01180150bd637ac013801d0b3613ec1a891292b9d0f2e1e180270046243444c84f909f626844d78d150aee21e218bc3c300460f2c1e6813b09f213ec18b8479135e1174239838312490c5e01184fb02760f0c00a810b079217ac3bd912911ea11bc0858841072a0c5a1e1d29312c2008c00a906508de24b40858969072a21041e14359a1320ffc84843179346228200ac31706b224b42d0887d002a007403d83b50a2a12821e1c4fb12bd0d6692e8358876b042c01183c91bd61b241e1901e86b3009c45e88691186008c27c85151196233c4968d150b42231a18bc027004613e427d85a511a222f446588c9119e04343448569076e230c08583cb079a21a468a81cd076a231c6e480bf036a231429f85791022203440787f50f221d0c41490b3062e233422e8527117e1b3446983590e4e1ba22d2c01d004e166c10486810b4a008c1e686c30d9204cc415468192ae01ac44445a58b4a497443e45a58432042c1e48401231916865c288ba8aef2e144c444ff84fa3f72272c10b0792102c8f5444fa03e0ffc81443d3880210348f843c387fa408a013c3d3004624b408584fb004e257c4ab957b12d1009e227801d002a01ec1e180231be2113c99c862709f61cdc348834f266e044c1de810b0b4a009c1e4930b262e1c7c171929d1cee0d9c2ad88af197643fc18588548787009c00a810900460d3c09883c31be2113c99c8b8509f64cdc49683c90216169401382e309ca39dc65d84d30216264c4c0927d11b113960ad8027074a094459684e1a8ee0a12227c023069e1a4473b844887a725842278023069e0f241e68f6b07a611e6085802307920f3409889951352225c8f686c107fe48121e9c023266e169401383cb079a0f4a239c10b07920f2c42092c108de11e42948d64889f008c99b834f07920f347b585a5004e0f2c4b083c313520f4e22e82e28787042c1e483cd23da1004812428b8d1242ca0cec4fb0951042e496847309fe0f4c1458b85133e0f141e18335004648f41e583cd0586231c27c84fb08fa030c91c88cb119e23243798d150afe22f440686910fb2113c37e86f909ca13840ce84ad0216256a239c02309fe0f4c1458b85078a0f0c434888509f213ec118822f111a22541f084730f910f4e1e9851589f6008a1e9c28b170a0f141e184ff00460f4c93885152686262427c8d6b0aed14565c284ff24e2008c4428895113213e46b59547111a145443843d385162e141e9802285170f141e18023247a0a2c43684fb11ea23b41da83cb079a239c29f88fd0a123ce4478428b91ee0f141e18023247a13fc15884f909f6223444a88892716221474a888108de14fc45085091e720a2a2bbc90d135e4f0c4d04515a7964df227fc4ff004621f427d934311c625845c283d289ff230c1a1892c88931cdc2f586ca882b10348dd43d38c4e12845a243d18d220cc21dac49127d10b2e3939350837f00cca524023804625fc0df83d10a6a1452145c3cb079a224422e8874837f0f4c27f85a50cea0ed41e889650cd606fc2bb828b082a0b2c22487230ad6008c1e483cd0dce212c3b686850d0e445c01189748aef3f042c08fa885970f2491f8581246906fe1e889650cd61c8c0df82cb07960f34491890b08ba269c36786e710a220f49d195bc89ff1b3c28a41bf87920f340df8f6b0aea13f20dfc965076a0f440df854121ae204441e84ff0d0e56f419f892c89ff008c48044178d0e0cecade41bf936a0f441da82cb12ca0f2c1e6892708ba26ac29590d7102220f49d181be882b0f444b28577082a008c4bd841709fe145601182cb07960f3448d845d12ed13fe4b283b507a2150486b8811107a1cb420a84ff0b4a19d4011896507920f343fc867f129e155cb0286a6882b0f442d28675004625941e484150a2a25fc4b6866b13663a2c7104515882a0f442d2867500460b2c4b283c907960f3448d897f12da117433589b312ee3a2c29a85812c0d0f460118970876b008c4b883b50a2a0f422bbc66b082f008c4bf43d188de105c2d2867507a2111c1fe857707920f2c1e684fd1b8a254a2bbc5a50cea0b2c1e684f70aee25a448b8c6f12b115de4b2866b12d10f461e483cd07a21364269923687a30f241e68680876b105c23785a50cea0f241e583cd076a0f442bb81d30b161c1c23285a1088e1a0691d84cd247d1686011896c8aef008c4bd8023076a25fc1e889fd082e11bc2d2867507920f2c1e68541247e4c7c92f844701fe168474a8dc51352125444043b5876a) (ReplayFast.packedGroup 6 0x15b636093f0883315b4a85841890cf08649db48658b8a17ba425d51108610f762d6803d07b9211e1a493d8907729c42a08a868fe7311c67882b114b51d0e5c4852f170115be00b807a8adb1d0c2b6856f0fe636146c685351ae51fce3f985410a56361a3f9cd790a5e35c23d6c531160214bc57d45318a6215246c34743aa1e10dc7e4843d1f11039e00680e68df31a3434588e48d5323d42f388e48b471a24a5f43138cda1b82012c54518cd008615882c3167100769f88df12505006e3a18d4903be006c2f5802480371be4189801b0da6078c0ef8021051244cc8ca82f72309006e18986b5070200744a2889b12c6006c4d884911081007635a83810b4621dc43d801b11264f04241887e803700746a486f903c6006c2ce849d09ee04cc09d83f92bbd168e3d685a31a920c4c00e86f903c61aa4099813b1fbd1aa635a838103be01a412185d30d521fcc49546a98ba61a1c50e8847127e1cec354883a908f174c35a83810fe520ee35a838112921fce0e58a1a8d531ad41c086d30cda1c8c354883b10520ac449f87f3093a07542c5852925ed1eb60f181df06964c9a2d1c86f0da60ac447f43139a92078c0ef833529fa17ac99385a306260d1447f45a3861e0cec18943c9861a439a189c90f066e2512010c1e303c2467489d82f72355007600e8021062625ac2438950862711dc23e894c82cf07142a881668043220c00e887f08e221ea00ec6d3003a0c4c01083c9056224fa1e4c84b039a1ad41c08913079224ec79c894880430c4c010801d10ca224c43983c9111e14c40a186b5070221dc44f873518ce501c182933086270d5401083ab0d6900866a4801d0d6a1b4c0ef884700420ac42d1893111aa24fc2b5861f074a244c4a486d10e4e0c4c47f878d128a17ac6d843138da60ee40f181df1f9621a449b89450d0a4b5c6414021908e1ad436981e303be224c43b886b05560e944338873113e1b44010886f1f9621a4445889b0cda4f72010c6b507021b4c19b82d306261eb200ec01d0041168e3698287055a22e2010c5a70cf60082012c24303be36c4642402183c6006c2ce80251c2200841fb8e0d110e168c6fb83ff10f625344b388a70aa2027c79845a38b46378a443c02503c6160470845f9a77a17e200ecd49003a21fc43d83cf110d007637c81e30036168c0ef859d1096230448f8de307ee24ac1218241025e007248fc6b503c627ac9e948c18da60ab44604075836e06bc03a406380c6399a48ec1570dba512c263837a923723c40c6460d812e1834131491983a24c640c54917a2d20be48a44911819a00a2486c1cd1ad9242e1bf81c305224d32412c2bd13ad01c604580708ed3013406d882529310fa63b483e886db0db41d546bd8e2a1c1c36546b38b8a077c35e86b31df6182c2d449098b8a08ec2f745c78b8e33f2377c6ef0515241e1a28c64802b00549744903802a4b62480c01527ed23f600a8a088bd300542f448f9802a26923f1c0150fc51f9600a87e482ab00540aa48f7802a333a47ac015142d23ce00a8c8891e300549df48ef802a38aa476c015191523ae00a938491cf005481e48e5802a422a04cc015013112be00a84ae91c700547a348e1802a3cfa46ec015271d236e00a92f091b30054a1248d3802a4f42426c0151099234600a932890b3005442c4861802a2182467c0152595045e00a8116919b005494548cb802a4a32014c015005116a600a85a89193232413593969193450c137906e918f1f4c7b48a351e811e163c29074918b1c3c32441b9836e06e2284c7290a1121c60e488709187133473945f98a7217e2178c38105e122fe21f92dc806b038401a47b388721eca436c03f1cbd21560658c7e84232154108462b8c5621b242ec5a710b91a0e0a78682917b00fc89648bb8cc223ca45ac0cd1c2922ce3138e74915f16c46f048ad8b6a23e20a8c56d1a5101ce0a8807289ff022c27f48ab80063a12454c0031c1522960018fa69147000c7d148a180063b8a44cc0031e3d22560018f429123000c77f488d80063afa444c0031c8922160018f869103000c7ce487d80063eb243cc0031ee521d600a82870da64cea370c7290dc121c639393ce90db181c952485d8d2a2172431c72728791dae32c8e4c83b7076c3b54855845223ba427c383183d009601280130211212e15886d28d6b1ad4423c2691aa11fce36686cf0da257aa3e4c383066e377235ac6b50f921b4c158886a8d6b1f243a185a30d6a53f442385a703c6575235ac7f3072a212c369884f0d6a0b4c158834b10dd1ad635a86d3056221ca425c335072a215442781e10da6077c42582f7227a0a2489a484baa4a1e9441487290dc2212c3724855872a0d4436985a703be078433b88551165212e0f181e10d9a1b441bc89188f931d0c3e4884b06a2218a425c84b10c521a60f181df069a0cb2431c9490da6169c0ef81e1128a19dc42ac66d232e0a248db484f8da6078c0ef81e1233e0a248c3484b8b4653f4423c5eb0c2120ae0018f5c8f9325243e488d512921ad41d088a48f930e3448947438da61f243a188c08fe71b4c158889e8f931b4c14382ab11711f1e01c8eea8e870ab443b47178e4e15fa37ed14d22ae0bac86946f98b4e19ea379c6c9047d1bbe3f988468ddb1a244c646d38da6077c0f092c51a911bae834826f22791b9e135827720fd)) (q (ReplayFast.packedGroup 6 0x2e4022898f072d1da60da81ad031d0e5e98a932f036a06b4a2a818e84db09e4130826904da1da431383968ed309b413c826104d256fc1cbcea51f0509d638687030d9509b6130827904ea17141cb864104d202e44fe80cf052257ec799826d12790e5e13a85c504c20efc13495bf1826223a13ac27504c209a41cc83971ff2458c8b380330b5a08cc3b4915f20164be498a825d0c2d0e5e13a82790732264c13086270c921cec7528269072e02dca60800d13fe508c24d905f127927fe1df83f920164be4067814b133d0e8e2d6876887335514204840b20010e5e1cb83a315bd0e5e1cc839715e926ce0bf8175038509b613a89b304da45047f9913f0866036ca4d49b39ff245844d980db0866294a4fec6270d6a4cbc48184210296229a4f5d2bb0aad26d64be90d2935f4c5425249a794be29543358a60904b1cec24d42b98c86242213cc275131e09e215bc825056e0ae451649a5a426103481649a399b60af4522499f83a21e024c1d1e9061a43d21afc35f13051a06340823b266e17c213ac26920be09d24cdc40d1fa920964128b5a93170b6c2d4496792ce48824c1d21d086e485a373d20f080240ba13ac26b04ea098498a86e71e6646bc4c192c5201646b44c58ee50c8624f41fe844714860af466c498b8c6a00fc79991af044e16e41ff86eb086610dc8d894552365260e13a826b04c24c5413484a3127a260c7728c5108160ff480692732359260e2048c5085771ad44cd4261857609b44cf82611dde26bc4d389a51fe50aee4cf82611dde26bc4d389a284c30aec4d7899f04d209e4130898b05450aee4d78983057608f4a1b899f13fa09b44da8eef1fe610044f5913e93fb26bc4c182bb047a50dc4cf8ff90802457c4f5c5c31c4526d64cf826929d209e24d9d161088e457a1d1c3a319cd13be27783f48dd716b47b042798dd609b413c9062935f567c4cf898304d226bc04d8eef03b226d44d9826d228a10347f949b39366459a4dacf83026a049449249af933e26bc4d389b504f210347e649b5933e26ce2068ff8936304d409281c2935f459c13c9072934f04ec4c142a5945e0a9450049a18b5a4f5c986499f933e09ac13a898304d20a8c4fa823d0472269c4c5c63b2836180c8be80931315267e4cf826b04ea3bbc8da959f081a2684806499f84ea09dc85189832b3e10344cf49ab869652524d4d4c11ec9267e09d8fd493330c74a4a4983931e260a130c5c50d6a506c3018017012609842d492750dae0dea4c4c30522d1260e4cf89831312266412489a3934a3fe24ccc99f130644f4137906900823ab44cc499f930609ac4d1899f134f40344d2c26913ea567c321840b1279267e4d1898304d61b9c13489f52b3e18ec321893d133e0ff48d649a39306262412489a184d61b9c0208ef5133309a44cc499b91b20df24c1c2a904f209b413a898f20c6260c1e082691dc2266c32191432b620ff489f899f08163fca4cfc04124e644e405b499b931209a41368275131e3a8413c9063049201044ccc137132f049c4cac925016d264e1348618931f09a482f498d826e049c0e1498b8d6a179c32088a70b51262613482a29307260c13a826d04f244ec7779066930f23c40e1498581de00a24c1d15304d609dc8d18eef211d25863f1896093032844527833f145925fe0aa85228a3f1f8c28f497d86020c148bd43d187a20cc42e085ec92f7281c1558a388a4b1c4c292497584ee25d24bbca47056233724bac0d9006e3b544b8497399c20cfc6474971806e3e924b6d157041e463a4b5c217044644da4b4c9ff145a0aac4eb4967861a44224b2c8d305c1258e42d8df10b8217c24b0c6090861146e28d81b892bf1f8c292495d89f617ca4adc3bb08e61c7a4acc95906020ba48764959a1f60bd48e1495782a6053c014494d8c4a578a02bc045024204ac492894d016a05b402b4953835a4e1a4a8c3bd0226070a48bcedd06f11b661a693e0884b40d406b922085df0bbc48b90ce87af109436c83d708d91e86a0487a12601096e12d8153273e0a724a7c225044e41424a6c01b124a011446e80b4929316d4aa0406180c201740e1466581f619947db413f952604fc56046f18de2133426c912a8de31bc48974945958252541a692a2927f024c0e146558da20e3c541442d885a10ac30485228c8f19d448586550cae18fc323871e92172fec33a44198832242a031c41900c51ace20c86b28b8f10642e34579883215e22d0c4190b4124ee20c8fce926f10649a2493588324d2a1bac41906e90cce20c8332864f106419340eb883203aa498c419252924b620c94de84bf106412f492b88323762317c4190c5d163e20c858e8e031064380492788323eea3e0c4190f8123b620c88ec924b1064af4465d88321972491c4191df5248620c8d0c923f106481b491388324cca487c419215923fe20c8ec891ab106475d48d388324ec2460c419285503d620c80f49173106446948a788324eca02bc41900ad217e20c885e913f106498748578832215a430c41910c1226e20c929e9127106495e488f88324a5a38fc4190e3d070e20c81c291170cd471c48878832197496a48838832018c1fb47ada8621eb243fc60304fe0984306935c90f7016411d936490ef16642f748738ee21d04762486f8d923ad2434c21b10d121ae02c823928e521a62068e3f107d) (q (ReplayFast.packedGroup 6 0x76405d898f265e4b140d681bb04724e4212ec60306d60efc3208d6511aa17c20ecc08b04d2076413483e30c5e02ec13482a30bce567c04586410c86006c2d482a50c0224d412f825d09da118a317c0bb04d20a8c2f3863b0c82006c1308e2706d2180ca0d93992b1a16a400b8825125a1a54105823e84d7102c421425d811602ec32188c90866102c21f8fd8811702ec320826104d6022c2e085c50c5d022e1348261017609ac12e808b0be118be596862e84bb09a413080bb0c7609ac75280b30c82006c2f585e7143e30ac0d681bb019e097409e823b00822e149628d1911e509762f385eb0c76190411c8b85258a097441287e509f930ae1df932f120613fc2b884fc943f3dd432193d329fd09ae04d8269054609ac07081e703da0af60988e4484d709a41308a1f0176190c32082611eea09a477782a31cda162c15e85e70bd6567c31d801b185638fc1354c2b89fa13b46154e6d82fa53fa596c4ff25891ae639b86b912b60ea2045c627077e3a9405986c9165a39b4045932e9cdb032c4a98e67808201ea596c3bf165a0a6a72fd31918da348a68cc25d1a3216a2726c72d2646510a722c133047d38fe24182a49c5b2d543688b9e9c5717fc4984e2391b20dfa705c08d08d934e670684011fbd348e2e2891e84d745ac1359526985720941d44b9b985617b23cfd5bf1261022e27f808b0f3e24c2596c4ff126129c636b86db0bd120961dd871f0c43224c69142778dae0dfa12fcd3907fa232205dc269104a02ec151411f94e2097a05dc269023e09dc0208261017620943104a1f808253fc05b817d143d18867c194c1010e04dc09d8951139109de412959f1736047c412826104d209dc31086490e16389c4648409165918865cd811f104a0984134871d0c4228ac70583691c4509de08f826904c2209413b8e271c16047c134827717361914a60948309da17d2713c3690c06388eac6898c84ef09a40ecce9d03b109be21990b483b309dc135826f03b109de75082771c59184e49a86129c2b1b74a6a4e0b965a0ffc69c4e01926a1b7a69ccd3904d609dc8404de19c4e554c1fe916c9bbb15e433d4dd9924619da08fc82504d2047c1514dc982e6249449b800d016d2a0e951936093331974981411f904a567c1248243023e006c13082690752530454194eb11b2266448b4b2d965a09ac13b9084932704e4099818c823f090c0f380e1049220947778b9b04c209a41d783a902fa05ccacf8993201626649b0949506fe047c462845903850af6ab782bd2ad932de6738c8f8cda3392512ccb7144a323a541c26129d62a0a462c7031189371603183f89b6f007c0684c1f80c2080a5cdc8250551264e4128ed904d63bbc20a4849913e247a282c6870a0920961308825173621244c7862704da01ec0208043265e06b40da80c1262a09a415b8c1f13260eba5cdc82517362126412884897370adc4c78b9b25892a0e541827704de2cb469c84071fe536c6632871e9b0f1c341b3832e9ae30efc14d829d00ba352249cc05d041109b600b826c85f345748a382f92199186e49c840d0c3535b65ad8b7d27262dda6b2c627050e1b4c1df873711de1c7a6a8c56126b9352644f82089a7341ac137913e83df07bc5244825904a098413483a88de3136c3784d298de2137c98f4a83aa6a09ac59694ef1f99264ea2a818c9303036406d8fcd04d63f42412c993131e4b14997805d018e06b40da93150c4e0a1c369826104d2260403c80b7075e23740c694550c92209446449819326263c96281f503f24cbc02e80c7036a4c5431382870da60efc1308269075e23744a983511a520d9c4c08645094213dc54149819326263c96281f5262a189c324873b09362e6c4c04d29931e264c96282870da609a40fc88d9122d348e36b85a884db003413642b38ae21a5c2d4419f833e0aca4c0c2610702260415e8ce119ce339463d81cd1861260651689811082292a37bcdf7081238422bdc1cd121a1bdc2bd4d218a6a344a68cc11909f90dae1b583a8944b1e346ac4a1594f229dc50a878d1449345e29585411a2d20ee41d852b0a5e29e2686c54126cd34162cb8c4699fb1f8caed4ccf89aa137c8624c8b8cba322607a9302990b4184269905c9907136c26f920a98ff136487f4c6f98de3fb4200911898df10341ff8fe698cb1a6434a85a898a7182438f4c478b3e1a7260fc8c9183e09ac13b84092109307e7138b2c981301040384b9ba62a402c76c826b08292e467ef840d1bed2e168be829a9673180c2d44b2da28a09bc8394afb927603f2543c0350ced2a0e38f837f11a61a721b4c3690126140a538c369038528e635d86c70e3d1b9e373840b07fa40b251bc2330dd528d663d833b19c9266e4cd90a2944f407420091de943f049c4924a1d9c0210347b34a1b944e487c1ff920e942f00cc2d6953e882b285c20a900e942f0ffc2009012941323bc3654a07814602844e049a5824604b40e14027804e26924ddc9bb213127fe8f0843323c517d649a8616874f17d41d349fda13e036406a902e927b173451b43c382fe233a153c1e701c2234c19489350b510a9615282bd054e30921cbd1e1086e479213cc3c30ab1045e0f380e10386045c48f426d803223ca130c26104da09a413c905f258909e6136826104d253a4adf829a84db09e4136826104d2264c3138ea5016e) (ReplayFast.packedGroup 6 0x2bd27fccff907f13d0e6738ce10a5e337a655c39b1dfd298e655838d1a3923a618488e892cf259c8b14a0b95b20e6c1c28ccc84df09bc5058f4288eb11d42468a62a01b10cc21f8ccf20b14006517848119d10bbe17882ee88f311e467b83a115c111e61c98478965b10fc5964ff9a5ca171a7f9d04b08d1282e2208a0a9fe306040bb81c29fdb180424f417d82fa05cc0e14dfd85c6575c3e040f381e637f2694c6230ba12d9e593929b05451bc63788d288e171c6438586ca8a0f47dc2838437212517662ec8b669dcb022c1138ba08a37146c772498fac32196c07bc0f701e6263c16f4fe798a610ba7eec08b044618ca629c60518a51826302860914713f661fe911885e70bcc184914c9fa316bca704fc19f82491a6f3cde70c213f3e144807e9a93243c6a44fa99f5218327d6c54715e9347e7d686108bb3176c2ec8d1e96cf17645b34fcd88a252747b24db1877a36c27e4cbcb1f453f0621c90be86c70d8ca114fbba0f210e48cc4fb7ac123dec38f4f8584aa3e127d6c5970bdd3ea6a1187d28a87150c2a08af494cf00e45334fa78296024a7d2c05b14d93e8e82589ad294d3e7649a861095b32b64585838715c53e5e3f794709f1f477c1ff91e69f13505c47145d98bb217545b44f87a5ca227a7c2c2010b51194663288ea83b719440ed4b07863a234c5834b2381162c8a3a3c8310e8e520273ace75086e10e48384e75a0da11048b946998d2a1a6447249a18812268250bc3ff142d25d621a897492b71cdc4ad48678096219a5e6c1132a85240e00d890280ff09cc03f48f78d6a23da476c1d111d90dae1b58bcc9b6b17fc30845318a8e14c2355c72f0d552406a2e890096ab15445aa48e1811652f242cc01b11c118a600d8858859b022c1664217842e36d21ebc6631ce9096e31483d6818f031c12d4f73807e50fa436c08b10d92156088885486d309fc1b4489f83ce227a687c1d11a1d3c362b492ce9c770e8478641c983924d52719c7231c7535861c68e328fcf0e3c3f34b55871e35823bcc2210ef127c65e28b25058627c2583c01b11ca23442e849cf959a2d54583494b92964f9a1bec3070612440a0a7c14f06f9211e14489ce8683211c64083411a0d3cfe9738f3f16c102ee05d94589e7f276c1588b3492d325a415682c3184515be007856e9d2b0b0c66b4b638cb63a52597cb63165e2d3479f8b5e9ebb2b747ae4f679a3a33c42a58d029ec31ad446e93c69ebb51846734f4784ba077c1954f4384de491421c90bc84df10f41374f419e820d141a18b869e832d741a38cf49e7f11c4ac5425f8e6e078c31d825e8d7318ec32085c50d713cc6100929a9c5b34241d08ae2950338b454045bf8e4616fa475d5cb11d528d651a83372c2532667988f39193233d496d8afe9e730d1419d8c7c9e63362c1a28cf0920f1a1c48349fb96aa2c542a58b0693172e4c4fd8b6086fb1ad44c5837c9e3f2e6c0e14dfd81ee070a6dac0e1043237f210bc21701c134c65c1884116b932ce81382332411207600f815310392ba639b86ca959f2ba41a08ace96832da45a08b4d0f1a2daa646c9cb0a252e766988cb31a661e346464b558a9a15446da4b4996922e7c5ce878d16a93bfe0e38a809df70e54540c729150128965128d5a931709644c5837a909f213c9964ef58cba147a775c54119ed3b8e2a28ee28127024c1334acd8aea50bc5664ac995ba2b22772c0f506652b362b985410a862c02155c5451dca151c56682ab15493b962a2854715d53b8e39392ef2b353b767c781ec9dab1c9c60a857c84df10fc1374ec98a8a14fc6844ec5a086103492b4ebf97820d145ec4ebb8cde32ea756c8d10e3d3a8e1ff920885670acc38f48458cda21149dc4e27839e12da5e6ce272b722f32438c38f10e112de1ca84b69d4354e416e4e9d9cee3fdc10c91329d2b196407e4e8b9db231bc18380269d0b189c4fc4e77841e089411190049ceb0d9c16f4e73973626324b6c095085525ae4b5896c9cdb2dd45fc4e01829a3802722c50d0aad38fe1cd88408b1f2544632858e9c0306dc0dc814b1c01389e1ca8393157d36fea2584c71c2908160f38205113f038444f4d97978221045ea4bff8b8e37125bad59517fd1bbe5a78b4316ea2dcc3778b709a331cdc9a74d1182aa1482292c1b70a4930ae1be814f12ca0de2039c02929ce01ca5cdc1551b2d2cb621990b6954715245774a9985c23b7a533c03d20a51a5e34b85d0940b36fc5024a1f94ce47f421f90969433189c50c45138a262d724dac8ef12b5263e1dd81c2930313e4b0b497d95462a6419f8a9a8fc31f84205840920511e7e20585b50426531235cc3bd0b52319446995d28c5f2d6c19b8b4289df005c101439d80c613bc0e142658b821a72131c09304ca098c0a7862711e50dae1c8839d073e2baa15bc5ff0c2d0aa6a60820a817726d44be8303224d02ce49280b2811702ec134808b05520efc152cb9b18261e7a130c5e70c76190c00d85a909361804411425f91a6239a12ecc65065d07666329378811709840ec808b0176190c12e82b729d64c543c4825e84bb076404580bb0c8617ac12e92c5119208e411d81f520fa2604688425d84ba04cc134826106d209740ec83bf02622694148823e84bb076405d863b0c82006c1308269054a097499792c50376032c2e2932b1e2e0a9c35c8cf8854b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53b415582a327e60872293c7e30a4d085e04e87371be2006c2f585e50c8618ec27d821f0c1e23bc4da89bf042e315438f84f90fc6155c50f86ec937f087c04e85eb12330a04962869992d2252c1e78f3e843f02742f58737144e1adc2fa409d843e26fc1238699013a087c1238919020a041c569867d113a41644a58f3f174a426c815915d25420f3c7324ad3813a2464083821f048e18d40c2818329da01c4962867d1296409c79f854b167e427248cc01b013a26fc10f824703a2254c84a8fd5233631b448c8529070253b45a092c116924a6c2c087e112d11f2604587c8944f0efc15149dd81162c924dfc21f113a0914513433b86760d1419b8c9e934753046e2498b93462f424becccf19090cee640833b1a0d0cf619e897c86830d044c546998d322d2a155c08b1641027610f8247013a1a645a589dd043e027434c8247055653b43f089bb07a626fc27b849d0b020fd47879617001a00648fb8901129526fe2508c8d137e114481049dd843e027434c824713ce277234cc01b0d32216a4eec21f048e0aac31a94ed16da2a745ad89d7013e42647e99077056241b204ec21f048e0aac4ee809d144d087612383d305462d9c06583f4813b091c10e94ed1e820f3c04e8bc4959f12849f982a293bb087c12389dd144f022c58f49dd843e0aac503821c8b3727641a4c7f109222e0a19ecacf06920cf45694397959a27746c642ab843e006c12380b90c1e41ec05c8281258a0a0c10f8247113a40dc4a582ab0b364ddc1cb8089010e2d0a155c635043e40dc05c8281113a091c81392c51296523c141931912a606f483886450c7a0aac83984f703aa12741fa89511bb2289a839d3e3137d409e9049027081a41ca838d2c5048e18d43f0907120e610f44a55037843e006c81b80b9048e183c83dcb29169540de10f80b9048e41ec76d87e0843f190c10f4fd583a24c6484a818c9657045449349ff8cda27fa513cb4b1cee1414513908522a927fe4208b6a93fb0754636488380c6070c44180c90051278e4fe80d901b63f52328c08b2b5d087e73b823f043e27fc5a5865118aa085c4ec89e30c7619046ec89e50cda113a4ffc01b10b61a542e088e48ca3087c11f8e7700362cac022863b0c82183c1418281258a252c4ff80af020a194433e8ba512863d4c4b249ffa6ee166c044808713fe2d0e56483bb13492cae10f801b037a42547cc863b0c82183c1418dd905de2594594cc6510b5087e11f8e7700362ca459581b512a62d0c7a08b4b264e216c34a87050e2a1704a8b9037043e31941d78601030e09ba5a1cc5501162732595c23f16cd2ca611f8e1d1652011482c82a2965308fc4a98b66963f2c7c59489cd1656072c25b450596b62dec5a18b7d153a14145b8509f8776266422e509d93ca27545df89e2a12b02c4057893f919a4c2a047c08f127d424e241848713e5087e453821e9ff70ff42058ffa823f563408f508b81de1f02576ce150c1a1172503ca0715d93c3e1f983f50b2e3c3a721c4f507e92abe2208e42889f480421f909a87a70f4c2274a07940e2aba376ca6114aa288c5098a570dda2962260c99d07f2005c0668da51045085e62a821709822762842c30919754206045956a86eb13a41ba4c359482335c1588c34946f103451b506b80320344079501da606225a7b8d06b1ee1305641184af019a0fe2165c727182a0b2a4e9c9e513aa0e1c4e9437186e2407283fc9ad0aad41f639b801b12b61f02629cc53258540fe1fe903e9c17021c70550378036180c81b917ca0f70a049628968a043035421c90208dd7091c04586eaa0e34694b1e9070a0f3277c4db89e510e2274a7e4c0971f9141ce83991910512469a608c9d51082277a4dfc9d513be4d244f24947928e30444df4c7f990631fc88150298a8a3b523f8c4870906277a375c89d0c6a1bac94792870b5e41e401f81d68dd718d43f886eb13b140165c18b89153e21c45a846eba0521bac06b924120091bae7e980330dd641da814d02901ae426283cc7750ee21edc3a085e10b76463c9869076a0eb02440e146eb8b761bac84c5073a412409c8369190a0e347fc8c7902320db16b43bc506b873e0e445b547f18fe247fc8c792412129418ea139501182d2d365a6838d16d5417605880af11d52cc649280b492d325a45984ff58cba130a7c4c6271f112da65b4830305da3fd25b4d01b05d2400a598cb3113ad2cf65b482b1167941663138900983b4cac4b14bfd97fa2d6c1a28b7a814730744ce409d813a028c05089c4813b2bdc04e8a5496f3275c5ad82c916f1407630586de963b03cc1704b1ba03a470a3e4cb1f16361f2458e4b47968e0cdc5b04bfd86860d1c6724bc597fa0d245e250539e2e39da345c68b2635146e28d81c29d3b11ac06693649cef3a7473b914a98ab4bac62a504d98ca0cc2110c631044141265b6903d93ae122c5bb503798ca2092819c0d713ad088606782a0843f4ea42d4421d8442087c11a821d20f53c462e28f10a05f00cc01e8fe2844342647e9822120ed40b69519288a04b47fc811822d22ad407e18491e2a03b480417b91569ba74d9400c8dd29307260c8a9501381e60b8a257c4af08c932b66568cf69c5b0e0c1ca8cc4876b0ed4716500fa01e339c1d08ade95b347341ff91d48baf33942eb8ce29417282c56c8d09071e32a2807c3950726) (ReplayFast.packedGroup 6 0x583c5b34e49a00233ca6fcc1c10e3a208a292c5990a4a3bd26c8c3bd064224d2212c42521492e8e41184670c5a0fe226eca6119ee0b246c844d1a07244ba267c4d109ba133c890455d8aba0eaa56bcea5053a1da405a4a91a512241456b49af88d22b044d743d79c920f5a51fca3f15222e8a26bc4d124a6135c89144d1a24e495426892589b9b0a441014db7a6ea0eaa41dc1f711c5199641d866486db0db46fc4d9ba4220ffc9124a6988123f62238c48508e2121c534451b89d613a428d4d5785360a7c140818a9a870c841b3871e9a4324442354cd587760b72669c2530ce50db61d583bb06d93236a488284858f04ec1634bc9986652521a6d24f07fe48b2163c2c70d92217c163cbc904fe0b1c6698deb186632341a682ae991b0b1c5e4827f19a637ac6198c8c99a7067416394b919aa334c33b821f18e219b4506436d83860db438f4cd599a60abc30884a919a6090ca4a9497064a161c49a4cd3a8262f265e486c910be2f2264fd215080240d2646cc710cfa1ac43378b43968610242059050979332345e482ae8b1f163c1a94bc9991a0b1c64f8cd30d621b0c10f8671141b2f245064cd3993e3bc41638b139626009a64fc9ab191b323464f82c719a637aa64fd411058e323468e8cd505023c1425193f3193e321268ec25128213356427802719a713dc649cc930196033c1fa4ccf8c524dd43394c9f89ee4d82646c2c709520e643ee8e4902660c1c892840d1fd10b1e16386c910bd29d688f843920c111d623a8a7508ee366a5b3cd8d0a7637325a3c13304392a3610c820f1ff9217e69586108dd723ec18e90d0852f52cc49d82971d4119ce43a82988ccb29cc54685351509122611982271ffd0f5e5a38d57091a1224525438d96ce0e321d1c7d305090d96660878d1b190b1e6f38cbd058a1994163827f262a128c27d94b929760a0c0ea820d0696090c8058133005e13dc094869d074619cc1b283d7098e207442f94e70b061baa1d1cfdf1bee38441d18e0c96f319c45be4b1d8b021bc24dad26911fe36dc08442c7997a0b1435a82c711fa1842163d4b929760d441a5820d077e1ad433281d504d207dc58e8281262a3ccc251813309ee1a7416380b111e2063c2c18f9c858f403c163835f13692c76a5c834b077e19940ea828505222c745e246eb8de209bc6934191908603544be409383224bec04942c78dd60bba162cb79058e29341628a2c990b4c54825890498ef290469782c919ad2f1609982ee8ccb5134332434d84860d34a4a4927a9ba3d842b0411d83ce03842cc811d124d2b76066820a8ccb199414184a91bce04cc5e29271043926ae4d582428ccb394c33249af88ce119406688de8ccb04cc4d78add04862a7c65e931524e23844332882f12fa210c4568e64935f26bc65e4add855e4c5456e42c7858e0b0c6714c33a62a402c3148c3305310de61da884f06f21bc2615c4db2221302e7ad826e978b4c5465e418b836a06b40c54add96f2129c938954c95ab0244a734373881a400a18fc31f06420dcc0dc81c2909f2b5456e884e95af2b0410189f900ba11b21c6cb01071a2b5a5d8c91108d92d9e1d0838b19892446064891096a701742354b479c9249e46974b43a4b6103482342f3843a545c1794b3f88d603246d24b2598160d4a58fc3ed0d2d2c4e10f83091db12bd62b094dd15a704cc9e34acfa3a210e4846480b90164292179c2f3238d05ee0bd817103851986330936a953f336c6a182c91489298e9ff92850cc6509a1b9c1c306e6404a4dacd371369289e16f82ee936b18cc8b447198e3226d250ec2dd12760b7c079845b2bad276e0e384b693a740c42069224939f273c2a7854d1711273e552854b153d14ce2a5854d0a662c4a4dfc54b0a9a2bd24dacfb52301259e63b8d0907063332499c38319a51e1e5318395070633521bcd5010f0e0de41bb86611761246672e910c91d3431c21c924e8a7f14fc775489d829a14823e4cd211a3915ce4e785728e331364266917e8e17415c21c91068dd752e42af950105bd0bce17996248d7b1c3438a8719056503de07b82e08ab3180422a8f1e855736942ac826e843b259c474917b0616434a0ffc1ff022623b4985417982f2265210bc5970b32545c0ec409d843a027412382170c4a189c4c0863d0d79085e10e82ab048e085c04e87371be2006c3078a090cf6248c44e83bf0c5e1bac5a342ab9dc20aac1d4809d043a1cdc6f8821705562464385893b048e1f2248cc67b12462274122862f1ee20ea450e47c9913a1f22155c21d0556091c1dd809d0e6e006c3078a0909f2377433d86d71246359431289210d7b37ac4b442ab8776087415583af03a2052c123809d043a13e410b87371be2227431789191bd61af43878bfe9233027427d8ace8d7b027410e8ae68557027410e83bb0e6e37c41f1867b0d7a09d482f8c2a843f24cca1d421d842e02742f58df1043e006c73b8b470556246410e92c4923318bc375c3cf12950aae10b809d0bd637c410f87370c76006c73b860f0c5e26d427d90050fe20f3c55089db171e2e549bd8b52843b4a6c12989530196237210bc09d0e6e006c10b821d048e183c47784fb05561bac237863d094253b49f9896912960f4c4dd845123ee40844f589d318211bae15582170fc21baa155c217043a091c48c421d842e091c04e821709f2)) (q (ReplayFast.packedGroup 6 0x406c6bdc23b15b7016473348739e5a21cc02b901a90e721cc8eb864315b6250a439d1510116089445e87750e9e036c2058000880f16bc11685f7080e21ca5c2c5af10e64b2257dc45913192afe285904a929f43cc1ee92ad03e20ffca4291ce927b02544c648e187420e5454d48b7856640e21b9c94f06e6460a281cee10116273447080b905463a9405b8f83008a22dc5c28503053a185c0da81ad037624d449e930a916f022c77082a3017222dc0a5861729820f8c3018eff1c460a9c3144abda0be4c52198d05d25020cc255dc65b1de92ae62e187f8956f04147a64843908620bc10990de956b29542488d729567012c10990089563402c04e4aad8036004400c8e1d12350a861508904955713b45ff4aa98ad2159c6bd49978b1201044cb4aa79fea2bea4dccc832b861364881496d909224dc094809c928300dca46903491db4b344b6818c8dc74fcc253468f824223b218fc31f01ed14260458bce85172a3420583fd200e32c20a9c07900b2079c07081df05aa00a448881531319056655f8159157213dc0ac8ab9051613ec55e428b956a2ab420889b882b315d483889b902b22a9c1588aac82b32ab44a089b9039a2afc38b88190f56203c41488110fea41cc55d83bf157e05649dc8abc82b305645548abf0e4e15d4371868f156a2ac42a2850905162aaa371c3510e6e2afc770871f08921b34334901f0dc525064dc8ee1155a250455e834f0d22056415893df154d250655689b9039a2afc38b88190f564ee2145cab30b460a2c2558941156d41ce4dc82c91559407e80f8ab2a0e32ae4558848b137141b6163861894cf00fc5334e2b9c561842374c7290dd1053e301801f255e506c0f088d9029d41a61e089d49e0f170c7835063899a2522828c46508d606ec7b850478cd64c84aaa50458756157c22e87d31c29410e2f586769c9b27bc5e78be91c9a2f9281ac03703ad402601892b29a5f324c48246478d82191a5a9d49516a6082a692cd2f1482120469240d18022006403d405580aa034261cc7230e5e33da34bc4e70d2d2b0e56189c305622b825a7cc41056229424bbc97718712a765b68b4f153a275c5aa8b7c9a9f241423681b5035a06ec6a7884882b3022c0ac4a95836a38b2521c3b7076631ea277cc8509de10ba47ec8fd0fc507be5218a21145a29440f78a4082b3056454a493d80c224f2582d035081a48a226bc539137a2c12267c4cf09ad151e2a3853a89d713ac644437191a60dc438f4e6d9786319c5f2490b8d82242a546ca8d201114862908e6ca073171c1fc501396962b5441c48e9ac5623a20dcc4530371400623681b9812a404c0dc46c78d8e1aec2368a39012a400265dcac11bd52da665890391976102c5b44cbb99760bdc1fe91c0a07356ec58d4dd19ba24a8a81bc7bb0835409e0f380e118da4c6448f50258d8217ca810ce6d203f2b342908be4a02714742175003958a37c427e50018a3a3f9a279c6bd09e53d9e6498c849adb4d844ce824292b31dec6b646fd92b21bf2764c3d31db20c0c10f42a1a6c20a841109616909703e404a8519109506de1938ec9031e06dc8094ec982e6254416f453b980614ec5f245d78bb2175a682c14924fe34147f34e2d837603f44884cad9c5a32b266ac73713c1301e05c817f13292dd60fa93f2944f0ea4513453f9ece3b24675853f1ecd259666a89648a432dd42a58c0682f302e40228178885b10b42904effa65e24e414d4d7987c619da57bcceb1af23bfc57b49e193c219227e0c7e305651a7634e8e00905b20b4a4f4add95ba11b2596cb2d1f8120b641693089b4315942b4856b1b412d267fe8b28833f067c63a4b4196822d2c9608b489fff411c06a90c096b3227c1054b15a3fa13348fd4b11872a2c420a7c01f029e099a588c38316b1268639186e290d3479c8f1908f231616ec4d047ad8b5a21a2298c5310f5a2bf458a853916210e8e96383a29257079c07086450c7a3fa449545d18e3e17443f14fd99fb240c27fec2a703b13fee08288609fe72bd40c94fe983fa0a9a7ecc0d521413f564778ae89fa708041964f0da04a3c34822822b1ff93c3611a822922f1397672e898393060bfc17d91809cbf2d9c0b189430776234a65fc38f197d204e918904322ee204c92b4dcd8616545c4a141bd90f606f2434c03310d132c67fd916a96cf508418545318a622d9a5dec7d320c50e261c48bbc963f01746e648fd8c5a2c7a330c5ff0cc1181e00d88fc852b181c14a498583c6261259cc1e1167101ce2d3807288330eec20c41bd837a397a51bc27f13e9045e0ef8116854f078c15348698b7621a2422c3b71e190e7e1a28844872300cc51b416386164a144a14161980a058c0b0905487130e441c4839f19613ed618690688997063c0a3814d0995301687a91e502be423a5f3cbc32a5e2f9a29dc53b15712f1e7f9822093e727cc60282c9178d0a5614a958c9ee332d483a8da49e3f0d2c6364ef5aa2e4a1408983269dd707d45624e538b321a54ae9498991b60a72430c1e701c221824c1d1650606489a1bed31d27390c2e18582fd9ca60bf44c490ce85fb0bfc17e90da8617260c1be915d0616433235ec7050d790fee77583fb05fe0c0c8b14eeb87f6407c8ab4ea19742454a72ed27b23c9394e18082fb0606444204cd47d013110d688f843520c103ce07982dc96cf) (q (ReplayFast.packedGroup 6 0x131c1dd8e450aae142c1bf8469052a371403185972b1a2e8a14ac465052a119a16dc2d509f213ec0e882db098e18ac267907e8c57131c0a5818d155a039c26283f50dba38547d49362899f096416a82db099e06ec27c84c709f6052c1dd81d11c8a0dfc047862b14724c2c02a8d1910e620da267c4f9077607441f18c8885b713ec16a825902960eec0e882db118226344a8892d073a043c267818f1bd620da267c3bb02960e7424d84cf0aae1b7422e87d307c62a62267cdeb1316133c4c786fc85b70b5412c84f902960eec0e881bb05b60634073899507ea01044a98deb0d861bc44c542db89f6155c56a845c85ab13e427d814b03a20e940c7907f098e0b545de935685ab006c0e883a5263a466c05888cd064e13e40a5818f09f641fc26383bb12220b5416d89410aae1b7451c85a102c52506387846129b5096627c84fb0296074400d86c50d6e25041d2919b263a063c83f80b10aae131c466950108ba4aec193825908c24b1a4a0c3bb0d6e006c770893112b629c4593487f813a27d2439c4fb24e213e41dd950702762b2c3bd8ee105d60c1456c8e2106ce168241bcee118a22b9c35b883690cf375c9a048378e6e27aa413d02b05ee405218fc8d3063d0ece1db83b317651f1e30594290fc60dc47a3479f881e40ca3a5c70506422592379d3c5106d1a8627b84a68bab185c1f185fd0cea130615b85a08787006c32c850d1d590c8e5228d270916350210ad36128462d4a109c4c1167e54320dfc27f1aad01f6320801b1136235447785f0807733446384037844a395a018c5f326560272000d1510002462403e91d7037e477410a85bb006e406c018840f03e100de0df91dd00fa475c204821322a200dc846803b21e63cb402b4213800246240df91dd0b76454410a807d23ae07c60458fd1104d035e21f80d70f3d06fe00091890646406c0259151042606fc03e91d70b6a102c0f880db0e950c8e09881be83e301f48eb843d086610fc8ed91d121aa42320dfd15121e606fc80d813b060247120dfc3230786474400091890096454410990f300fa475c20581f109b606fc8ed843f0a16524484643c3800246240259151042601f48eb840b086606fe2da81be86470c8c03e91d7000246248a88f2d0116083c2da92d310ce10cc21f901b23a2423423192730182117c0468f2f0036343a191d15100fa475c0009189239e022c10781a787fa2e8203ec001231201f40d3828705123bbc8d041a7800246241e1901b00960c8c321915110da1dbc948803f0b6a083c04594f3034e473c2db8ae50de617b21e1c32322a200048c4886d0ede4a443be807d041e022c020807123420a24a798831239e328c8e84323a2a200048c4886d0ede4a4403e820f23ba029c80d8041027601c412091a101820a24a7991ce814f16ec43687710e821dbc94885b5041e022c20686a11eae1cf203ec07d211a00048c49151041e16d44368acf08821dc48ed87410b02515425484510c6a190c8e7963123b9025e3e9809727e64aba03ed151211a00dc0009189041e022c19185b510da138c3ba91a10eae029c439807d1f922f2c9574323a2a200048c480d52036083c04592d3064604c40f84323a2a200048c4886d0eea1d5c2da820f01160c8c3e393ab1282468403e91d10c0636945e58fc91da621fa191d1510002462406a901b041e022c969815b026243cc26d8edb23b50006617832323ba0f0c31b91d70002253c84680d52036454409d91c500b21c443b88741059218d4113808b09523bd478391cf0b9e522c1fc8acf09ea18cc2ea8cf49e0f0ffca3882c50d3e07d451a4ef5864647741e18001129e18dc8eb863505920ad461e8c2507fe2b3c7b691ce985f0c8c8ee83c30c6e475c000894f211a4544388876f0efa0ad431a808b234220c48e88f6d0946473c98a83ff1979253e1e186350c320a0c8e482c724ed1a061408618878700048a8832323ba089c2d7808b007e22f43ba87b70786475c06c8409211a3b941ec843d0866476c8e890d50c02521c0f843c3864647748a885af044e022c45e87710e8258c48e785cf0eea1edc1e1813b26c24a8c7b68bc918122b3c4a743c3864647748a885af044e022c45e87710e8258c48e780650b9e1dd43db800103be3cb480d80d50d46423480583f91eda11648e8843723b63dd434083c31e120bba1e1c2c7093a158405880af078525c65608b21050230ca340c24920590006340800120360c8c8ee9151044e16bc04588bd0c661dd41ff87b7239e173c4a7c131129d1a06000901b00b2077c796897123b6110421b843d211a47448eb80411e6618045cd868092e3000480d8f2d12e242346178089010e2632617c0012036010409d8c2f128525c6000901b1e5a026c21f8acf23ae3fb4a2a868188aa2632000c32323ba1034191915123ba022c2fb87750e9e089c000432386464234340901b01aa4544112808b0b6a22f43ba874f0eae1edc439897123ae2be48e780651e0d2be60268401216125c6205930c90e742348a891d1159e25c2340c5c50d010c8e77a8873011645441128323050606248ed86331742136c2a690f303060562191c8731e5a10048e78f4d064608e45608af915260a740be827d075d3d3620091cf00ca17141fc900b10e6022c79691c5254652545e4863109fe09f49518931177521ce43982ee9deb) (ReplayFast.packedGroup 6 0x388c12c82130756155427e425991a6248c32e86930ae233f460b8f7b0ac6003c00f80c92852220c7f880d78b0a1582054c08b04b202a405e863b0c82083406b865d1246234c4be92d30f09096605485eb0c8641bc82d830d0cfa4302054c0bd0bd618ec3218641003602a46ec825905561aa212cc08b1bb227bc5f48beb0cda02ec09d8ffe82c7248c08ec8d305dd045e7e48fa30fa607d410a40a9811602f402e85eb0bce18ec320820d01ae197449188d301b229041fe840b01523f7c2318e0c815314a400d8693104a29544d380a9105d035e2f3863b0c86190400d86a90b5217d44f78bcf0c02558460a84ed19f502f62f586430cfa02f2054c8bd0eea1d5c2da80d9117e297c5308a230fce02a205ec1ed077e17ac10681170276012c05e8ebd1be6102c61a40bd81c202f406b80d9134e386205ece83061a3eaa025c0e107760efc21f8d811d7a3824a53804b0179045e0f68117023a10fc05d411d823a3a5c74180d9134d047618083051d9d045e7378ea7061a3d4a05ecfcf1df9017602e801f002e003c41b85eb0bce18ec3218641003602f430786a911c6045c08e849b0192348441183f928d61a4c4128163077a1c4c16e867d0ccd058e04a893d04b1047600d86410c76179c2f5805d002e02f4307801f001e238c08b86430d521a2c0b1811d088206be28a81ec82c7190c05e82690bd608340b18ebd25a619f429641638c86006c320863b0bce17ac02e8017017a183c00f800f11c6045c354811d9246234c15e8e10822f3ad45a4820a817b20dc2f585e70c8619042e9801b017a1a2c1f185a9023a045c49a867f01162fac5f4866d1c9904760458520822f0efc84040bd856e20dc1f1811680eb056429d8547017901762f381af056e017441b836d167201d408bc2610382212203ac0b90c861a2c464902080bb06bc41b85eb0c76190c320801b056e13f40e8805d00ea2ab46ec82b30ae22124272405d906e17ac0e884fd0bce18ec320801b02660af446e81070e1e01940fb805d023a045c73e816f02c5212644d801b0bce16a430086430c82098424d81b5035a2aac67d47e5836a06b40c644e5817638446c8896486db0f8c0d7c641035e190c00d86a90c1e18ec41b85eb0bce13f43f2882506da22d446e84e500ea3f046d244e580361aa467d8df91046139c46981b509ca38b21b6c4fd0036126c1b683f711ba01d4595436d89fa0db409982bd0e1e01940fb811c86db01d449182ab91a638420d7c60f106e17ac27e81150c2e190c31d801b0bce20dc2f5864109fa1f944128849035e04cc1d5867d0e1e2d9a0d7c7e5055606bc0e0836c855716a432e892311a60acc3788cfd0d9a15cc50582ab0756260c57b484981360a0c9bb8f9903da19f43e082ee906f190c32093808e87412c646470fa5460a9c562468b9f4218ec320868b0d823762345d2590a021a2c7d0917705ee0c0c18491d323fa487407795171a860b82345cfa11246234c92c91d305ee45da32bc0650b9e0fe427683f7292e077c35f89350b52195c32d85710c622512315c1bb065e24e2309c8cb09e50cae3878e8f1cf5046e08d832a83cb184c0f2920a8c270794269920280af145402b4609a93e528c9844185830a3e64a3b45158a2a03840f383bf057a0aba302c5410a8a4b4a296cfab09b23e8228ac0e103ce04c4267c1330139119e09980e103ce51ba230c5a903fa2ca216dce6301ee4fc216ac71d0e0e1c5431d8612852b1cec9a7425b83a2006c1d2919b263a02c4466417982f22e7c29c8b8282f314b43a1414f8296298c1bb40f782960eec00d84fb09f203dc0828107134a24440a7818720fe2ef42639356829f13ec00d80f7020a052c1dd89a5020e244425088750266048c09881d1029e05e412d8df100c22374048826f2101096e30c8737013a219c48f414f89f6006c07b810502960eec4d281071222126c25088750266048c09881d1074a4bec43089371be2027402f825b029e1c3caeb928506f5096e3628deb1979053e1d2896524dd03de27d814b0776074407b84a909421cdc312814f125a0d4435d80cf13d60a8c1d2818e829f07441dd814b09f203dc27d84a909421cdc312825b131a033c064845505aa3e0c0c689eb0d1a0eec4f5870d29b62664263814b0036053c711425b81ee13ec254809d09f603dc25084a90c4a07441dd814b09f2096c4a9846d00360a54813932f0e6e1a2c41242958e6e219a12dd36108b2263412cc92d013903de27c84fb03a20b5416d8467052a03dc2ab8aed02a7324ca1140f785aa0b6c267942301ee1cdc4fa40f789f60a540e882d505b6133c2ab86dd09f2119c22e825b284609640a583bb08c203dc6f8834f022631b448781531b79118600d865b11a62824230892c81ef0eec27d829503a20b5416d84cf0aae1b74a11814b109213e4233845d04b203dc7c682e108c228e428a930b13920342267c29509f6155c16d84f9029607441dd8dc50b324d846f884fb05aa119c36e8da701ed0a560e884fb09f20b5416d846702960eec0c6818f155a512c14a84cf26c237146f89512899f039c0e88aad09f2006ca1184cf258623e42cb86090c0a31b410a887e899f33ec30c4295a896133c315904b052918ae76f8fb10e1e4b0c23244cf8776268a233c14b0776131c2338aad098a4c0c36e8e1526c616646e28fa888cf)))) (q (q (ReplayFast.packedGroup 6 0x3fbc10c8233045e438489891030b8a53c201bc1891fde02a4830808b047a00dc4e680db224e19142814037a1b6022c0c48fef006e22f489387750c86111c3db86a3226108f604581891fde0174898823d21b600dc206836d0c6508f602e9131011606247f790db047a449c2079530847b44c404581891fde17dc3ba87b7088e1a8a054c189047a02a4202c05d048502a611e81891fde035405489d708ce09fc86d9111080e41a489891030c8218ec32186c9224e2cdc202911a88cf438487292c5108d08f611e80a900363a5c86d840722621714320863b2656239446986c900020ba4881440783123fbc06a89d90ba61e7c1b6c447224d08f60c48fef00ba44c486d85af081a3992054d0db03123fbc05491310c6a022c06a8711080e27343b9911b04921e2c1668287135502a604d80a90c86449c04580d9139906a606b8a6083130624290911a831306240d490db007644c474b823d20c201041b684091832449c09d8137024e0904045900b0b4a4b4c22c852d0de10db686d808b0c6508f60d490db007644c41b69127006e08f21b6c1a90182436c74b808b25a60db480585a5093a116437894dd13190db601d9532835300ec898822721b5062629081892236083402d8a2b1832119c1b64189807644c486d85af1d2e148488d805b1456119c8308041035244bc0c48409224e515409b812708b214b64d98b3088cf006c23341899456016c00d818920c2119e21f91270c8a119a0c4d0db007e00ec898805b003618d474b8041035244bc0c487710e8217842db83f707f204546038037224e04dc22c8925119e2cc20c4c0410b2a09a46038189024a0c2a290d0db007644c431a84e9807e16bc04582270b2a4ebcb1844e58b5a08cca3f87ef2c610236046801b00823cbc46689b288cf3a5c2208439225e447c30084511e3222da223d131011618d420382ab22363a5c7b6900b26c2447c22c849d087210dc830912f0ac205d44cf4037886a00dc830843f01b2290201bc60f04d210d400d828121b616d42238fef01b600da223c03f086a00ec0209131044e07c431985b70b7216ec21985a92236438488f89711792023411b885c886b102c204841f9fde00ec898423d8b5e25d4734911e826b09b403d403ba1b600ec8938e97047a04d421f843d08664184897911f0c025244288807d1a3d04d60458135047a00ec89380c12236508c1fe887b2ba218ca1b6c04120c104d611e85b5007e00ec8938e9724e6446c1fe836d223e10cc22383d90f5e1cfc3dd8709083e4384872887b0b8a0a447ee90e9220621ac09a82ef06d2070a1b6c03b224e49cc88d83fd086a088c1b64435811618cc21f8f3320c108f601d9127041a08ec870886d0ede1cfc948823d24e6446c1fe80510b7a1c24728911f0fa6439211ec23b21c221b43b7877d01164fcc02e823d20c23bbc872828910620f46a3e911e847b017411d93f321c221b43ba8757047a00ec89388bf21ca28dc18543ad88be26cc797403b875a436c11d90e110da1dbc948823d220608343218127033a531c1e885c3223653cc143803a875b190c0ce85f286db04ec8814333808248ca155c0a721c109862d7840d1565084e1748000835310f421b9127223e069e2288f32834718042858ed30346007c199864528f90606ac494d908da1c346d4417f83821c7423641778c861a2a0b1c1630aa2151457841639f5a356a08ed4c107c6185c59c860117924c5456e411791fa0aca076c36b0fb902f60da927f174502de120889f1391017607680a9013601740c281ed1eea18ec3218641017a05fc0ba80b7002e4c740438ea522720adc4a8898d12d903b6054809b00ba06140f6863b0c86190400d865d0d5217d470e84e9133102de02e80a9017a05fc04d818503da17ac2f3863b0c86190400d80ed0d5216a42fa80b7056e180402094db1e3e3faa076c09b030a07b46ec8f75023902f632085eb0c7602a404d805d030a07b46ec8f750c86006c05c811d0d5102a60548467015218ec3218641003602f446980ef0d5217d44b28329057902f62f5863b0c8201740548dd90bce190c00d80bd0d5216a459c85f5056e1804076811702c613a427b94da82c709941a58942822f061c1d640ed81da385495340bd8bd618ec32080a91bb2172c00d86410c8618ec2f385eb00ba02a405e865d030e157c22e83aa81af31341588cf6817b167c6ec849f017a061ca758e23075502f62cf81170c2d02a631d8641017a035c0b180a8822f0a143a1811701fb1a4c67e40a9803619042f380d70b5218040548643140a410c59c86a90c7602f407e82bb07121c2c186880a81fb06a40da82ef063e0c2a06bc01b0c82190c2f3805d29d6035c35485a9056e03f40bb8fb1075105de32085eb00ba53ac31d80bd1bb2035c321801b0d52179c2d482b70c0203f405485f5034e06045558465075228140bb883901760c04181843482ef3ad4190874b125a0a6c0bb41a78c82035c321801b0d520eba0bbc81d163103f6a0e8177122e0eb206bc63b0c8202f402e86430b3e197446980d7036a127c0bb88232089035e02e863b017a1904469865d0bd6376400d86430bce02a40458213034e2caca1480fd04c2011c441818101ad098600d8f65104601e471641a78bce028c0d342599fb610e482041a7841a28147088e0d201a069a109d4eb11a6) (ReplayFast.packedGroup 6 0x6ba025c58500960efc30480e103ce070402e8446805301dc03c8028809714542c283bf00960a8c02e89f4809707b421c80e1077a0efc025859508d605ac188947d1e7511ae07081e70e3a070404e805d0c8603042b78d8108d6539a025c43f01c2079c163864302762a34025459583da10fc2ca8edd299636022cac5951e923c722cad4b10c02378c05d45858b0a52a47938ecb02660ba47a745859d963a442c28fc529620bd479345859d960c3474845718c6a03842dd85ad077a177c34f8b4a8ac71964a364547836a053444342798b0209e427e93610d86067404e8dd7290509e62c083b109ce5154a6e827908b2267c38994da8a77077c46886271ca63a1229cc8d10b4114b62738eb68a43443488584cd25a514664b78af8814b035405244c990822a6a233ccdb16e20b0c5224147828e14646ef927e889b0b0c511444792964a6c085444393ae11dc5b742e581160b9459044358b5a58c2150c0cf054103f62d380fc884f043c55b441381922cea101c2090b32077c4c4820286f30e041bc432186422c1a1f4c1df0d710f0e6e992fc86eb0dd44cc40738daa01ca1dcc1eb166d0a5ea5a82968597345c3e440b38a2a02ca10bc59d042d03f62cc80fc8147170c051417f83c23e120b4c48d08ee34ea097c12f169e10d4097c969197a28b4611817f23b24bb402e8c3519ce04bc56f82cb0e7605a41f4864919be336423785f885973384146c48b2ab904be0bf92ed19ce30d451682cb19be05a4670812f039a122c14642cb997a339c61a896900ba05fc97691d9184628b43678539077233641f48ce1039a0f0c16543e98e7653d21e1c17f196d0ee629c86cf08ee3c6c3ed8829191e2682146cc3118f507ae02e864882ff05fc0f4c4fb19c105fe65e8651186a339c4b485eb00361be439b8a2d039a122c0bf8cdf0d9e40a4334954e82ff28b461a848b039a339c38b880f0fae15142ba81e902fe2b7c04f8871088632942098d5083d3151436686dd18e64d9a0bfca2d197a194461a848b039a339c38b880d0fb2203c39385650c1e006c4b486f90e6e308c1dc892902fe104c9da8cd90c4a109c5a292bb1b621c7c4e88267194a31ec07086d105120a340f581e920521db42fd8ef70c9a16c41f4417f945a32f43288c3509160734673871710221fd42ba860f003625a437c873726c6536425583c3168a36c438f84a118f605fc27385a312ed0f0e2f587370e3a0f0caa74435886a58d42238a4509f630d41ca92ed068a13dcaa48976888f13ec27b844d25d905a627d8c23197a05a42aa8cc919b2187c2b592ed0e46194461a84f719b625dc223854b0d0a31ccacb8ca482d34bb45168c35201e2b7c2a8809f19b604040b4876310a638ca223c555074a247221ac1cf08ce4bb421a844714a110d615884351881119e0e7865112d232f400d86f908ce0ac41a88449188219a41ca8c370a820932233ca51072a119c65e89690bd6006c32886f90e6e15d461a84c90c921aa4312849b004a0cd419b84491422196c99b44c9872a1cdc237863d004a243c24ac3371421119e65e89690bd6073c36688c508de294461a839526d104be3288969197a006c5168ce1191e12541c0846718e649b416b864500ba19dc4728c3503fa122c1218241025e087224acce1145a073412685451869119e1de92ed197a25a48ec86510036119c5168ce1196e07342648495070231cc0a588a70d5211bc40f89770d364aec38f8f430d9a3b52264c467145a33840e68cb725da1c8c65e896923b2336c2a09555101e20a474f8cdf049a0cd41c08c73135a4aec1949002892b28b467092ed0af6336a233d2ed2c6a073c21a8447868a51943d488152aaa291221ac2b1068a0e542bd8c36883f189424d42e191c22dac1c98aa482c349d42d481fd05c105760b08c05212e057487f411f8c0609fc64e811e881f170c02e94f0880f074448d43d1811627c21b6cce1092a338a155c409221d08f62da85ad22f101ee020835100f5065ea60862d08ca0fb41f885c30b9e11a40cb80c111f608f41578cd513c21cec4b4894b0fe20cd42cc8677168e0e041418c11167a4f8c4ff8ffe847b0abc060809c832f18b423285c30b9e09042e185cf032d03d647d8243164102a69f985cf284500eea43850b0b3e3cac2648e9b01e900de01b808b21b608f405482c7007644c41b69127055610341ff8fef2236030412085a5080e0f449694407807644c415583ff22360db4893803701520b1c2068fef018209047b6911f086e52ac89742ab86da449c01d9131006e02a4163910321b600fc2da808b047a075c3b887410556446c65e84a31e0e4fca155c08b047a436c319836d224e00ec898803701520b1c2038fef04920aac4b88f6d14e9101e86d803f0b6a022c11e81d70eea1edc7b9836d224e00ec01b80a9058e030412085a507a352ac378436d806e02a4163910321b600fc2da808b047a075c3ba87b7086a4c34830828305f900ee01b90db011608f401d9127086a18cc21983d0807700ec7f7803701520b1c74b836d0802446c57285c3047e17b49f28e2a86db00ec7f7803701520db406a84a320c20a0498a8c3c86db022c11e90db00763fbc01f85b503ae1dd43a780371d2e1cf403790e1009201342e28db5223629b4447423da1b60894113841e831311447b240a98c3200de01b820d0312)) (q (ReplayFast.packedGroup 6 0x320c26585470506264a095d4a114a9048602580d70cfa42044a5881b0482092402c812b12860c2c09089848257252c124812f0482035c33e8d37070204ac29e8345241a0ffc20491f32782402c9b083ed1bca1fca095c381129609241209081103606a400d80d7009e33d45178ceb0c1e04ac1d28ca70da21e344868c7d19e207f439d8b488257012c06b8ceb145e19f469b81a9158607142a78101049a00dc678812b1a3626d2090c057024204ac047828481af0f1406b82b10ae2035c1e282b114aa035c39a86090a922b0c1c981c7078a0ac44a5908100361be42f5873702020d4436584f90cd229840978a570eca19549c58a591446294c31292ba81af035c27d8cf081af04bc51784910c1228bc2a48ac31296420400d86f90bd61cdc1a886cb0cd2218c06b45498a9228bc27d87f301ae03dc0978ca70922358467545498c1242044a583c5056215242b8c4fb14b5152600d86f90bd61cdc0e78a61072a0d4407b86cb144619a43688a2914a90f16612894b0c1204bc500808b17561b4c37c85eb0e6e15c42a48335078a0f0457480d70cd2161419b8c0d09f64cdc250865b0d51161602585eb0e6e189468d871f0fe61b349ca92e10dc915c6500846f08fa2d143128c428a9328042a484fb0fe51526ad180d68a7b312c52f452f88a23c3a290c04b09ce1daa28ad1f9044645d21bbc04b03be36c41bb871e840725441014509909e07b41b54503809604dc489446b809604dc093891302962cc2223c04b13290efe74a8a40875b074447b4391990e23ea1bbc8ef06a50c4632c8e58855703bca3b420f8c4a508c74e40e189b200da06cc401256902ae01580d9221100ae01580ab041e022c5e782190c860c4488783ff220a09e401b83b10942190c2378529011639b484083350d4a34bc0708be88433022c5f340ab841e036488482190156443c321890909464fcc30440ab80960ddc06c9109043200ac294820f0d6a174c1ff91050b0209e402d8fa5006e12a4322860f116e1b3415590f51faa1a946c58d930156297a155c13b04333f9410c910f081a0dda10cc04b01b24424321885f0d6e1b147ce40d986ee0aac10c402b80560e4406c8643093a443c1bb840d07fe3f949bf910486ef083c0458a4119ae0b0c31990ce81b30e440158377041e44249cd82ab035a290409780d927aa415a1c8c02b06ee083c1c891090556126c52080d9025e503482b4391805618d4321910f0722441427490ce872300ac25084450c86443c31a910d041e114488383ad1fca103435183911a5a34cc3d785930a5e40da1d6c04b00560ddc25084590c86191431e860f221a083c35a80c100b6083445b83ad0fc6173c1df8397041e022c96990ce877f012c0a689b104810eb6106910d041e022c298866503260a0499790cf01ae18143f9437780564434107808b06ee0eb415591090c86443c5f284a1081a0ffc7f2910508a253045f594850a5e15245f1889d02b10aae20582ab07fa3f9402e80c122090eb6107850886ef083c0458bcf00561cec9c083118c861274887831107fe3f944d49104805700ac8848219841e20b40858c7708160aac1fe8fe5047644149f992728057083c01582190952128c0858609120a4fcc0fc8de4843308647f24311881a100488791050b86267427a94c68433083c2518609262a180c63b840d1bc6443a015c20f00563f942518451220a100463b402b841e022c35a810b0c120834a0a81f9046e433c185802b0a41083e10c8fe5041e44342208437087a415c8839109008201c430081a715162b5c6f19105221e0ffc097420fa19e0c4410790570e1610fc3008de32211083e02582191fca022c0208d7b00e24374871820f10da0a243b7877d252220c4a799107220a3ccc22f808c8623443c18886350c6e52ac8844311a21e13a4882831120ae1c2c21f83b122110c4602582191fca443c113803f06224424155843303e2441c2db8f3328520eb2188c04b0b025154a6e8afa84330c441178219046643d486e886f221d0c46188808b219e22f43ba874f06ee415c38580d5087e110457c9109221a0ec4882437781160ddc884840b2a610dde04590cf117a1dbc39f8377221a10dc88386011e66069c30a8445220a51fc887437788de01a404585810c3219143218503221e092420683351b2d0c46188828106ee44242058433220e3ccc1ded315025d0dde025828121c6022c86788bd0ede1cfc1bb9105080201341de91071e6652bc545844528fe443c3218db5111d0ef63be808b10620eee143812e86ef0a0461981a7220e10dc88694ab0c86443c206812e8623022c86788bd0eea1d3c82b82850e16035421f8af90fa644242289104854701dc09e424784a2333a051c625014633ea10dc53d0d9e1e9441486e883db09441bb81b50de5070603b807912ad06be6f5812e82d7559c25440e189ce0ec42c0827904ea536a03fc7f102ed012e0b581af038201fc02585d301c2079c1dd83bf04820a8c157860f0ade099a0d7c13b009603842e981e704860efc34c407f8096174c07081e7077e01fc121869880ff04ec0d7804b01c2086c2e981e7048207047798e351d4e0304144807e835f012c070821b0ba6079c1df8335035e09040e080c1055e04bc1ff857125e63ac203fc07f00a23cd20e0c04b0ba603840f383bf048e0274157416b8136) (q (ReplayFast.packedGroup 6 0x13ec250410b821604c40a2806b01ae31dc2518249047e07d4805890b16d252e49424151803e334a0a2c10b0262012c08580d704324c54129801b00d64fcc0fb88dd26ee2dd40fc8255019e18c40a284a907ae508c2348215134a13e42d28c99093e315458a8a54828b012c9f981f700364c5412988dd03f209540678b750c62075427b88ff1926085440d8905009626940ce858703722fec132410b8432035c00d814503aa13dc63b8c9302a2128c98a825304a232b40ce8d370cfa042c09e88cd008e09f464f410b82a2042c2514151828a035c27b8c9318ee13ec06b942309ba34dc33e8151035233b4724957319d106a61648d8f082235fa0a8ca5d145e297c0909456828b12a426e806b01ae31dc1eb8145035233cc675853f19e24b7c0a888111dd620f463e841709f233d20d4c06b01ae0b246c483952782363c4208d6b066e325a0a2c06b01ae28bc52d83952782297c4208d6b0289054606b8ced192614dca118ce8828b0cdc5094121892611ec529410b80d601e403b821901ae006c98a863104a6095447988cd026e012c06786310036070c1388b9b1ece208c27b84a8820320ec48040bf817651ec37e406b821601ac34f810106a606a406b806b0d3e04840a280bf02a24fcc9958e388353012c06b8b2300d61a7c0908145017e054498a825302024fcc5488f69019e215c28e898c82a3126c250934f265605444b54101817e051409080d700d61a7c00d8101093612849a78fd70be24cac79881bb209a054609d8a8c8203035c591931504a201ac05f83bf02422a24080833516ae05445178491035105462ed839e820302fc06b8b23262a09440908a8900d6051434f815108de04040d48cad108233da0d4c1a90da232b44208a2f121a2cca0a8cc1d269d05160a28101164604840a8806a82030404035415182a22a2451781cd19ee2ccc82385db077d0546544870301ae0b0c530938913860b3c0d48a311665051606b8b23024201ac34f8f4113b22e245ae87030a260b3c5a883871a620d245b6412180d61a7c06b81211a364cac9f9412181ae01ac34f8121139602fc1df814502a20e44944835307a5051606b8121017e189c035869f01a204d40218145052a0e44989859909ee4c0c33a81da828b035c313813500860344035869f0242272c05f8ddb027619ec27b901d166504860908355017e2c8c035869f0036183c632814501a209346ed932b1799093606b862700362c8c307873b0722080409d8b48828b035c05f83bf00d61a7c0a281518f12190c995828a828b012c39d80d70c4e37641df8d3706e5048605f80d716461cec313801b035209449b9829b024206d40d681bb118e05140a841db963a2cca0a8c0d70c4e2c8c0d482510536079c39d806b0d3e022c4e581511dfe3c442db8a87077e0d4c2ed920d0a2a456c8d485b303b506a62268ca682a3035c035869f13962c8c31382510536079c1df8c390bb60544161929918f905462ed92991425051610081450dae23920a2c20102a20ca420c412185361b7470a92bb065235c2080c69f1e8102fe4ec8b5d039601ac25b8b8880d7035c05f81210216179403587370c4e4cdc1538df080d706a40358b5d13b202fc090810b16da179406b86271646006c77f824b04aa09446b28b510fc60e1c5c0936d0f3a205427d9445170501ae05f81210216179406b86271646006c03581011dfe09541288d650fc613e43764101817e0484364806b0216048405f80d70036189c348895b1446179439b890f0fc629640a28a2f03520e1ca0b831925fe1ca46e88a5714b2295429a84ad0f4101ae0d480bf0242042c2f2873701ae189c2e9801b0586335c03581010d22243ca0b895b0fc6329c677824d063233a497f86c906ba3744676435da67e1f143fe87ff19d50c66025801b0bca1cdc313890f0fc61a4498a8c850d921f1a126c0d700361cdc313890f0fc6335c237847d19d2123c3878f6682030b0c66b80d7020211bc23e836319d1040616180d71646042c31380bf0242179477f8251003609546b287e319de1b3412581a90202329c0a281cd288e20343cb8cad06c106a667b8a6105862e22095caff19864dec6c940bf817e04865c38a5f058633d205fc0d7164602fc4ec8b890216189c573846f0c1e35943668b5d039613ec2508b83262a09445a883871a1a2dfa05fc10b164602fc53080d70c1e3594366862715ce11bc5178121138603dc5118387068604ac0e78100825720d43d484fb102a4e5454441218736481c080c4fb151102fe59180d70c1e359436683bf003623bc39b86270722079c161812115c207140809373104a4aec05f820119de13e463e8567028633b41db83390631048659180d7077e0b0c3078d650d9a006c477839101ee04060258cf70e6e035c3138cad02022ba4491867a8203012c65380d7050e022c19a834f18fa24ec94482d309f233b4afb879b0f1e1e641ae824b0e8e4c547ad8ce907c2472a06bc6091296017406b81330241035e1c98a2f01ae33d409581a9129604043f981cd2aaa204441e841718fa0d2c09041018096035c1c98cf5025634dc33e803702022b0c840801b1296013c39d81eb0c1e2c74126865d066a118479c43938256035c69b867d006e040456181a92102252c027853d068a55ec3f9873b03d6093602581d1006e2c7432e858109ee) (ReplayFast.packedGroup 6 0x3ce02580f28a37012c6a1451580963412289c04b0ba113760258f708997012c28d44ad80962cc20bdc04b02f5124e025855888f7012c50e437580960dd223cc04b20f911de025908a889b012c7fa444b8096314a224c04b136510660258ff8882f012c7ce43e1809626621e2c04b1fcd0f0e0258ff082fb012c0be43bf80963eda1dbc04b1a91097e025825e8643012c19043b380963772159c04b05650eb60258bfe873b012c1ce439f809637121cdc04b1bb10e4e0258d22871b012c4d2438b809626321c3c04b183d0dfe025899e80c3012c0304373809617d2031c04b00c50dbe02585c686cb012c2bc4361809616821aec04b12750d6e025893481d7012c0754349809624b219fc04b0e010c6602587c0862b012c32e42d58096248a15dc04b12410ad6025891e854f012c489429780961e02149c04b11a90a4602588d2851f012c45c427d8096226a138c04b0e3d070e02581c284cf012c64542659a6a291423b8d2684ab170c12a4263825e0f3c3584255809617b43f18930849b27545ad847d16bd08e602582930d6508566ed867481c3136c07041f985d20c0487883ff21d507b6181803683b7012c6fe801f20d507060458ba913da0ad45eb41518096023c13340d781ae077499b40d7869e1a440e0834f0d22054422480d682a3035c02593371be2054436281db069e1a4400d81ed2a2e239c4688953078624c4305829c83db012c2cf825e83b7012c11d80d105c61f0450c887683832ba406b4151a66e0b5c6f8801b02a217242fe85a882a30d3c99b82d702a206a448787370c3106a633d827482a3012c6f8801b0b8a0b5446c893081af2c9c6b589f4819753842ef40c589f6155a056c5d70bb22d6a041c04b126101d6386862080d7123c995400b811601ac0568be9011601ac4f78bc30396002c19a8beb28ca1e9c41e8083176e19b4355406b81ae01ac3038611035201d2035c07500d608e40054075818a05440628cf700ea01ac06b80cb0b2e167c12a860710b207d40da8c7d0f1a329c1d282ba819718440628cf700ea01ac06b80cb18fa076c32281190381076e0628cf700ea035c46282cf03831e346534151815a33d2080c00f003e0402065c1f5258a094445981b50256189ca0b842104fe3d82062c0830016035c03a80c50c4e0544962801b02564a6c06588dd037d054602580d7018a189c03a806b003607e411b81d102a2046447282970cba109c080810702ab02c40234151809602b406b806b02a207e419a80c50c4e01d4381873b059e0554420846f0c1e126c067821508d249fc4cf41559b160d9464a415180d6035c0628381195a4e8408c412b801e0542085c3a503d901d603a80c5858e002a03ac0d702aa1cec0628251262a1284041806b0016031406b825102aa1c0c3139373036a0dfc95c92c5046e4c549d0810b03521cec04593f11eb630cc24d845d0aba14c492c88130cda01d2062c10b0016020c0358155035211e406b83ab018a092c96282370c8a1f745ce40c582aa002c1d584790e760cd4041810b173a0704237812b018a076c4208364838311e40d487dd0276002a0d4c05d00d50556025806b01ae189c00580830216376408c83ab12762f1208cc60f0c4e006c1289373258a06d40fc85a9104a197c711410b80d6035c1a880e58096006c37c85eb0e6e189c365892311ca07e41204075960202b4072807508f233dc6628d93038e58a43d3879109ba035c128806b00364b1499781e703ea07e40da8c9b062a0b4471140e5866a002a056c00b06a201aa03ac06b00ea364c1a8800a80eb33dc0e3838b02821cbc1a283c70f4e1e8c3c8879700ea326c041c06b0696002a03ac0d705a6516c1ad81e704964b1426e4073819e2162005c06b0216002c029c05d0491002e035807900ee035c00d807511e21a3c085805d048207e48a786270016040430788e5003e043c5b181b91faa033c14895fb023201cc9ba8b9d00a612843bd8de106063882029c04b021e1cec553400b81ae01ac03a815b0216017412081e7229e01a404588d713de2f0c5e783b3176e072c05682951a3613dc2378bdd17c215ac061868907c24df408687f70ff61d6c3ef80530f2a1d9c06e844b0636020c072803900164eaa056c08b00d62f3c4f780d700ee006c03a868f021601748a7807917ca1244056824d035102b6045806b179e035c085805d229e4c5461984a120ca32843bd4075809601ac06b810b00ba09040fc914f00f2006c0458155035a06ec067829110ea2b5459882630942126c83288c525c602b40e08075194247f2131c04b01ae006c03581550216017414a81bb00f206b4598824103f2033cafd88750522022c0e08bc3179e2fac0ac8bdf0736153c1d782198b02366a0e0c8e51b6e0a120aac04b00d6035c085805d048207e48a780790c4e006c99781550e760704472825104fe248c5b341c18096180c131898c82ab012c06b801b00d6042c997824d00f201748a78077043204c44c681c102aa0dbc1b4838d051d0936025807900ee419425084f9024e04dc2ac8d2e8433012c301824b00d601e403b80d70036022c6508251043211bc24d8e7308d1086609581db067e03166538ae119e2031467b41db98f22b4464a80c5193504ae52f812b1b1506e602581d1130d06a65e18f9319422f945f588411c7e0e041d68158828b))))) (q (q (q (ReplayFast.packedGroup 6 0x7440da81bb0ed206340ba82830a9105d6033804f0b021da40e881b5031a06ec25184f70b0e046c087804b09f6189c0ba853f1c3a4c2c33e83a9163a262c69c851b12c905d6033804f0b0207440da818d027b0a0c3b4410f867e113422d84a30c4e043a08dc04f00ce160454b8a65027a16042c384f7023504f6027858100ce2a5c1418a64823738741d48dbf28964d7435783e0809f019c0e8811b024e013c2aa8a65152e01041418446809f019c027811b027604f40e881270082111c6f3814985060c2a09ec00b03a2046c09384dd03a2046c0a484fb0cfa04ec0278067107252e430c919b027a03445fe82e30ded04f60e88067009e046c30c919b09ee52e426181270726160c27d867d029204ec02585a700f204f40ba914f10ea0b7c213417583b6100a0a4c04f09f6217a08dc04f09f6217c08d413d990a4fb208dc04b00ce13dc27d811b0aaa053478987031bd6148c263867d1a8a002c708843d09a1046e0258deb09f604bc0258c85009e0b146a2806703a23c7c51a80bd001613dca5c906d0986225c23a9200817b13ec33e404f8096013c05e8295035d043e38d8ba7098902f6755806709f6074402e8fd71bb61a6430b80bd265618a40588070809f019c27d81d1009e017475593d302ea3f5c6ed80bd80fa185c8cd86de809f04ec09393d30a521cec755804b09ee0a5446286491a36013c2bb856f040a01541c8832707861bbc3bd8a1b00160f04597404f8e76192414a84fb009d017e813809c809713dc27d81d100be15542c08583017a043c1cf862d077241b427b805f0b02046c0dd806700964c2a08dc1d109ee043c02f85830aaa018c20c858126c202f45e38067064e0d241c5825b10fd043e02f855503a206cc26e80670366074402f858309ee15540a5841900b604f42c080bd036a034c83640bd89220fcc15d814b25c9017e27b81d100be02f40da8459092102f627b805f0a5e161c03384fb03a202f40e1818d073a0e7c0c783ad021e127422b934709fe0f8437882a10d6102f602f858709ee052c0a680bd07e64b9415d40bd80ce06cc0e8805f0b0e13dc0a5814d0832016c09e849d20d9017e02f84f703a2046c093805b2906541c2cb80bd0386117c0cb405fa7a6019c27b84fb03a204a402f818d152e0e4c0da833f0b4219f4378405f83a2162c38393d309ee4d8403384fb04c6018c02f814d067e06dc4118bc724fe1d4c0a441b784c6017c27b81d100c6053419f814b01ce006409483350b161c149b0806709f60fcc2cc9347036e2f343788b2510b207f2131c4f707ea0fe42cb80bd09f613dc1fc93470b320fd409481d10b161c0c9e980670386033c22f8c3b0986052637886b0823707442c5870300ce13dc09e895326320444a1484bf1d02165c2cc8ba309d6148c961406789ee13ec0e8801b024604c409981070cfa098c0b8816d029605240b7814d11e2019c9b0809d0236162c1c987051a6e32b447584250dd9046e9b0814b0b0e128c22b83f108ee046ca5c869c80cf04cc131816f020e006c478814d029605b40b881b50262048c27d81d100ce002c1c985870b763e1c17f45bb83a2048c131814d09b90bfe33e850708c2531c10f82ff004d098e083810509ee074400d838d1222124413144618cfa3514639880a84c713ec09882630b0204cc0828107071a160c43a812f1bd6217c2ca803084c7074427b82630b2e0e7c1c684fb08c2531c2e3446183a213dc1318597073e0414083838d10ea13ec09893d31a5606ba1c9c4dd04dd098e0828107071a21d41c993d304c6002a1c9c01b020a041c1c685bb10ea2444099813103a2128c04e8ab100c2171c1c9846126c9171e083810510ea13ec33e813302623b2409745bb826204cc0828107071a07442cc85bb003621d448881230b8e128c04e82b51e8e0b5c49545c7a7a618422ddc599109a027430845a9856a4b945ac41fd81ae07f41588a148aff006c43a82530afd05d60208175054d169e00d807900ee06e22d0cceb1aea0b2452a459d8036116402d81b88aff23340e1449180c60fd20fecd0919fe3404654879b1901035e2bf80d706a23cfa06bca0301ae2cd41618c2881af035c0458bac81af035c6078c370afe280c3698c290396168462d87370bd613ec37c8ae918be316433484f90922315c68a8c4f0c4a09c436690291889035e61480d70b3a316a06bc57f01ae37c40fe93370d221b4c2f58ae90cb623922cad1d903d515fe5018595189e30dc23e8c5d0b4e316439681cd0afe20643d58c292772317a2d3cc5f1406317427b8c57082230a22d1c06325fd16562d18c59186e3174614859514064f3461445a38b42316c24e8c290e76169c2ca85a28b4f189493545a39406072c62e83452c521e9c41e86ad2b06317a2d0cc290b3b0b245014595872a317a2c2c589073915e66d88964879309cc41842f985f20f2401b82f500010f2617b83c8880704bc6fb8e0d080638422b8c197290633ea2aec38b1fda034a025d5072906165c0cb849f08be0e2a01dc04b007514e602585388347012c0d141178096045a046c04b01190a9602582a48ab3012c49e408f8096023a2a4c04b1b91151e02585d480fb012c03e44c18096130229fc04b132d14f602590508a6f012c3234535809640e218fc04b063d14c60258d4e8a3b012c36344eb809613aa1b8c04b06e1) (ReplayFast.packedGroup 6 0xffc2068f790236384a114c8890882228a08bc2c70c1e002c058809b012a045c44484390072221411485110a1622041ab822b114a096e02e807c8457103409d88a88453006c2b38565085210bc312800f003e348424783b90e7636ba08bc2c70c1e02c42b38565022e16046d741178c86191431e85810a52006c19a86fb033615a42b284a100be370c77d8d0a80bf0acc08b85110fc614342e7805e8163026c058809483fb16cc1119034816313640fe8e4b001613642698faf016203c445184391f2208a431e864506e908a645184391f2208147bc82c71e9608a40988e12845308bc06a851902e90816273852e83fb134c13481fd1112391c2c081a3001639041e782051c5e02143ea87cd0f061dfc41882891c52169471e90fd02ea393c15c8de8840b159c2b4856503c2180c11541fd89a6137c0fe82050452002c1e7843904b63c040d18ef884b71ad4301825b1d123e2c1d1849f08aa0e3212dc6030ace15a42b28581045712a40b58d531a96191428682b284532244440800b08722afc442420584fe08a444841fd89a6137c0fe820504522234455813306062252114c00b087208ac0d182291d1108ae73f8229830e3b6a102c82b1ebe068c00584391eb107f612583810509008e1ff802303b74aac87e418d894209ba0bec17d1bea08d4766417d845608a470b409b82fa0a0c04d80e1000615a416383fb0952128c98a84f714fd05f604d86188163136426f8e8c815f0ffc87e409b82fa03842b2808b0136128498a8baf01c205f404d84a1262a1914321863d0ad21594141860f015e54040588a7d18c20ac468540b180360acc08b87e30b9e382c097818d0162184c25e8517176106365638c6b004d02be2b38565150a31a41588d12813705f404a856b0ace15a424e809b1b3e13d41d3409b81160634141817d093a3ccc00586450c8618f400d80e1013615ac0cd86f50ad2540405784f71606331ca208da2815f02bc2aa814d14ca10b44af8525260a03c44308696831b05f424e80950ad615a45f784f517ee2fb43358bf482fb038404a8891011616c40c6873b03b63b840be8649110a021444687d5007e1e0c3bb883110da075c14388a1044a21ec45441db83b602520c6c0e1012a06340edc283111a0c24415402180422d941568c2c831b022c2b5856517e64c545d7417da9223aac05c40e18502417a04ac56b0ace159443e80951c36038472a808b031a18d43218fc7081a13947c081a702fa0a0421093a517aa2f4c36e8c3a831b038472a868102fb3c2c768887d01c2395404580951c3616d411280ed117a3e043b781a70f7602147cd40e19da206dc7cd887d01c23c2ca458f81012a386c2da80ec81c309cc0db8f9b012a386c2da818d012a386c43e8f6d13a21144776801725fe09847e3409583b621f4070817d1f8e02547cd8ed1007e3024785808510021f520edce55012a3e6c0dbc439001505f62e1864308c612a427a85ec812b038443e809193a2114404880950b0a1282070ced11f0221f42b5856901c23f1c32189091dda01442de83eb0f861ddc43640e19f020ffc87e87bf0e7e1f3c3d78ee91ee603847cd817d010a39546048f0a81c306dc7e1844101c2015c72a41b790fa3fb4a2a818f88aa0e2a0c6c0ed1f0105f62da87b282eb15ac2b4804d08020f9a0b9c08b044a075a08dcfcd021f02442ac40ed811600fc2b58569044a013420081d704f60f9a033c3af01d9017e7b58530809f0fe422f82968097013c0e884f70b0e046c087806709f6012c33e8b1c8097063c02784f70236017c24e804b0f261ac2025c18f00ce013c0e884f70b0e046c087805f093a05d4025817d13fa02c42c085031cce11ac0b9805906624c9c38a8dd482fb13ec1a5867d163a0c5a025c04f03a2046c2c08067031a32d4033804f03a216040c7818d036a05d4089805f093a012c482846d058e27f42d38dbc82eb013c02f849d03a213dc2c3811b021e160403384fb02ea063428a867d163a0cec2d0906d0a0d05d60c7804f00be12740e884f70b0e046c08785810096019c27d801b016202bc0ba88cd120a06dc0be87690b4e0aba0bec0b102fa05cc1d2847b1c5906de02f804f0036063c05780b1093a019c163893e82eb4b0c2cb8174831f013c02f849d0c3105d69618c470895017e0db804f0946017c31381750236161c2c0804b00ce13dc27d81d1053a063c0898951064e0da42108192831f128c31388ed021e0e6c58e834106a6063c283828107a106de02784a300be189c0e884f70b0e046c087806709f60e6c58e804f0946017c0ba932f1166012c42a85810236019c0e888ed09f6006c19d81b7025204ec19381b90842011a0dbc4a30c86002c2838c090491017e02785810236019c0e884f70b0e043c27d805f031a052c0ed8335027619f40db8f1f163a07f20dbc067009e074427d867d09ee161c08d810f036d076e033804f0b02017c25f81d1031a05d408d84f70b0e043c27d81db2631063e33e8d371ac62dfc6bb834723e5017e0ba804f0236019c0e884f70b0e043c27d805f0366063c0edc5a70cfa06de58e8f3e831f017c02784a302e6052c08d806703a213dc2c3810f009613ec33e8b1d12ce190c013812e80bf05d402785810236019c0e884a30b0e063c1c5834912a2070c04e805f022216a42cb83a50c2d05d6027858100ce)) (q (ReplayFast.packedGroup 6 0x2c67098ec701363a340d080b106023d2a0d0c09b1d1a014401e81b10ede1cfc3f4817522263de41028fae8163008c36180b11f7a3ad44368ee68163026c74681e10bee0c1c1398f6329d63c0a028c0b109b613547d780511ef206847de83ff21fa1f0c3bb81e10e223b1a0d0c0b109b613547d7819b9d0e008a058c09b03c23a3422084cd1d12014473c818101623a4a028c03d00a206c20c0c5ad03c200e41ff81db07b102c6011809b1d1a13347438e88807b0604131809b0362078401185670aca00f47c88e7f02be136c2a988070f6a0f7429b8f94807b060413181b103c2008c8c987d1100e066c29b81e1016216b404d8fbd007a3a4a0cdc1b101fe16240f0818104c6464c3dd87af0136008c0d08e8d099a3a240fe8e930b5a1a8c3d98def07fe066c73c41fd8362069629b8022834306040d8802309b613547d781a10a6e3ef20d0c1b101fe16240c08263004616b435192ad1c260ffc7bc819b89ce541c22c85208303098407f416589aa444a07fc1b100460ecc254409b836205942508165034a026c131802329ba15840fe81b10456061c35a811b0a4e0fb40c0409b82ca15940fe81a504f64d746608d7301fe008c33486fb0342066c37a8d8d0462008c04d865902ca15944bc856b1ace03c498281fd029a09e213dc0230136196498280f102ca15ac2b28d6712f207f4287856104f30dfc0838910813703fc0d2816503fa15946b9827b0ad6359c04d81b10046158413c818084f711742b28cc1004619a437d81a103361bd444e8d8d046308c457e41fd8ace15940b28daf1aa60f3c6c2416583fa012c0d2827b09ee03fc01186690df606840cd86f50ad23c546b783d51b06117465f816484f706c40d2858104c507f602581e109ee07f2131c1e1087211047c8422b8ad215941158d4a834b06c40d2802284c316040d84231871e0592115c5690aca35f41e78daa84532aec73141b1836208a4115882b0046077444c867d00461b0c17388948457008c45586690df606840cd86f50ad215941c0867d030e13e427d8dc3161e05946d542298452002a0d8c231114a008c0d88881045651e2118c1b1110207842b385650b5a08c411488a309b6057c4c88f20846316b401181e128f208c444287b307fe103443c88a90d7e016c27388bb0a6908c63008ed3003e3a620d8c1e10046135488987450f6a08c40058439110a51f412a88a5107e06c44548879021e539c22f855c84ab190431d86c1073508c626a91130fda20140f085670aca08a488a88a284571b0401140a5811600b405241fd8ace15a45868aa9013e29ea050d0fd0142385a074c65301d212e20f0c023111206de1d98de6834b0ecca3e41a3886e002a08dc5810cb2379c33a8e450c7a0d8208bc3ff03b606c2071c279004502862b5856921b1026e2b485651af902562b58569141d0146273845107ea3684425858900c5008e05081b700a2026c444847f0136222404a80510142008c70f80e309b2392c2c085651c9e04c46f4840d01162f52071c8890aca038c725858101162fe2071c56b0ace15a421b81170f5e1cfc3dd87e9083a106c7dc80070b26391c1f580e31c79045e21b89491c49028601181a300a2026c04a8e411cfe02847b78885022e3e4401c858108fe3e540d2840d023506962b4856506ae49946a540a18346221404a8051013639040118e7f022e3e442b2858108fe3e541ff8d2d17aa02845254117915e1ebc39f81171ede05d408dc1311c0d045e26c88af0f5e1fa47dc8f8b01c70f8ca3640238346014404d80950ace15940f0802301c6137c08b8f91115e11040fe41178b02022c2b28bf881c7025404d80510346008c11585ab034900f62b3856508764452011c22b03c2390401187d1010a417c717402389be00f40118e3d0ace15a42b2874501c6391c30c863d0c8a022c0058117086e392c286827106de13c408d83f284570784115847f1c9d08ae26f822b08fe3e520fec1fd0f6908ae2d880b083fb057c24b41e1911222142d881a589be02c20d1c0511cd1046e24e8c00822f15ac2b3856517e21274601405180a2025408b889506062232058c43923261f2c79240518236014408b80b10016110421c81a31e963aa479e8f511dca0ffc1d88f368347014400584390882046c0588269012a06947de8f951d9a07f43b787e91f72068c7d941a580a2002c21c8441012a08c4352822b06063ae476383b11d65046e32180dd90be184402fc6b70d8a0d6a028c09b0162017c321811b00a2170c2f681a50c8615ac2b385651b5e366422b825480a3026c058805f0c8638f406e8051034b15a427a8cff1b5a0b24537405184d215ac2b485f30bda08342db85c51c5201441f581e10f85037671e86430ba6000c37f819b034a1bd42b28d411b66100431c88330eba0374539405f8136045c71b82691c9e08c402f86010c06390471780850faa07863bb88bd1c49046e0f081df0da638bc1448e2880bf184404d8e4f022e38dc11880950d4a08ac71e80b10c1e18f4322801b0016282402f8e4b086e046c720405f8ace15a42b2858128aa372c02f8dc084570ffc7cb90fc823715ac2288d9c822f02c404d82c7001618d408b82290c8608ac7258e4f086e39041308de91c4a13a408d8e3c84c315ac27287ad1c7a3db4714422b8016110421c8fbd1f2208ac7728ec68457) (q (ReplayFast.packedGroup 6 0x2600e86c9001100760a2860f0e6e006c3218a09003a183c39b801b0c86282400f80cd00f6008a00fc60f0e6e006c321801f14110076004863d0e6e007422c8281262a04bc09c831f02662e42011c281262a0a0c589812e803f002431e851d0691002639b8ae7079a4d3c3118009025e04ec6f5942907ee57ec224948e80130f347998ae700160a0c1af84fb083e002492c830922ed002621b9249061245c2002c05d0bd9000e00180050046170c003c6c10bda01743274005800600140d28878800700140018007001204cc73c4009800e00140018f7d009a008c01c83111eed001e00280031efa21e402680090046001c7bc81850079001e00280031e6e3acc00383011cf1001e0028003000e3cdc078800500063acc00482fb18363d52003c00500063df4026840d1d6608b40048f77006600e42668e791742011413492328007013403480090006001c00f888d114a3c3444a840d00a201bc4408039099a22ac5d082fb024604b413480b3105501be011856300dd014600f88a5009a223400388950006008c028888109ce158c26386fc80a300e445582e900a1007e00f8007009a01a42b580e3010e01c47de8f511f6605f426680891f2a11447b68245171502260048f5106023a4c022802311863ca416d951880e3021c071801f000e013403480090ad61034116809100663ebc01c8e8d008a01c4124813f014e3b9a019c22d081a00cc2b385690112133441f87af0f721fa43a894d7096902260448f44812311447b6824516dd02267c584371fb9021e071801f009a00242b585670ad23b347608ec7081a00e42668e5b008a34d44aa8d3d1a7e0fbc2288d10803f001c02680690ad2007c7668ea909ce16942068235010d007e0268069000e007c2d28210803f001c02680690ad2007c7a884e70b4a1034043c24516e5007e011852d01e203ec18082e91cd5001e0268007111a229409988ab0072220427384c705ea2262003c0230ad615a40718133000e3ef474984db003e3ecc273852d1b2a03e422c8348803f3b3400481650e8a1ed48318437034e3e52003c0230266038c361804d003e021c01c8e8d099a001a043c04d081a3a247608faf09b63b9200fc0090046139c29684fd0022007c042c04b016901360028023009a04ec70288a91bea021c07181331c2637bc26d89490f5e1fa40b283111c1d01360028009009a37fc44a801d1e6d013602680851be9021e45480051c0a038c7098009086e069c703408580120c0417482fb1bde37ec6dc8e02809b0134446813100df0c04455404d800a013424c8005009a0c04759404d803a002201ece790072046c7bb401d8076007201cc4d522de20fa00ec01b00822334635804b0b3a1282003c0230ace15a441f87af25221fa425a80e901be39acb0c830f063a0072002c039034a008c01c8005000e046c01e83ff1f2a068c7de403d800a001c01e819b07fe100470b403d807200140048f2f028e063c7994005800e00e400283ff034a3eca003c039000a0024003803d1f1603840d28f011f6602143de80ae807b002400380051d8216d40768e0f0076006c02083df0ad2180479980e10c264c544bb4007804600e4004804d00763e0c1348537000d00ee04380890715001e01e804d007200240378ecd0ad6159c2b488bd17421dbc39f87bb07ce0f948fa80070b26136c211803a809b00f401186590cf21b0c3608f510142385c3e180330ea205f4958403d804619642e985ad0b7202bc39f8821007a19e434f86c30bc605f475484b11bfd00f6057873f104216e42e98023001201bc97a869f28f100ee0048f9500763ef201cc005110200e41ff819b114900e601e88a900721cfc4108009000a22040cd88a50b7201bc97a869f009901be1068adb07210136a3c8022807b008c0028881007a3a1c452403d82ea1cfc41084010046001444086590b72530c01182350622225201cc023012a02bc01e401d83e63982002c005099a1354255801d01d21fac3bf8090803b0f7c00e8033080205d402687c30e7e1d443bb88210072026c72d822d0bee10d4160806e81370024011856b0ace15a402281851e46078c94180ef2a3208a47b5944b1222367a028c00911320aac45140398012026c0c280231f7a15b4791401d80720f7c2b280910e7e208400e85ad07fe16e409888ab1d1a1604a55813b045618d47388f6b12e6177201cc0091bde0614709401d804600e40f380b11bde00746fd4039804601448fa8ec31cc2007476b4005800a1ebc39f87e922260242002c0230ace15a401c9113096a12cc00285910c960f6c1ff8401016239f470b40b18262026e45581a51d2500e63f5877f007202460578095004602448fa8ec302623982048c1750122385c1ff80a08123069445440398fd61dfc0ba81170072014645481a51c2d00e608b87eb0efe02540118039007b228476188a48073045c0d2813b1d9a0c047a84009836203fc2c08051007a06c40f085670aca02c422080090072057c2a988070f6a0f740488f491ef900e60d8803d0136024473c400983c2110401e809b036206040048f491d2500260f08441007215ac2b385690aca057c2a988031012201c39f875f0f6a3c842c683eb0012040a058c051007a026c0d88e8d016206847bc81171e923ef20d0c1b101fe161c01e802308a2016c5368e430735) (ReplayFast.packedGroup 6 0x324c57286a10fb905e6812802682b3020c02182c704fe09240ac8c4882eb3c5c9448ec882b305640cc873901060114142800d0086092411f85c504164c540098011053a25940da81ad1c460eac0c3940a82b300340218249047e171410593150106011414284a703320564605800a82b30044a3e81870ab613e41d586c5213d02c62e28004810704cc0588043003e092411f85c500ba3b8415f80070106007c021824900ba314411f89f503ea1714045800d13ee13dc5dd83f91d7502c6021801f049208fc2e28159000e02c20acc01f0086092402e82bf02b219bc4fb4159803e017477080839826020a058c043003e08fc124805d13ea07d40ba801f00ba27d477080430026003c628815901624c5461984a701c5056600f805d02f20afc2e9808b13ee1a1c083932502b1063e00f8251025d028632186b700ba13e42b785e50e6e006c05086b70bca09f43f18961018a028e137800a8143189405080a281b7036c58d418d8d1a17946944189819a117c0cb83f8824334940908d6908fa29720c2c46f07ae33ec24d41818c4e18945d340b98172022c5ec8bdb13da012c5ea8c3f1d7e15ec5e840b981163f845ed815907420ebc05c8a070cfa42920bec025001505d6045817513d105e604589f2816302c4a07808282eb2ecc1648bb882e7170c002416584aa242a0afca511382292c5168a4f0cda07220a3ca4f1aba0b2467241358e0a1c3438a9427063100ae09d801f0c0e04ac06093f3028e04d4136829b0086010413f802b09f63efc0058927031900ae00f829b04fe06fc14f82510c0e4fcc00d802b1652002c0af84a12025057e39d839b061500ae2f982c50722057c18b8ac9143600ac26d821882bf0b142f984a71592286a0a3c01f0c4e181c3084109808604220a2c145122a035484382f720cd05164138ff6825b171431385ee8237079406d8718822f165c00240e381c65452081c0830526001207fca4f14a2292c5169389138102be0bc8b81015e2e6207dc27106ce0c62074d35b173e152c5c740e18fe240f206dc3030425001600285f0819701745c68b7d08fa2792058ca71010502364a68464811326ac124407d808602c2039c2270b5e032a01fc03f21f601cc32180da80e7440406d808d20aa01cc7f1803f21f601f431a800b01aa08cc21c8a170111023603990cd011a440406d8635013a092400f84e9050204fc87b40db80e63f8c0469101081a0924162408d807e43ec321807d0a52570c2544089a1ee0ec487c407d811a415487f90cd00fa440438887750f6e1104351808880fb023482a90ff007e43ec321800b087601f2046d0ff007e43ec0398fe3001610dc87c81a71e6643dc2228401011a44043218681077902360398fe3205e16b4a3f87c30eee05cc866408980e63f8a01fc03f011218dc880408980e63f8c01f8635219a0224219807da8fa43e201fd0cd007e16d40398fe30816036c07481730ee61e2c1dd82cc80e701cc770801f00fa08ec070805d29d20a6c0e0407d801601cc046807d21f50236880808d0c6a01cc005801f219a090427490f71eda43e421c802320a90236039861880fb10fc2199055066643e2039c07300fa0834535808d0c86038487d800b025e10fc09a804120a902364ae80fa80fb03fc87d8269011a01f411d800b086604bc87c812b179501f613480ff21f602345b6903d00fa110a07fc643094624249f9812f01c3022c07f820d00ba023487d800b0952570c7a4843721f1023607083fd086610f421f90f721f243fc82a85c324c2023207fc0c121ee0ff487d86430be6242415784fb0dc501ce03980ff21ee440431a84e9219903fe07f801b00b63d94a4180c1022a13dc03c810301f628ac0978c33019e4dcc13f81b91eba43d2081c0c100f203fca4184f7022a3d94880840921f606242ce8137001612b42b0850681ff03fc08190f681ff440486684e90c6a01ce88080ff0b3216dc08b90f7219a089c1ff803f03e243ec251812f00e60b1208bc0ff0207173c12080c081ff03fc87b948309ee03ea07fd101219a16e4045822707fe00fc772863303e203ec02589bf2b85038620483fd220243dc2e18ded000e433444b92d28113022c112863325a6102c20090fb21ee170c00385c3112e31fc27385810112038207dc4a907ae43ea07ccc75001503c61e7800a81db06d480040e9844a08bc86640e789de2a42071c40b207d0386a3584e700320f8436284fc81bf1a44574801b118a00546b2865b1ca502ce010897b13bd01f627d85f309ee07549cd8fd70ade15c47bd807c816303bc47140af8a8a2e5a053cb7d072a2d6a050c2710fc60f1204dc45500a9025618081ec81231b0410a408988ae0fca043c2870da6236a001c0030e9101ee0998131049101c631381ea80df041c0dc405189b230aa026c323156a120c3d8403d8c4e394c4fc809c80731c0c76f40338066356c578854f1a8100ce2a18aa31a8d0076019801d00121cdc00d86c1269e2b9c47a86230cb600e499b89c8807314ec04e8a2b026204bc6f081f90ef500ce3618008803b190c31e800906ca0d8436181a880130074004801f80160b941e783d0803b002400e80230c8618f4073835104ea007a011c03b1f05007e39b8249076e027200ec01d00123b84573401d8c76020c15b80098e6e006c307828311de0024365825f1285)))) (q (q (ReplayFast.packedGroup 6 0x8340838171003623c4024802d0cca12a44f1402da14240c40168fd900da1d343aa80a5010232d490c40df829a052c0b7817100ba012c3c3896701be14ac16585411265037e099890b1cb9036602e820e80eb1c0c03a40d582220a8a062c48702d102460dd80908183077c0b040bd8dd638e2058c3e925f90286a838d6c8137132c133409783be07fa048c1ab09d5020e02e82a48013002400f405585da0c14865403f806e000417582f88013006c09d8055007e020c27d84a90c1e0022041c083007e034400d81310276015404886450c7a183c18582f901f61c342bc409188de12a42c089b9062d020e5a58f41007e034400d8131027601540a480830b0212a40b586450c1e31940ec80fb0615020e2b7813100aa020c17e809504fe39d498a94e68107030401f856f024e04c409d80551b7a0abc04a86451cea006c300809b29ce3194800838a801300240508fd4807f00fc09880550182020c15782c50056242404a8de08107030401f856f026e04c409d805501220c2c005860f04fe0a0c0418223140a539c98a8021025e06f46f040838016038427d939b01064cac4b18b4a81071cec005934f237e346c09783bf01050246098813b00aa02ea041c01b1faa02bc71086a5165900fe098813b00aa0524098813b007e01540059287061a113a02ac0bd006a020c01582ae806b15bc068813b003609540db808301221afc27c8035269e3adc04b857100aa541c1c5818d29ba147a048c0c50a8d020e02c813b0122020c76181790cf902460ef8599041201162cf865b03b100d60488de7027601140f38a1901aa183c33e8737016200d40d440d58c2e13043a940459bce04ec048839101aa01146bc40d587220114062d4790c1e049c00d84fd018213ca022c069024e04dc09880d109f2007406284c501aa19a402283b30725035600d8fd50de2183c4ee40978ade0084a734069a09203842cd4021813a180406a842f0036008412d86410c861c3436a8f7b0a2e1f8c47393811571008630080d5085e189400d824100d2114422a8645093a144c1c5929b11de05340ab802080d3180430b801b165204c409b82410c4a18d46138041072201a404b836315ce0df41708b4b10d101a63128ae70442189406a86010c2e10bc00d8b29026204dc1208c270722010468d828500d2055c8cd838b1696117c4ac406987020e44098801b1652008454b8529168100861c8907900d2008206ac10f013902c600d83611fa901a6034857500362ca41c880af200a41e4564872d033e038419e84c8815f2dec0788b92815b14cc26b8b0a810f2e6c1c54083810e237a02fc3970ae501164ec8b83171202bc5c081cd0d9e3b52021c4951459004e00985510a9a3422009caeb0a962b8a007ca83065900361068196800f04cc00780b1008600440068007008a0274194801326ca04b423c80308027010c022809d00be003c0098cbb025d004e0038043008a027402f80830c1e003c05880df27e2002c71c801304020a5447280e105ae05d41fd4045800e010c02f800f01060b1415780451bd61f841cc8c3306060944a8c8b42808b003c04188772a2e09444328628800f010c022805f001e02c495180d5058a0abc64980ad1bd62da47e9800681ab02c499b80b12546010c04e9361008a017c00780d51c7237ac4eb8bfd18a90356021800f0061017e00780b10106010c02280130226017c06c92a3264e0cbc9b085cd0d2a2394056c5f3058a28f471c83d31db2186c1748345015a275406a901881b3017c083800f0162020c02180d90be60b141578317147a38e433781452a322b241d58b04828b0b5c1288c330cee3b2206cc0b10106010c0228011013a0ca406c863d0c8a03ec95d837105090366021809d001e02c4009800d042e545c103859f0cc6189c3228db080bf02c4348933701b21cdc02f951908ee18fc574405f8e6e02c4348889304be017a06cc0b1001e020c16282af1a3a4cdc021951909f2545c64988771d91017e1d98ae8801f003c021823f0492171402e805f0bd9003e0418045001a003c00880130162010c11f82490b8a01742f68145050a041c2f483ab03ea004c008800d02c2036413b414583ea09fc301949314e205841bd80d9836633e2058c0d909f605140218133047e02c412440d98266010c0a2824901b202c411f40d9828a010c124805d001a08fc2e2820b0106011406c8159125d0366021814504920174006823f0b8a082c06c9271262a08e40ba8b6681b3004416e81450086092402e800d047e17141058287041a022c022800f0332092c98a8c33094e036462a93eb03360354174908883373f6c45e876f0efa0f24a73904081b3129c0d080d9202e0ba481140d9833642a42da80d8833716d40cd41a19962453451082d31421066e27180d90872539c915419980860514124805d001a08fc2e2820b041a022c0228199262a30cc2539143210640448dc85b501aa03620ccc1450086092402e944c832f414c71c4175820e0eaa0a2c133001a010c0ba809d0412166494285cd25123c5c742814516962ba40bcc1a906c105160218e39008a0f4c4eb8c55076605120bac083058e010c00682c502f208246eb817482f30b141578083058e010c9f9817918660a6c53583d31bd63dfc5a54179855e4fcc0218083058e39dc162810704a209fc5648b6702f2) (ReplayFast.packedGroup 6 0x13602f8561009a1402033c13b0c2e41b4012840500ce021431e864500ba165c2cf835b023a01ac250408586960092033d06d004a04ec02e8067009101fe0168e6280f7087c26f8c6e80db0314090406b84860c9435d8fea804b01ac01282c680d71864012c06b003e00540048025093a00ba012c025058e007a034c05b0a69009600f813b00fe0234012839102661914250816b00d2183c1bb870d026600741a79289152203b4073806d08263dec54b92bb075501b61a7801d00da0a12034c39b017a0d4a012c13300d20094005808d0c8a183c0b583530736128403f807b05c20bc40428320804b0234322816b0036183c4778271003a1284034813b004a002c03d838115e9023600a807f80d63e7a034c01f07ae01a4035c13b00d501a61eb846f0029009e68d87dd09ee009a01ec13b0089005600a803d008a0f340348391135e01fca11931519260d8c968817f209619f407e407f958200d2034c015007a01143128d1b001604cc462806900f604e41c0807f05c258cc8cd403d82760056004808d013a006c47285cf015a00f4324873b002a18d45fe800b025e508c7ad849b01e620e2046c03d0c921cec04e80150c1e006c2cc90e9011a02b45609289027e025c12e82d704fe213c3ee408d9c7202bc5ad8b771c4e2df201ec09d0c4e2a4c01ac0ad025d00568df801b09f600545738ae90cb600d401e407f96222d3203dc08f003e0cd403d8b9f16ca277c05981cb019e4dcc540407b811e0cd4633807a804b01140358d1b00160cd403f8b7d16b62ddc053802480ff01140358d1b0016023c366833500fe0e04a75931501664b047718b6a80ff04cc035801f0016023c02286250e06231430789d31d160b84042801d032501ae02286250016190c364811700ba096c0358641081e02349f981390a7a04bc288828b2702023c03f4045801604cc19a80450c861b2408b805d04b601ac320840f1bb61b34049849b00964e0427b867b0a5222ec050828b10860992050c05d0196110c1268487195626da049c04500ba002c3648ddb081e190c035811704b6024c0998675151a023c0bb80990096157c36e804b0756087204cce450ff101160178099093604cc31a8045025e189c9a78049025e3d6c143800b2a9a08f40748a0504b23994050905a81d304bc04580e901e704bc14193a118e6487c8b184e9241d03a68058c3301ea06fc9d240a1847a022c5968a050ef22e147328fbb201642a2022c02f0132011439b84fd005e026424d88c5001602b480584e70142536ca6e8ad5069102861c88ec5080a03a2022c02f0c924d3c02289810b2a1a62022c649008a3b8204cc73b052a192409784f72c2e02b2017c1330942012c27b84fb001600bc1d7836b004e02e2017c3b328aa128431e86450016022c30780f329fe09fc1d5802f115a0d546df8429089a02644748e75163a12240eb876f0efa3b940828ba50142186c1a6824f08290416206904e81e7515400580f3004e351409792271f7e03ee21b921a81e7213c4a38379076a2474140844d0321009ea2a89d3004e0fd4220948f1335018e0e884690c0249fc027c063009d021602584a108b2074400d858f027e0d2414083691fe501060da93ac8077010401d808481e3032401440eb805a0422070cb7916e1028e051835c81bf1cbc1a293c881b7167c30084ae815b037c6f58de1015a08dc3bd8deb060204c406d40ad81be02b412040df808a007a06dca69159501166f58de1015a1dec06d80090262090404a8deb00b2002433e88c500360d8429c80e5008a57ca06dcdeb015a04c46f0877b1bce0252056c13b1bd5029609d81ae81470b740c080f2813326f405640938b820012035c63b00d5015658d80db26a500fe17c803f0606015202fcacd13f6017a047c08f009603a2047c9cf154215445ca407b96b601be1e78b6080db2c7c1a44057809633c468183cf19c1012600f8ee1168a02e2016c1d1020e0414016806f00ae04cc047807b0096012404c860f012601b413f857f1f12053465a93ff01ce0614250926e812701ec0e88107020a00b403780570266024c0da8875109a085c1c34099805a0414083809910ea0aba04cd44d00ae01ec049cffb050a00b40e8816f00c2080a036c27f0125015e016810703a2015c0b782a7099e0744083805707020414025806d01d5015e04c802d020a041c02b8673055d015e04c807b050a015c2674099811e01ec08281070096074404c857f04a605b40a6905927e610ac25380a2813301ec13f808f00f60744049c2810c06024a047c06f00f6041408381d102e2023c301857f02460542047c07b030e0414270406f826603dc0a5807b005a041c0e8801b0cfa0a9c0188e39174a01bc12b88dd00c6087c0c7406f80f60e940828285029e21840374083a806216a03dc01f005b00b403d40818562035a037c105264e04d442d4049a6c20454082810700360194805891100dd00b60828083005a218415e402d8132006c04081d1020a00b414781071222168c02e887500920292040c099010207440dd8083011e0a12052c90b141a1ac4097867101c50266016838c8103020c016810700ba041402581d100360e040c1827f00da02640e1406d803621d44889271141a1ac463186710e4e569a024c05d009612a2016c0df009601740da81b30b4e05b40b7814d02b6)) (q (ReplayFast.packedGroup 6 0xa64014895280db01b4032812f00824fcc66c808118f628b40248ce70282071430e80c30e4a1b443b0884519c213dc66e406d825e314402093f319b200e4040806d0096129c05f406d84a24c4416740498082338a021cb550015010662882c5025e01b4024808900e2094436c8a11008629441ca94650f4e1ea43c8876301ee13e40328a9f148e205c9f78a4905a20102038c0490112293403682c5025e28841c180710db2284402187330f4e1e44afb84f9148d01c60248a21049601c450880850113073c0e38a4b00962702042c049010a2942038c12f00da35ac162404980da0b1409781cb059202340248071049635ac6488d5f010b0b4c19b83830e565192038c08d00920b240e5806d058a04bc36c8c911abe517c044406d98a20b140978071011607d4042825100da0a6414d8381036a4e7a042c12f058a022c0fa80710592051c6af80851f9610446a64085828e0d1403881cb0592357c336804907061b442df85292c521e8c3cb8c51025e0b1404581f502562dd416892a9010a4afcac08af31aaa092c44e832b0535022e03882c9028e32440458071011b0b2403683951abd01c60a383452c223144097807114a20e54046810b00820194524821b2bb90236009814718a201c452893f1177e0e944ed806480e301c4040c2c5025e020406e914e811701243c68d5e810b0b441c2814128921e743b18167001501b662882c50592072c0978251010a1b64648806d1aaa01041688d5f066e1ca41e387a70f224fbc044406d80da019416481cb0286357c39486cf1c762a7a044c4f91a9901b6164812f18a24f6c69d83a5059e3abc06386db0862355400584a300da5612042c147025e314412882c50592072c00993e11922241c6af408186960b12001c7910005012665282c91971009e013808b178204bc02e8049017230fc2378013048207d45da833709f6365a013c12f0c4e01740408d1b1eb6004c072914f146a009c00581010096206c1d580b508c10206097801301ca01748a78a35004e002c04280811449009e005812f02324e8432283a5004d021624d93db00e2122c5124081946a31cc042817d01023292042c84119cd020663d878d19c901ee009860f1e8e3fa482640719422293c510878d14a101ae0b295ba80cf004c120404d943e141c3008de3009a018c55789ba809b141c300861100c6014c0318507143e019c1628635013a3db402640678c860b12031c507008e141c50f845100c60374033835908823a8c8f7406780c6287c283845508a6019c62888b1025d019e2838601143e043c217806309523c14098815d00cb2bcc4e082c915bd018e50f86430c6a141c228804d809a1104833909109d24262026d15923de13a49044047821e539a022c013049101061288e148073338c2408a2c806b072c0e389c6805f025441740258b8a01748744019a4d2035200bc02d2615004e0098025069600b400c906d002e004c1f194c10cf6009451381d102960ad409d84048033005c55e802e802f00bc836802500ba005c1409315025e0064056813b011100668368017003a1894009864507360a0498a812f005a41b432282830036009402e82ef052204ec47284050b9e3a2a00bc01720da0064009860f050a3e9c5694017802e004c00d8025019e04a401e4019a0da004c30780190c8a009402e8d1b0c4a005c00d827f262a00b41a884fd02761af41598047011202642034019804a0d2c8368019004a01744628d1b002600e401a949500820fb42028189024a169a01ac01320da00e4012805d00690106836801b11ca004c0168017004a0fe408a803d0fca49842ab84bb29b500f601681b90b4e055201cc0a900c6508a00cc01300324be40a980cf02960dfa00cc13b20da00e4012805d0c4a192424788c51a36005c2028d7929820f8c105831d003100e6301860d2b1a034a00cc039122e022c1c489e313da27bc84982f2802f005c836802500321014032803d004a41b402e80ad009100f600b906d007a0064012840503ee07ec00994c107c6191431e84a103a60ad470084a100ba01aa01ec019004a41b400b840503f6189408e4019802e004c836860f003241b40128351008a47640668041069100668368025002e019420240178032005c00d8029004900be01e906c802704cc009402780ba403c097807120ca0a54390815f02c6009c1e5802f19ca33841468ce6805f0f1c3d48815005e122c2be402f9ab60c4c6ac402795be2bc42458c66802741b402683b300263b6c012906d0c7a191402e86f1027604e404d802f019e116403d812e802700941a8800b066a009c0098d4715de336c6a286e0804f29e44e28a3314ee561c3704013809a41b43228067076a002c1d9863d004a0174042805f0026020415880d7023204041d58027015611046358fb4810341b4012805d00be346c0058013076a02048368067004a04647ad83ab01f50216026906d0c8a019c1da800b004a0cd4049808d0166027c05280a101be035c370808481672c2c57186a703960652052c2b101430cd4684834b1c6632044288687195d024e8368067001600945848d071b76071404f872926de0ac4665811901ad02368368067001600943368d091616027c15880df01ae02160a0811919990136836802500ba0d4433e813b008a346c2b0804d0de213f427394230149) (q (ReplayFast.packedGroup 6 0xd143ac8e30804f0074000938d14750076242800a802f005c000801c804b012c006402398fe4c140f2401d824211c40014017802e077400e801f8026007a010c4fb0019007600084a28037014448c40178002128c00080131bce0152006c00f000212a4001800100160f3c358800d0002217c00d8013048202b480581f71866033c2348603002e092200dc00d0002004c2f98009000628f400d83d700163c343f0834500dd003600e800c803f015405d800700fd007600e86b70d8a000420b401d8026090400180010952002ca5c80ad2016195c1e786b118664f6c13f8dcc80370004254400d80020abc0098001003a006c000800c803b13e4649819d2845003627d84f919261294006401b800228fc0b2801b27e6000443b84f9062e19c400e80d101d64c0c017901c803b13e44ce80030002128c071401b8002219200bc01b006d005600d8492801f1864000c00108de003c00d8013002e183c00a805d0c7619040b2810300121c3404e803101b202c42e2801d04be239c4ad849b0fc618ac18a932f04fe007c284896718e600949e9817b04d5007e4f186e703dd005e00b873b002a18ec15b8102802b00042378014802f006c007800108de126c06d86168003000400f8625001e008423680cd019206b424e86430036004c0018017001204c403c8029004e008c556813d1235008e0008625001e0084236801b0026007c321849d0006005c0048645037600ac00e802305060e6c03d8e5e8057009c0008625001e008423680c90036004c00f8643093a000c00b8009005201e40988645035a03340dd89050316047c015807b233602dc0518661152900ae009824105520ea40158682804f000400f849d0ac2000400f8625001e008423680c90026190c24e8003002e31ac01340178376005c2b0805f00590086019801300a60082019c013003e190c000801b0c0211540198020806f01e40434033903601dc04340218012000400f84550c02190c00780130006002c71c808f005a127c1c6800f003e190c00180131db20f4c1808c6e803f0004007801319f6005406c8020802b000c00780ac8003000c00f800f002a007c000864328aa011c011800f004f002c474802707fe0d3421c90aa804f23a4220843707fe429a00fc0010026014c00f40018006004c0008053001e002c013864309420f4c4458581011e00b681d840d2c05009e009800f2a5201ac6f540018016009c00980010942515401d80628003009c322863d0c8609a4007801b0c6a0004016813128aa299c0238e7511d201cc2db85b911ca0a441b28e0c805b009c01d84a08003009c250803b004e0004a2a80471ce9000601386430012183c31e86450026090434f805906060c04174839b006e000423b807d01de0302013c00f00060056056805d0011003e009800f2016027493982410011003e013800f001201740198015118a346c2e794290b4a016c00d8023001601e409b803912fe0e4a013c00f001200cc02e85cf28524d8402d801b0026183c472802d004e453c95182d901820eac078803c80735374a6d8137009d00b6007800900ba00543128ae70262004c33e830a802b18940078645005a00cc00485cf285204c400d8013002a01ec472807506ba0b5401f401580664d8427680148067003c004805d00cd00b613884ed00d100563228372801f003c02e8044801f189400a80130c82040c0b985ff04be003c944809c802b004c00a8ac101390056312801319264fcc1f69289002a19143874015802a007a015cd870751009e009824104fe2f22006c0ad0007004c001812f004e00340158003004e00340168391003e04bc962824b04a22a7494d81bb002d00b60978003004e007c00692c504a24a6c0b281bb013a0344098808305ba00fa006c003025e189c013801f0036003439d804b09f6002c23389bf005a00542c080090c1e00e44f38cb30a0900b627d932a801b010c0018027001a119c39b812f0c4e007c00d886700ae0104016804913ae2d6c3178b77014e072c48785410d9a4ff2016c01b0006009c00f812f001a1cdc433805721d200b401940498e6e006c1a18339145a338463d81cd0a82243c366827527fa11cca3040438006009c0248b7c8083000c013846700c20382019c0330006009c233804300820186338804880af189c16a88e48093339c1618a5080871584905404196b62df4abd8b76801b000c013800d022a119c5fe802d201e01044eb80af16fa15ec5bb402d8006009c0048016801b000c0138bfd0006009c0048003004e04bc6108041012e00b40e8931900c20032020c0ff05865734672403984023ff2001c003028e01040408c7b145a00e4670836d039a30c467340398082000c0408a35145a012c0328cb719ce012401c8013153e19f42a795c4807312340054003808200e46528a2d0006012c02b8ce706da0734368800b28c24da2001c0410072329403681e7010231ec5218a2d025e01940e2814100860b4c0014043808228b40328039194a092c0218ce680074c5427c8cd919ba030c344810d00060c6a01cc041025e31449ed8cd9007203dc0328a9f19ce19c443181e880db0b141a882c5048204bc6288041145a01240368007048e329401680651eba050427d8ce10e6203e2036c2c506a204bc628860700360b142f4812b008201b4652825126ea) (ReplayFast.packedGroup 3 0x680210002000ca5c8ef10b12160400e8013009613dc00c8005000e0024982807f023500260008017297216242c08b1d0986024400a935d0756213c00d40078022001c9818b1c800b007400b80210002001419d8b750d6100160108001000652ec00294b91de216242c0801d0012003c1348013009613dc0118019076a002c1fc804d05063e3c7504003804200047788003003d007600094b92976005c34c80cf1205002601080010026083400485f31c71000e012800d09f6000c00e802700022c5c01a84f7005212dc54784871b1d00a66e38dcf0d0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34767 : (runProg 6 (evenMask 217) (s34767,get4 s34767 0) p34767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h72 h76 h82 h88 h90 h96 h100 h102 h106 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R Z6761 u82 82),(R u1 Z3 1)⟩,⟨Z961,(R (R Z4804 u72 72) u102 102),Z7672,Z961⟩,⟨(R u34 Z1822 34),Z5404,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5986,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4016 u72 72) u102 102),Z6937,(R u1 Z201 1)⟩,⟨(R u118 Z1112 118),(R Z4892 u72 72),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2040,(R (R Z5601 u96 96) u106 106),Z2040,Z2040⟩,⟨(R u63 Z3019 63),Z6140,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4436 u102 102),Z7115,(R u26 Z478 26)⟩,⟨(R u26 Z1302 26),(R (R Z5164 u102 102) u126 126),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2300,(R (R Z5733 u96 96) u106 106),Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z6327,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z713,(R Z4624 u106 106),(R Z7289 u82 82),Z713⟩,⟨Z1500,(R Z5280 u102 102),Z1500,Z1500⟩,⟨(R u108 Z2491 108),(R Z5805 u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3524,Z6599,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,Z6821,(R u65 Z29 65)⟩,⟨Z980,(R (R Z4839 u72 72) u100 100),Z7717,Z980⟩,⟨(R Z1896 u33 33),(R Z5453 u126 126),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u127 Z2834 127),Z6032,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z263,(R (R Z4048 u72 72) u126 126),Z6988,Z263⟩,⟨Z1181,(R Z5066 u106 106),Z1181,Z1181⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5639,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z3073,(R Z6174 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z593 76),Z4496,Z7152,(R u76 Z593 76)⟩,⟨Z1371,(R Z5198 u100 100),Z1371,Z1371⟩,⟨Z2343,(R (R Z5751 u96 96) u126 126),Z2343,Z2343⟩,⟨Z3264,Z6428,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),Z4684,Z7422,(R u15 Z734 15)⟩,⟨(R u26 Z1519 26),Z5310,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),Z5824,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3613,Z6638,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,Z6856,(R u65 Z62 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z4859 u72 72) u100 100) u102 102),Z7795,(R (R Z1018 u82 82) u88 88)⟩,⟨(R u34 Z1942 34),(R (R Z5472 u100 100) u126 126),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 Z2896 118),Z6071,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4210 u96 96),Z7021,(R u15 Z308 15)⟩,⟨(R u24 Z1198 24),(R Z5091 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2128,(R Z5676 u102 102),Z2128,Z2128⟩,⟨(R u108 Z3111 108),(R Z6211 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4540 u96 96),(R Z7194 u82 82),(R u15 Z621 15)⟩,⟨Z1403,(R Z5236 u96 96),Z1403,Z1403⟩,⟨Z2360,(R (R Z5770 u100 100) u106 106),Z2360,Z2360⟩,⟨Z3320,Z6466,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4758 u72 72) u100 100),Z7569,(R u79 Z754 79)⟩,⟨(R u24 Z1617 24),(R (R Z5363 u96 96) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2622 113),Z5858,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3649,Z6697,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,Z6900,(R u65 Z128 65)⟩,⟨Z1071,(R (R (R Z4875 u72 72) u102 102) u126 126),Z7841,Z1071⟩,⟨Z2019,Z5495,Z2019,Z2019⟩,⟨(R u113 Z2955 113),Z6107,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4330 u100 100),Z7067,(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R (R Z5139 u96 96) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2210 u44 44),(R (R Z5713 u96 96) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3196,Z6264,Z3196,Z3196⟩⟩,⟨⟨Z690,(R Z4580 u100 100),(R Z7240 u82 82),Z690⟩,⟨Z1471,(R (R Z5261 u96 96) u106 106),Z1471,Z1471⟩,⟨(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R Z5788 u100 100) u126 126),(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R (R Z2400 u102 102) u106 106) u126 126)⟩,⟨Z3452,Z6512,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4781 u72 72),Z7635,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1770,(R Z5384 u102 102),Z1770,Z1770⟩,⟨Z2670,Z5931,Z2670,Z2670⟩,⟨Z3686,Z6735,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3749,Z6772,(R u1 Z9 1)⟩,⟨Z967,(R Z4810 u72 72),Z7682,Z967⟩,⟨(R u34 Z1830 34),Z5415,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2743 113),Z6002,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4024 u72 72) u106 106),Z6964,(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),(R Z4898 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2044,(R Z5606 u96 96),Z2044,Z2044⟩,⟨(R u63 Z3037 63),Z6147,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4452,Z7121,(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1306 26),(R Z5176 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2319,(R (R (R Z5737 u96 96) u106 106) u126 126),Z2319,Z2319⟩,⟨(R u127 Z3251 127),Z6346,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z717,Z4640,Z7331,Z717⟩,⟨(R u26 Z1505 26),(R (R Z5284 u102 102) u126 126),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u108 Z2498 108),(R Z5811 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3546,Z6604,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z6826,(R u65 Z34 65)⟩,⟨Z984,(R Z4846 u72 72),Z7731,Z984⟩,⟨(R Z1918 u102 102),(R (R Z5457 u96 96) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6039,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z271,(R Z4152 u100 100),Z7002,Z271⟩,⟨(R u24 Z1186 24),Z5075,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z5656 u96 96) u106 106),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z3093,(R Z6187 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4513 u96 96) u100 100),Z7159,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1382,Z5206,Z1382,Z1382⟩,⟨Z2348,(R (R Z5755 u100 100) u102 102),Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z6439,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4700,Z7431,(R u79 Z742 79)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z5317 u100 100),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R (R u113 Z2540 113) u114 114),Z5833,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3618,Z6649,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z6870,Z88⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4863 u72 72) u100 100),Z7802,(R (R Z1022 u82 82) u88 88)⟩,⟨Z1989,(R Z5478 u102 102),Z1989,Z1989⟩,⟨(R Z2910 u88 88),Z6080,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4228 u106 106),Z7033,(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),Z5099,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2134 u106 106),(R Z5689 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3117 108),(R Z6220 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4550 u96 96) u126 126),(R Z7216 u82 82),(R u79 Z646 79)⟩,⟨Z1412,Z5243,Z1412,Z1412⟩,⟨Z2364,(R Z5774 u100 100),Z2364,Z2364⟩,⟨Z3345,Z6478,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z762 15),(R Z4766 u72 72),Z7587,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5370 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z5863,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3656,Z6708,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u72 72),(R Z6906 u82 82),Z141⟩,⟨Z1076,(R Z4880 u72 72),Z1076,Z1076⟩,⟨Z2027,Z5499,Z2027,Z2027⟩,⟨Z2965,Z6118,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4340,Z7096,(R u1 Z426 1)⟩,⟨(R u26 Z1290 26),(R Z5146 u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2218 108),(R (R Z5717 u96 96) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3201 u54 54),Z6280,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z696,(R (R Z4588 u100 100) u126 126),(R Z7247 u82 82),Z696⟩,⟨Z1481,(R Z5266 u96 96),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5793 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,Z6523,Z3463,Z3463⟩⟩,⟨⟨Z934,(R Z4786 u72 72),Z7642,Z934⟩,⟨(R Z1788 u33 33),(R Z5388 u102 102),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2682,Z5955,Z2682,Z2682⟩,⟨Z3697,Z6741,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z6786,(R u65 Z21 65)⟩,⟨Z972,(R (R Z4828 u72 72) u100 100),Z7701,Z972⟩,⟨(R Z1843 u44 44),Z5437,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),Z6008,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4032 u72 72),Z6973,(R u65 Z233 65)⟩,⟨Z1167,(R (R Z4902 u72 72) u126 126),Z1167,Z1167⟩,⟨Z2048,(R Z5614 u100 100),Z2048,Z2048⟩,⟨(R u127 Z3051 127),Z6158,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4468 u126 126),Z7127,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨Z2329,(R (R Z5742 u96 96) u126 126),Z2329,Z2329⟩,⟨(R u127 Z3255 127),Z6407,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z721,(R Z4658 u106 106),Z7339,Z721⟩,⟨(R u26 Z1511 26),(R Z5295 u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2511 49),(R (R Z5815 u102 102) u126 126),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3575,Z6615,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z6835,(R u1 Z38 1)⟩,⟨(R u24 Z988 24),(R (R Z4851 u72 72) u96 96),Z7778,(R u24 Z988 24)⟩,⟨Z1923,(R Z5462 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6050,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z290,Z4176,Z7009,Z290⟩,⟨(R u24 Z1190 24),(R Z5079 u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2096,(R (R Z5662 u96 96) u126 126),Z2096,Z2096⟩,⟨(R Z3097 u44 44),(R Z6198 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4522 u96 96),Z7171,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1392,(R Z5212 u100 100),Z1392,Z1392⟩,⟨Z2352,(R (R Z5759 u100 100) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z6448,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4714,Z7437,(R u79 Z746 79)⟩,⟨Z1553,Z5324,Z1553,Z1553⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z5846 u106 106) u126 126),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3633,Z6660,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,Z6882,(R u1 Z104 1)⟩,⟨Z1051,(R (R (R Z4867 u72 72) u100 100) u126 126),Z7814,Z1051⟩,⟨Z2004,Z5484,Z2004,Z2004⟩,⟨(R u49 Z2921 49),Z6092,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z349 u72 72),Z4244,(R Z7044 u82 82),(R Z349 u72 72)⟩,⟨Z1235,(R Z5118 u102 102),Z1235,Z1235⟩,⟨Z2143,Z5696,Z2143,Z2143⟩,⟨(R u63 Z3128 63),(R Z6231 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4558 u100 100),(R Z7226 u82 82),(R u79 Z657 79)⟩,⟨(R u76 Z1440 76),(R Z5249 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2368,(R (R Z5778 u100 100) u126 126),Z2368,Z2368⟩,⟨Z3359,Z6483,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4771 u72 72),Z7611,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u34 Z1729 34),(R (R Z5375 u100 100) u106 106),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2645,Z5875,Z2645,Z2645⟩,⟨Z3666,Z6716,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4000 u72 72),(R Z6913 u82 82),(R Z165 u12 12)⟩,⟨Z1081,(R (R Z4884 u72 72) u106 106),Z1081,Z1081⟩,⟨Z2031,Z5506,Z2031,Z2031⟩,⟨(R u26 Z2984 26),Z6123,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4352,Z7104,(R u65 Z441 65)⟩,⟨(R u26 Z1294 26),(R Z5153 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2229,(R (R Z5721 u96 96) u102 102),Z2229,Z2229⟩,⟨(R u63 Z3233 63),Z6298,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,(R (R Z4596 u102 102) u106 106),(R Z7265 u82 82),Z704⟩,⟨Z1491,(R (R Z5270 u100 100) u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5797 u102 102) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3489,Z6572,Z3489,Z3489⟩⟩,⟨⟨Z940,(R (R Z4792 u72 72) u106 106),Z7657,Z940⟩,⟨Z1810,Z5392,Z1810,Z1810⟩,⟨(R (R Z2697 u100 100) u114 114),Z5960,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3716,(R Z6748 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,Z6815,(R u65 Z25 65)⟩,⟨(R u24 Z976 24),(R Z4834 u72 72),Z7708,(R u24 Z976 24)⟩,⟨Z1885,(R Z5442 u126 126),Z1885,Z1885⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),Z6026,(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨Z244,(R Z4040 u72 72),Z6979,Z244⟩,⟨(R Z1176 u88 88),Z5060,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2052,(R Z5623 u102 102),Z2052,Z2052⟩,⟨(R u127 Z3062 127),Z6167,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4478 u102 102),Z7142,(R u79 Z551 79)⟩,⟨Z1366,Z5193,Z1366,Z1366⟩,⟨Z2339,(R Z5747 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z6419,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4672 u106 106) u126 126),Z7370,(R u15 Z727 15)⟩,⟨Z1515,(R Z5306 u126 126),Z1515,Z1515⟩,⟨(R u113 Z2531 113),(R Z5819 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,Z6626,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3858,Z6850,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1005,(R (R Z4855 u72 72) u96 96),Z7784,Z1005⟩,⟨(R u34 Z1931 34),(R Z5467 u100 100),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2880 u54 54),Z6056,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4194,Z7015,(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1194 24),Z5084,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2109 u33 33),(R Z5669 u100 100),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3106,(R Z6203 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4532 u96 96),(R Z7185 u82 82),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u26 Z1396 26),Z5218,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2356,(R Z5764 u100 100),Z2356,Z2356⟩,⟨(R u127 Z3296 127),Z6460,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4752 u72 72),Z7454,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5349,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z5851 u106 106) u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,Z6671,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,Z6893,(R u65 Z117 65)⟩,⟨Z1058,(R (R Z4871 u72 72) u102 102),Z7829,Z1058⟩,⟨Z2010,(R Z5490 u106 106),Z2010,Z2010⟩,⟨(R u113 Z2946 113),(R Z6102 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4288 u106 106),(R Z7050 u82 82),(R u24 Z369 24)⟩,⟨Z1277,(R Z5131 u106 106),Z1277,Z1277⟩,⟨(R u34 Z2153 34),(R (R Z5709 u96 96) u100 100),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3164 127),Z6244,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R Z4568 u100 100),(R Z7234 u82 82),Z669⟩,⟨Z1453,(R Z5257 u126 126),Z1453,Z1453⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5784 u100 100),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3380,Z6503,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4775 u72 72) u102 102),Z7622,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5380 u100 100),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2666,Z5895,Z2666,Z2666⟩,⟨Z3680,Z6723,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4008 u72 72) u96 96),Z6925,(R u76 Z181 76)⟩,⟨(R u24 Z1090 24),(R (R (R Z4888 u72 72) u106 106) u126 126),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2035,(R Z5589 u102 102),Z2035,Z2035⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z6135,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4362,Z7110,(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),(R Z5159 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5728 u96 96),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3238 63),Z6319,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,(R Z4606 u102 102),(R Z7275 u82 82),Z708⟩,⟨Z1495,(R Z5274 u100 100),Z1495,Z1495⟩,⟨(R Z2476 u44 44),(R (R (R Z5801 u102 102) u106 106) u126 126),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3498,Z6587,Z3498,Z3498⟩⟩,⟨⟨Z950,(R Z4800 u72 72),Z7664,Z950⟩,⟨(R Z1815 u100 100),(R Z5399 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z5978,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,(R Z6753 u82 82),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,(R Z6763 u82 82),(R u1 Z4 1)⟩,⟨Z964,(R (R Z4806 u72 72) u106 106),Z7674,Z964⟩,⟨Z1824,Z5408,Z1824,Z1824⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5987,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4018 u72 72),Z6939,(R u1 Z212 1)⟩,⟨(R u118 Z1122 118),(R (R Z4893 u72 72) u126 126),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2041,(R Z5603 u96 96),Z2041,Z2041⟩,⟨(R u63 Z3023 63),Z6142,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4440,Z7117,(R Z481 u12 12)⟩,⟨(R u26 Z1303 26),Z5166,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2303,(R (R Z5734 u96 96) u106 106),Z2303,Z2303⟩,⟨(R u127 Z3248 127),Z6335,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,Z4628,(R Z7291 u82 82),Z714⟩,⟨(R u26 Z1501 26),(R Z5281 u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u108 Z2492 108),(R (R Z5806 u102 102) u126 126),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3525,Z6600,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,Z6822,(R u65 Z30 65)⟩,⟨(R u24 Z981 24),(R (R Z4840 u72 72) u102 102),Z7722,(R u24 Z981 24)⟩,⟨(R Z1897 u33 33),(R (R Z5454 u96 96) u100 100),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2837 127),(R Z6034 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z267,Z4140,Z6989,Z267⟩,⟨(R u24 Z1183 24),Z5071,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5643,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z3082,(R Z6182 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4500,Z7154,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1375,(R Z5199 u102 102),Z1375,Z1375⟩,⟨Z2344,(R (R Z5752 u96 96) u126 126),Z2344,Z2344⟩,⟨(R u63 Z3265 63),Z6435,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4692 u126 126),Z7423,(R u15 Z737 15)⟩,⟨Z1520,(R Z5311 u126 126),Z1520,Z1520⟩,⟨(R u113 Z2536 113),(R Z5827 u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3614,Z6639,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z6865,(R u65 Z63 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4860 u72 72) u100 100),Z7797,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1948 u54 54),(R Z5473 u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2897 118),Z6072,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4216 u100 100),Z7023,(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),(R Z5093 u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2130 u106 106),(R Z5678 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3113 108),(R Z6212 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4544 u96 96),(R Z7195 u82 82),(R u15 Z622 15)⟩,⟨(R u26 Z1405 26),(R Z5237 u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2361,(R (R Z5771 u100 100) u106 106),Z2361,Z2361⟩,⟨Z3321,Z6467,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4759 u72 72) u102 102),Z7571,(R u79 Z757 79)⟩,⟨(R u24 Z1623 24),(R (R Z5364 u96 96) u102 102),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2623 113),(R Z5859 u126 126),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3651,Z6699,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R Z6902 u82 82),(R u65 Z129 65)⟩,⟨Z1072,(R (R Z4876 u72 72) u106 106),Z7850,Z1072⟩,⟨Z2022,Z5496,Z2022,Z2022⟩,⟨(R u113 Z2956 113),Z6108,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4332 u100 100),Z7071,(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R (R Z5141 u96 96) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2212 u44 44),(R (R Z5714 u96 96) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3198 u54 54),Z6267,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z691,(R Z4582 u100 100),(R Z7241 u82 82),Z691⟩,⟨Z1473,(R Z5263 u96 96),Z1473,Z1473⟩,⟨Z2401,(R (R Z5789 u102 102) u106 106),Z2401,Z2401⟩,⟨Z3456,Z6519,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4782 u72 72),Z7636,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,(R Z5385 u102 102),Z1783,Z1783⟩,⟨Z2671,Z5939,Z2671,Z2671⟩,⟨Z3689,Z6736,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3756,Z6776,(R (R u1 Z18 1) u33 33)⟩,⟨Z969,(R Z4811 u72 72),Z7684,Z969⟩,⟨(R u34 Z1831 34),(R Z5432 u96 96),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2744 113),Z6003,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4026 u72 72),Z6967,(R u65 Z226 65)⟩,⟨(R u24 Z1133 24),(R Z4899 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2045,(R (R Z5607 u96 96) u126 126),Z2045,Z2045⟩,⟨(R u127 Z3045 127),Z6148,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4456,Z7122,Z512⟩,⟨(R u26 Z1307 26),(R (R Z5177 u106 106) u126 126),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2326,(R Z5739 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3252 127),Z6347,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,(R Z4648 u126 126),Z7332,Z718⟩,⟨(R u26 Z1506 26),(R Z5285 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2504,(R Z5812 u102 102),Z2504,Z2504⟩,⟨Z3547,Z6607,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z6828,Z35⟩,⟨Z985,(R (R Z4848 u72 72) u126 126),Z7769,Z985⟩,⟨(R Z1919 u102 102),(R Z5458 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6040,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z272,(R Z4156 u102 102),Z7005,Z272⟩,⟨(R u24 Z1187 24),Z5076,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2083,(R Z5659 u96 96),Z2083,Z2083⟩,⟨(R Z3094 u44 44),(R Z6188 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4514 u96 96) u100 100),Z7162,(R u76 Z602 76)⟩,⟨Z1388,(R Z5207 u126 126),Z1388,Z1388⟩,⟨Z2349,(R (R Z5756 u100 100) u102 102),Z2349,Z2349⟩,⟨(R u63 Z3269 63),Z6440,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4708 u126 126),Z7433,(R u79 Z743 79)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5318 u102 102),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2543 49),(R Z5839 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3619,Z6650,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z6873,(R u1 Z91 1)⟩,⟨Z1023,(R (R Z4864 u72 72) u100 100),Z7804,Z1023⟩,⟨Z1999,(R Z5479 u102 102),Z1999,Z1999⟩,⟨Z2912,Z6087,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4232,(R Z7040 u82 82),(R u79 Z343 79)⟩,⟨(R u24 Z1204 24),Z5100,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2135,(R Z5691 u106 106),Z2135,Z2135⟩,⟨Z3119,(R Z6222 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4552 u96 96) u126 126),(R Z7218 u82 82),(R u79 Z647 79)⟩,⟨(R u76 Z1428 76),Z5245,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2365,(R Z5775 u100 100),Z2365,Z2365⟩,⟨Z3352,Z6479,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4767 u72 72) u126 126),Z7597,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5371 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z5864,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3661,Z6713,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z160,(R Z3986 u72 72),(R Z6908 u82 82),Z160⟩,⟨(R u24 Z1077 24),(R Z4881 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2028,Z5503,Z2028,Z2028⟩,⟨Z2977,Z6119,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),Z7098,(R u65 Z434 65)⟩,⟨(R u26 Z1291 26),(R (R Z5147 u96 96) u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2219 108),(R (R (R Z5718 u96 96) u102 102) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3202 u54 54),Z6290,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z697,(R Z4590 u102 102),(R Z7258 u82 82),Z697⟩,⟨Z1482,(R (R Z5267 u96 96) u126 126),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5794 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,Z6530,Z3465,Z3465⟩⟩,⟨⟨Z935,(R (R Z4788 u72 72) u96 96),Z7653,Z935⟩,⟨(R Z1791 u33 33),(R (R Z5389 u102 102) u126 126),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2691,Z5956,Z2691,Z2691⟩,⟨Z3699,Z6742,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z6790,(R u65 Z22 65)⟩,⟨Z973,(R (R Z4829 u72 72) u102 102),Z7702,Z973⟩,⟨Z1871,Z5439,Z1871,Z1871⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u126 126),Z6015,(R (R u118 (R Z2801 u114 114) 118) u126 126),(R (R u118 (R Z2801 u114 114) 118) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4034 u72 72),Z6974,(R u65 Z237 65)⟩,⟨Z1168,(R (R Z4903 u72 72) u126 126),Z1168,Z1168⟩,⟨Z2049,(R Z5615 u100 100),Z2049,Z2049⟩,⟨(R u127 Z3056 127),Z6159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4470 u96 96),Z7138,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1362,(R Z5186 u126 126),Z1362,Z1362⟩,⟨Z2330,(R Z5743 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3256 127),Z6408,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z722,(R Z4660 u106 106),Z7340,Z722⟩,⟨(R u26 Z1512 26),(R Z5296 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2514 49),(R (R Z5816 u102 102) u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3578,Z6616,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3831,Z6836,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 Z989 24),(R (R (R Z4852 u72 72) u96 96) u106 106),Z7779,(R u24 Z989 24)⟩,⟨(R u34 Z1925 34),(R (R Z5463 u96 96) u126 126),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2855,Z6052,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u72 72),Z4182,Z7010,(R Z294 u72 72)⟩,⟨(R u24 Z1191 24),(R Z5081 u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2104 u33 33),(R (R Z5663 u100 100) u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3099,(R Z6199 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4524 u96 96),(R Z7176 u82 82),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1393,(R Z5213 u102 102),Z1393,Z1393⟩,⟨Z2353,(R (R (R Z5760 u100 100) u102 102) u126 126),Z2353,Z2353⟩,⟨(R u63 Z3273 63),Z6450,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4720 u126 126),Z7440,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5341 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5847 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3635,Z6663,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z113,Z3878,(R Z6884 u82 82),Z113⟩,⟨Z1052,(R (R Z4868 u72 72) u102 102),Z7819,Z1052⟩,⟨Z2006,Z5486,Z2006,Z2006⟩,⟨(R u49 Z2932 49),Z6098,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4252 u126 126),(R Z7046 u82 82),(R u24 Z359 24)⟩,⟨(R u26 Z1236 26),Z5125,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u34 Z2144 34),(R Z5701 u126 126),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3140 63),(R Z6232 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4560 u100 100),(R Z7227 u82 82),(R u79 Z658 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5251 u106 106),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2370,(R Z5779 u100 100),Z2370,Z2370⟩,⟨Z3372,Z6490,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R Z4772 u72 72),Z7614,(R u79 Z788 79)⟩,⟨(R u34 Z1730 34),(R Z5377 u100 100),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨Z2647,Z5879,Z2647,Z2647⟩,⟨Z3668,Z6719,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4002 u72 72),(R Z6914 u82 82),(R Z166 u12 12)⟩,⟨Z1082,(R (R Z4885 u72 72) u106 106),Z1082,Z1082⟩,⟨Z2032,(R Z5507 u126 126),Z2032,Z2032⟩,⟨Z2986,Z6126,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),Z4354,Z7106,(R u65 Z446 65)⟩,⟨(R u26 Z1295 26),(R Z5154 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2241,(R (R Z5722 u96 96) u102 102),Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z6302,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z705,(R Z4598 u102 102),(R Z7268 u82 82),Z705⟩,⟨Z1492,(R Z5271 u100 100),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5798 u102 102) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3491,Z6575,Z3491,Z3491⟩⟩,⟨⟨Z941,(R Z4795 u72 72),Z7659,Z941⟩,⟨(R Z1812 u100 100),Z5393,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u100 100) u114 114),(R Z5962 u82 82),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3718,(R Z6749 u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,Z6817,(R u65 Z26 65)⟩,⟨(R u24 Z977 24),(R Z4835 u72 72),Z7711,(R u24 Z977 24)⟩,⟨(R Z1892 u33 33),(R Z5443 u96 96),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2806,Z6027,Z2806,Z2806⟩⟩,⟨⟨Z247,(R Z4042 u72 72),Z6981,Z247⟩,⟨(R Z1177 u88 88),(R Z5062 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2055,(R (R Z5624 u102 102) u126 126),Z2055,Z2055⟩,⟨(R u127 Z3063 127),Z6168,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4480 u102 102),Z7144,(R u79 Z555 79)⟩,⟨Z1367,Z5195,Z1367,Z1367⟩,⟨Z2340,(R Z5748 u96 96),Z2340,Z2340⟩,⟨(R u127 Z3260 127),Z6420,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4676,Z7387,(R u15 Z730 15)⟩,⟨Z1516,Z5307,Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R Z5820 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3593,Z6627,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z6852,(R u1 Z43 1)⟩,⟨Z1006,(R (R Z4856 u72 72) u96 96),Z7786,Z1006⟩,⟨Z1933,(R Z5469 u100 100),Z1933,Z1933⟩,⟨(R u118 Z2886 118),Z6059,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z298 u102 102),Z4196,Z7016,(R Z298 u102 102)⟩,⟨(R u24 Z1195 24),Z5085,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2121,(R Z5670 u100 100),Z2121,Z2121⟩,⟨(R u108 Z3107 108),(R Z6204 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4534 u96 96),(R Z7190 u82 82),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u26 Z1398 26),Z5219,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2357,(R Z5765 u100 100),Z2357,Z2357⟩,⟨(R u127 Z3298 127),Z6462,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4753 u72 72),Z7458,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5350,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z5852 u106 106) u126 126),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,Z6672,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,Z6894,(R u65 Z118 65)⟩,⟨Z1063,(R (R Z4872 u72 72) u102 102),Z7831,Z1063⟩,⟨Z2013,(R Z5491 u106 106),Z2013,Z2013⟩,⟨(R u113 Z2947 113),(R Z6103 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4320,(R Z7052 u82 82),(R u24 Z372 24)⟩,⟨Z1280,Z5134,Z1280,Z1280⟩,⟨(R u34 Z2154 34),(R (R (R Z5710 u96 96) u100 100) u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3165 127),Z6246,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4572 u100 100),(R Z7235 u82 82),Z671⟩,⟨Z1468,(R (R Z5258 u96 96) u100 100),Z1468,Z1468⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z5785 u100 100) u126 126),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3395,Z6504,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4777 u72 72) u106 106),Z7629,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5381 u100 100) u126 126),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2667,Z5903,Z2667,Z2667⟩,⟨Z3682,Z6724,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4010 u72 72) u100 100),Z6929,(R (R Z190 u72 72) u100 100)⟩,⟨Z1093,(R Z4889 u72 72),Z1093,Z1093⟩,⟨Z2036,(R (R Z5598 u96 96) u100 100),Z2036,Z2036⟩,⟨(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),Z6136,(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4364,Z7111,(R u65 Z452 65)⟩,⟨(R u26 Z1299 26),(R Z5160 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5730 u96 96),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3239 63),Z6320,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z710,(R Z4608 u102 102),(R Z7277 u82 82),Z710⟩,⟨Z1496,(R Z5275 u100 100),Z1496,Z1496⟩,⟨(R Z2477 u44 44),(R Z5802 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3500,Z6588,Z3500,Z3500⟩⟩,⟨⟨Z951,(R Z4801 u72 72),Z7667,Z951⟩,⟨Z1817,(R Z5400 u106 106),Z1817,Z1817⟩,⟨(R Z2724 u54 54),Z5979,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3724,(R Z6755 u82 82),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,Z6767,(R u1 Z5 1)⟩,⟨Z965,(R Z4807 u72 72),Z7675,Z965⟩,⟨Z1825,Z5412,Z1825,Z1825⟩,⟨(R u113 Z2738 113),Z5995,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4020 u72 72),Z6943,(R u1 Z213 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4894 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2042,(R Z5604 u96 96),Z2042,Z2042⟩,⟨(R u63 Z3024 63),Z6143,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4444 u106 106),Z7119,(R u76 Z486 76)⟩,⟨(R u26 Z1304 26),(R Z5173 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2312,(R (R Z5735 u96 96) u106 106),Z2312,Z2312⟩,⟨(R u127 Z3249 127),Z6336,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4632,Z7320,Z715⟩,⟨Z1503,(R Z5282 u102 102),Z1503,Z1503⟩,⟨(R u108 Z2493 108),(R Z5807 u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3536,Z6602,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z6823,(R u65 Z31 65)⟩,⟨(R u24 Z982 24),(R (R Z4842 u72 72) u106 106),Z7727,(R u24 Z982 24)⟩,⟨Z1911,(R (R Z5455 u96 96) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z6035 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z268,(R Z4146 u96 96),Z6991,Z268⟩,⟨(R u24 Z1184 24),(R Z5072 u126 126),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5653 u96 96) u100 100),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z3086,(R Z6184 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z599 76),Z4504,Z7155,(R u76 Z599 76)⟩,⟨Z1376,(R Z5201 u106 106),Z1376,Z1376⟩,⟨Z2345,(R (R Z5753 u100 100) u102 102),Z2345,Z2345⟩,⟨(R u63 Z3266 63),Z6436,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4694,Z7427,(R u15 Z739 15)⟩,⟨Z1534,(R Z5312 u126 126),Z1534,Z1534⟩,⟨(R u113 Z2537 113),Z5830,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3615,Z6640,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z6866,(R u65 Z66 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z4861 u72 72) u100 100) u106 106),Z7799,(R Z1020 u82 82)⟩,⟨Z1977,(R (R Z5474 u102 102) u106 106),Z1977,Z1977⟩,⟨(R u118 Z2899 118),Z6075,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4220 u102 102),Z7026,(R u15 Z320 15)⟩,⟨(R u24 Z1200 24),Z5094,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2131 u106 106),(R (R Z5679 u102 102) u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3114 108),(R Z6218 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4546 u96 96),(R Z7199 u82 82),(R u15 Z634 15)⟩,⟨(R u26 Z1407 26),(R Z5238 u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2362,(R (R Z5772 u100 100) u106 106),Z2362,Z2362⟩,⟨Z3324,Z6471,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4761 u72 72) u106 106),Z7577,(R u15 Z760 15)⟩,⟨(R u24 Z1624 24),(R (R Z5366 u96 96) u106 106),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2624 113),Z5860,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3652,Z6706,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u72 72),(R Z6904 u82 82),(R u65 Z130 65)⟩,⟨Z1074,(R Z4877 u72 72),Z1074,Z1074⟩,⟨Z2024,Z5497,Z2024,Z2024⟩,⟨(R u113 Z2958 113),Z6110,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4334 u102 102),Z7081,(R u1 Z423 1)⟩,⟨Z1287,(R Z5144 u96 96),Z1287,Z1287⟩,⟨(R Z2214 u44 44),(R (R Z5715 u96 96) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3199 u54 54),Z6272,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z694,(R Z4584 u100 100),(R Z7244 u82 82),Z694⟩,⟨Z1479,(R Z5264 u96 96),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,Z6520,Z3458,Z3458⟩⟩,⟨⟨Z887,(R (R Z4783 u72 72) u126 126),Z7639,Z887⟩,⟨(R Z1786 u33 33),(R Z5386 u102 102),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2678,Z5943,Z2678,Z2678⟩,⟨Z3690,Z6737,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z6782,(R u65 Z19 65)⟩,⟨Z970,(R (R Z4812 u72 72) u126 126),Z7686,Z970⟩,⟨(R u34 Z1834 34),(R Z5434 u102 102),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2745 113),Z6004,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4028 u72 72),Z6970,(R u65 Z227 65)⟩,⟨(R u24 Z1136 24),(R (R Z4900 u72 72) u126 126),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2046,(R (R Z5608 u100 100) u102 102),Z2046,Z2046⟩,⟨(R u127 Z3049 127),Z6155,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,Z7124,(R u15 Z531 15)⟩,⟨(R u26 Z1308 26),Z5178,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2327,(R Z5740 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3253 127),Z6402,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,(R Z4652 u106 106),Z7334,Z719⟩,⟨(R u26 Z1507 26),(R Z5291 u126 126),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2509 49),(R (R Z5813 u102 102) u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3572,Z6608,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,Z6830,(R u1 Z36 1)⟩,⟨Z986,(R (R (R Z4849 u72 72) u96 96) u100 100),Z7772,Z986⟩,⟨(R Z1920 u102 102),(R Z5460 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6042,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z273,(R Z4164 u106 106),Z7006,Z273⟩,⟨(R u24 Z1188 24),(R Z5077 u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2084,(R Z5660 u96 96),Z2084,Z2084⟩,⟨(R Z3095 u44 44),(R Z6190 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4516 u96 96) u100 100),Z7167,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1389,Z5210,Z1389,Z1389⟩,⟨Z2350,(R (R Z5757 u100 100) u102 102),Z2350,Z2350⟩,⟨(R u63 Z3270 63),Z6446,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4710,Z7435,(R u79 Z744 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5320 u106 106),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5840 u106 106),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3620,Z6651,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z6878,(R u1 Z92 1)⟩,⟨Z1046,(R (R Z4865 u72 72) u100 100),Z7807,Z1046⟩,⟨Z2001,(R (R Z5480 u102 102) u126 126),Z2001,Z2001⟩,⟨(R u49 Z2914 49),Z6088,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4236,(R Z7041 u82 82),(R u79 Z344 79)⟩,⟨(R u24 Z1205 24),(R Z5101 u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u34 Z2141 34),(R (R Z5692 u106 106) u126 126),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3124,(R Z6223 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4554 u100 100) u102 102),(R Z7220 u82 82),(R u79 Z648 79)⟩,⟨Z1429,(R Z5247 u96 96),Z1429,Z1429⟩,⟨Z2366,(R Z5776 u100 100),Z2366,Z2366⟩,⟨Z3353,Z6480,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z767 15),(R Z4768 u72 72),Z7598,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5372 u96 96) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5865 u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3663,(R Z6714 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3992 u72 72),(R Z6909 u82 82),(R Z162 u12 12)⟩,⟨(R u24 Z1078 24),(R (R Z4882 u72 72) u126 126),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,Z5504,Z2029,Z2029⟩,⟨(R u26 Z2978 26),Z6120,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4344 u106 106),Z7100,(R u65 Z437 65)⟩,⟨(R u26 Z1292 26),(R (R Z5148 u100 100) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2223 108),(R (R Z5719 u96 96) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3203 u54 54),Z6291,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z702,(R Z4592 u102 102),(R Z7262 u82 82),Z702⟩,⟨Z1483,(R (R Z5268 u100 100) u102 102),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5795 u102 102) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3467,Z6531,Z3467,Z3467⟩⟩,⟨⟨Z938,(R (R Z4789 u72 72) u100 100),Z7654,Z938⟩,⟨Z1808,(R Z5390 u106 106),Z1808,Z1808⟩,⟨(R (R Z2694 u100 100) u114 114),Z5958,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3701,Z6745,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z6806,(R u65 Z23 65)⟩,⟨Z974,(R (R Z4831 u72 72) u106 106),Z7704,Z974⟩,⟨Z1873,Z5440,Z1873,Z1873⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6016,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4036 u72 72),Z6975,(R u65 Z238 65)⟩,⟨Z1171,Z5057,Z1171,Z1171⟩,⟨Z2050,(R Z5621 u102 102),Z2050,Z2050⟩,⟨(R u127 Z3057 127),Z6160,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4472 u96 96),Z7139,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1363,(R Z5189 u126 126),Z1363,Z1363⟩,⟨Z2331,(R Z5745 u96 96),Z2331,Z2331⟩,⟨(R u127 Z3257 127),Z6414,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z723,(R Z4664 u106 106),Z7342,Z723⟩,⟨(R u26 Z1513 26),(R (R Z5297 u106 106) u126 126),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5817 u106 106),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3579,Z6619,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,Z6838,(R u1 Z40 1)⟩,⟨Z990,(R (R Z4853 u72 72) u96 96),Z7781,Z990⟩,⟨Z1928,(R (R Z5464 u100 100) u102 102),Z1928,Z1928⟩,⟨Z2859,Z6054,Z2859,Z2859⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4188 u126 126),Z7012,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1192 24),Z5082,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2105 u33 33),(R (R Z5665 u100 100) u106 106),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u108 Z3100 108),(R Z6200 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4528 u96 96) u106 106),(R Z7177 u82 82),(R u76 Z608 76)⟩,⟨Z1394,(R Z5215 u106 106),Z1394,Z1394⟩,⟨Z2354,(R (R Z5761 u100 100) u106 106),Z2354,Z2354⟩,⟨(R u63 Z3274 63),Z6458,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4732 u126 126),Z7441,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5342 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z5849 u106 106) u126 126),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3637,Z6664,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,Z6889,(R u65 Z115 65)⟩,⟨Z1053,(R (R (R Z4869 u72 72) u102 102) u106 106),Z7822,Z1053⟩,⟨Z2007,(R Z5487 u126 126),Z2007,Z2007⟩,⟨(R u113 Z2940 113),Z6099,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4270 u96 96),(R Z7047 u82 82),(R u24 Z365 24)⟩,⟨Z1273,(R Z5127 u96 96),Z1273,Z1273⟩,⟨(R u34 Z2145 34),(R Z5704 u126 126),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3162 127),Z6242,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4562 u100 100) u106 106),(R Z7229 u82 82),(R u79 Z659 79)⟩,⟨Z1447,Z5254,Z1447,Z1447⟩,⟨Z2378,(R Z5780 u100 100),Z2378,Z2378⟩,⟨Z3375,Z6499,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4773 u72 72) u96 96),Z7615,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5378 u100 100),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2664,Z5882,Z2664,Z2664⟩,⟨Z3670,Z6720,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4004 u72 72),(R Z6916 u82 82),(R Z167 u12 12)⟩,⟨(R u24 Z1087 24),(R (R Z4886 u72 72) u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2033,(R Z5508 u126 126),Z2033,Z2033⟩,⟨(R (R (R Z3012 u106 106) u114 114) u126 126),Z6127,(R (R (R Z3012 u106 106) u114 114) u126 126),(R (R (R Z3012 u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4356,Z7107,(R u65 Z447 65)⟩,⟨(R u26 Z1296 26),(R (R Z5156 u100 100) u126 126),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2274 108),(R (R Z5723 u96 96) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3235 63),Z6306,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,(R Z4600 u102 102),(R Z7269 u82 82),Z706⟩,⟨Z1493,(R Z5272 u100 100),Z1493,Z1493⟩,⟨Z2454,(R (R Z5799 u102 102) u106 106),Z2454,Z2454⟩,⟨Z3495,Z6576,Z3495,Z3495⟩⟩,⟨⟨Z948,(R Z4796 u72 72),Z7660,Z948⟩,⟨(R Z1813 u100 100),Z5395,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z5963 u82 82),Z2700,Z2700⟩,⟨Z3719,(R Z6751 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z6818,(R u65 Z27 65)⟩,⟨Z978,(R Z4836 u72 72),Z7714,Z978⟩,⟨(R Z1893 u33 33),Z5450,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u63 Z2814 63),Z6030,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,(R Z4044 u72 72),Z6984,Z261⟩,⟨(R Z1179 u88 88),(R Z5063 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2064,(R Z5634 u106 106),Z2064,Z2064⟩,⟨Z3068,(R Z6170 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4484,Z7146,(R u79 Z556 79)⟩,⟨Z1369,Z5196,Z1369,Z1369⟩,⟨Z2341,(R (R Z5749 u96 96) u126 126),Z2341,Z2341⟩,⟨(R u127 Z3261 127),Z6422,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4678,Z7411,(R u15 Z731 15)⟩,⟨(R u26 Z1517 26),Z5308,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2533 113),(R Z5821 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3595,Z6631,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3860,Z6853,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1016,(R (R Z4857 u72 72) u96 96),Z7791,Z1016⟩,⟨(R u34 Z1935 34),(R Z5470 u100 100),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u118 Z2888 118),Z6067,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4204,Z7018,(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1196 24),Z5086,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2122,(R (R Z5671 u100 100) u126 126),Z2122,Z2122⟩,⟨Z3108,(R Z6206 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z612 76),(R Z4536 u96 96),(R Z7191 u82 82),(R u76 Z612 76)⟩,⟨Z1399,Z5220,Z1399,Z1399⟩,⟨Z2358,(R (R Z5768 u100 100) u106 106),Z2358,Z2358⟩,⟨Z3317,Z6463,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4756 u72 72),Z7485,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5352 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z5853,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3644,Z6691,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,Z6895,(R u65 Z126 65)⟩,⟨Z1064,(R (R Z4873 u72 72) u102 102),Z7837,Z1064⟩,⟨Z2015,(R Z5492 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z6104 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z375,Z4324,Z7057,Z375⟩,⟨(R Z1282 u90 90),(R Z5137 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,(R (R Z5711 u96 96) u100 100),Z2155,Z2155⟩,⟨(R u127 Z3166 127),Z6248,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4574 u100 100),(R Z7237 u82 82),Z688⟩,⟨Z1469,(R (R Z5259 u96 96) u102 102),Z1469,Z1469⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5786 u100 100),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3397,Z6507,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4779 u72 72),Z7631,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5382 u102 102),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2668,Z5907,Z2668,Z2668⟩,⟨Z3683,Z6728,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4012 u72 72) u100 100),Z6934,Z194⟩,⟨Z1110,(R Z4890 u72 72),Z1110,Z1110⟩,⟨Z2037,(R (R Z5599 u96 96) u102 102),Z2037,Z2037⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),Z6138,(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126)⟩⟩,⟨⟨Z455,(R Z4368 u126 126),Z7112,Z455⟩,⟨(R u26 Z1300 26),(R Z5161 u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z5731 u96 96) u126 126),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u63 Z3241 63),Z6322,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z711,(R Z4616 u102 102),(R Z7279 u82 82),Z711⟩,⟨Z1497,(R (R Z5276 u100 100) u126 126),Z1497,Z1497⟩,⟨Z2478,(R Z5803 u102 102),Z2478,Z2478⟩,⟨Z3517,Z6591,Z3517,Z3517⟩⟩,⟨⟨Z952,(R (R Z4802 u72 72) u96 96),Z7669,Z952⟩,⟨(R u34 Z1819 34),(R Z5401 u106 106),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5982,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3733,(R Z6757 u82 82),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3746,Z6770,(R u1 Z8 1)⟩,⟨Z966,(R Z4809 u72 72),Z7677,Z966⟩,⟨Z1828,(R Z5414 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2739 113),Z5999,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4022 u72 72) u106 106),Z6959,(R u65 Z221 65)⟩,⟨Z1129,(R (R Z4897 u72 72) u126 126),Z1129,Z1129⟩,⟨Z2043,(R Z5605 u96 96),Z2043,Z2043⟩,⟨(R u63 Z3025 63),Z6146,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4448,Z7120,(R u76 Z496 76)⟩,⟨(R u26 Z1305 26),(R Z5174 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2318,(R (R Z5736 u96 96) u106 106),Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6339,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4636,Z7321,Z716⟩,⟨Z1504,(R Z5283 u102 102),Z1504,Z1504⟩,⟨(R u108 Z2497 108),(R (R Z5810 u102 102) u126 126),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3545,Z6603,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z6825,(R u65 Z32 65)⟩,⟨(R u24 Z983 24),(R Z4845 u72 72),Z7729,(R u24 Z983 24)⟩,⟨Z1912,(R Z5456 u96 96),Z1912,Z1912⟩,⟨(R u127 Z2841 127),(R Z6036 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z270,(R Z4150 u100 100),Z7001,Z270⟩,⟨(R u24 Z1185 24),Z5073,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z5654 u96 96) u102 102),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z3092 u44 44),(R Z6186 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4512 u126 126),Z7157,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1381,Z5205,Z1381,Z1381⟩,⟨Z2347,(R (R (R Z5754 u100 100) u102 102) u106 106),Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z6438,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4696,Z7430,(R u15 Z741 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5316 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R Z5831 u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3616,Z6643,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3866,Z6868,(R (R Z87 u82 82) u98 98)⟩,⟨(R Z1021 u88 88),(R (R Z4862 u72 72) u100 100),Z7800,(R Z1021 u88 88)⟩,⟨Z1978,(R Z5477 u102 102),Z1978,Z1978⟩,⟨Z2902,Z6079,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z340 79),Z4224,Z7031,(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),Z5098,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2133 u106 106),Z5681,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3116 108),(R Z6219 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4548 u96 96),(R Z7215 u82 82),(R u79 Z645 79)⟩,⟨(R u26 Z1409 26),(R Z5240 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2363,(R (R (R Z5773 u100 100) u106 106) u126 126),Z2363,Z2363⟩,⟨Z3326,Z6472,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),(R Z4765 u72 72),Z7581,(R u15 Z761 15)⟩,⟨Z1629,(R Z5369 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z5861 u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3654,Z6707,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,(R Z3982 u72 72),(R Z6905 u82 82),Z139⟩,⟨Z1075,(R Z4879 u72 72),Z1075,Z1075⟩,⟨Z2025,(R Z5498 u126 126),Z2025,Z2025⟩,⟨Z2961,Z6112,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),(R Z4336 u102 102),Z7095,(R u1 Z424 1)⟩,⟨(R u26 Z1289 26),(R Z5145 u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2217 108),(R (R (R Z5716 u96 96) u100 100) u126 126),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3200,Z6279,Z3200,Z3200⟩⟩,⟨⟨Z695,(R (R Z4586 u100 100) u126 126),(R Z7245 u82 82),Z695⟩,⟨Z1480,(R Z5265 u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5792 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,Z6522,Z3460,Z3460⟩⟩,⟨⟨Z917,(R Z4784 u72 72),Z7640,Z917⟩,⟨(R Z1787 u33 33),(R Z5387 u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2680,Z5951,Z2680,Z2680⟩,⟨Z3691,Z6739,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z6784,(R u65 Z20 65)⟩,⟨(R u24 Z971 24),(R (R Z4827 u72 72) u96 96),Z7698,(R u24 Z971 24)⟩,⟨Z1837,(R Z5436 u106 106),Z1837,Z1837⟩,⟨(R u118 Z2783 118),Z6007,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4030 u72 72),Z6971,(R u65 Z232 65)⟩,⟨Z1155,(R Z4901 u72 72),Z1155,Z1155⟩,⟨Z2047,(R Z5613 u100 100),Z2047,Z2047⟩,⟨(R u127 Z3050 127),Z6156,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4462,Z7125,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨Z2328,(R Z5741 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3254 127),Z6406,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,(R Z4656 u106 106),Z7336,Z720⟩,⟨Z1510,(R Z5294 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2510 49),(R Z5814 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3574,Z6614,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,Z6832,(R u1 Z37 1)⟩,⟨(R u24 Z987 24),(R (R (R Z4850 u72 72) u96 96) u102 102),Z7775,(R u24 Z987 24)⟩,⟨(R Z1922 u102 102),(R Z5461 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6043,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z281,Z4172,Z7008,Z281⟩,⟨(R u24 Z1189 24),(R Z5078 u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2095,(R Z5661 u96 96),Z2095,Z2095⟩,⟨(R Z3096 u44 44),(R Z6192 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4520 u96 96) u102 102),Z7169,(R u76 Z605 76)⟩,⟨Z1390,(R Z5211 u96 96),Z1390,Z1390⟩,⟨Z2351,(R (R Z5758 u100 100) u102 102),Z2351,Z2351⟩,⟨(R u63 Z3271 63),Z6447,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4712,Z7436,(R u79 Z745 79)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z5323,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2545 49),(R Z5843 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,Z6659,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,Z6880,(R u1 Z103 1)⟩,⟨Z1048,(R (R Z4866 u72 72) u100 100),Z7812,Z1048⟩,⟨Z2002,(R Z5481 u106 106),Z2002,Z2002⟩,⟨(R u49 Z2920 49),Z6091,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4240,(R Z7042 u82 82),(R u79 Z346 79)⟩,⟨(R u24 Z1208 24),(R Z5116 u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2142,Z5694,Z2142,Z2142⟩,⟨(R u63 Z3127 63),(R Z6230 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4556 u100 100) u102 102),(R Z7224 u82 82),(R u79 Z656 79)⟩,⟨(R u76 Z1430 76),(R Z5248 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2367,(R Z5777 u100 100),Z2367,Z2367⟩,⟨Z3357,Z6482,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z768 15),(R Z4769 u72 72),Z7604,(R u15 Z768 15)⟩,⟨(R u34 Z1723 34),(R (R Z5373 u100 100) u102 102),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2636 113),(R Z5872 u126 126),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3665,Z6715,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z164,(R Z3998 u72 72),(R Z6910 u82 82),Z164⟩,⟨(R u24 Z1079 24),(R (R Z4883 u72 72) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,(R Z5505 u126 126),Z2030,Z2030⟩,⟨(R u26 Z2981 26),Z6122,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4348,Z7101,(R u65 Z440 65)⟩,⟨(R u26 Z1293 26),(R (R Z5150 u100 100) u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2224 108),(R (R Z5720 u96 96) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3232 63),Z6292,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,(R (R Z4593 u102 102) u106 106),(R Z7264 u82 82),Z703⟩,⟨Z1490,(R Z5269 u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5796 u102 102) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3488,Z6571,Z3488,Z3488⟩⟩,⟨⟨Z939,(R (R Z4790 u72 72) u102 102),Z7656,Z939⟩,⟨Z1809,Z5391,Z1809,Z1809⟩,⟨(R (R Z2696 u100 100) u114 114),Z5959,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3703,Z6747,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z6811,(R u65 Z24 65)⟩,⟨(R u24 Z975 24),(R Z4832 u72 72),Z7705,(R u24 Z975 24)⟩,⟨Z1879,Z5441,Z1879,Z1879⟩,⟨(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),Z6019,(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4038 u72 72),Z6978,(R u65 Z239 65)⟩,⟨Z1174,Z5058,Z1174,Z1174⟩,⟨Z2051,(R Z5622 u102 102),Z2051,Z2051⟩,⟨(R u127 Z3061 127),Z6166,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4476 u100 100),Z7141,(R u79 Z550 79)⟩,⟨Z1364,(R Z5191 u126 126),Z1364,Z1364⟩,⟨Z2338,(R (R Z5746 u96 96) u126 126),Z2338,Z2338⟩,⟨(R u127 Z3258 127),Z6416,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4668 u106 106),Z7352,(R u15 Z726 15)⟩,⟨Z1514,Z5303,Z1514,Z1514⟩,⟨(R u113 Z2530 113),(R Z5818 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,Z6620,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z6849,(R u1 Z41 1)⟩,⟨Z1004,(R (R Z4854 u72 72) u96 96),Z7783,Z1004⟩,⟨(R u34 Z1929 34),(R (R Z5466 u100 100) u106 106),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u24 Z2878 24),Z6055,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4190,Z7013,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1193 24),Z5083,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2108 u33 33),(R Z5668 u100 100),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u108 Z3105 108),(R Z6202 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4530 u96 96),(R Z7181 u82 82),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1395 26),Z5217,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2355,(R Z5762 u100 100),Z2355,Z2355⟩,⟨(R u127 Z3295 127),Z6459,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4751 u72 72),Z7443,(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5343 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z5850 u106 106),Z2594,Z2594⟩,⟨Z3639,Z6670,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,Z6890,(R u65 Z116 65)⟩,⟨Z1057,(R (R Z4870 u72 72) u102 102),Z7827,Z1057⟩,⟨Z2009,(R Z5488 u106 106),Z2009,Z2009⟩,⟨(R u113 Z2943 113),Z6100,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,(R Z4277 u102 102),(R Z7049 u82 82),Z366⟩,⟨Z1274,(R Z5129 u102 102),Z1274,Z1274⟩,⟨Z2146,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2146,Z2146⟩,⟨(R u127 Z3163 127),Z6243,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4564 u100 100) u106 106),(R Z7231 u82 82),(R u79 Z660 79)⟩,⟨Z1452,Z5255,Z1452,Z1452⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R Z5783 u100 100),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨Z3378,Z6500,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4774 u72 72) u100 100),Z7617,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5379 u100 100),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2665,Z5883,Z2665,Z2665⟩,⟨Z3672,Z6722,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4006 u72 72) u96 96),Z6920,(R u76 Z175 76)⟩,⟨(R u24 Z1088 24),(R (R Z4887 u72 72) u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2034,(R Z5587 u96 96),Z2034,Z2034⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6128,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4360,Z7109,(R u65 Z449 65)⟩,⟨(R u26 Z1297 26),(R (R Z5158 u102 102) u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R (R Z5724 u96 96) u102 102) u126 126),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3237 63),Z6314,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z707,(R Z4604 u102 102),(R Z7274 u82 82),Z707⟩,⟨Z1494,(R Z5273 u100 100),Z1494,Z1494⟩,⟨(R Z2475 u44 44),(R (R Z5800 u102 102) u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3496,Z6579,Z3496,Z3496⟩⟩,⟨⟨Z949,(R Z4797 u72 72),Z7663,Z949⟩,⟨(R Z1814 u100 100),(R Z5396 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2712 49),(R Z5964 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3721,(R Z6752 u82 82),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,Z6820,(R u65 Z28 65)⟩,⟨Z979,(R (R Z4838 u72 72) u96 96),Z7715,Z979⟩,⟨(R Z1894 u33 33),Z5452,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z2826 63),Z6031,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,(R (R Z4046 u72 72) u126 126),Z6985,Z262⟩,⟨(R Z1180 u88 88),(R Z5064 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5636 u106 106),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3071,(R Z6172 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R Z4488 u106 106),Z7151,(R u79 Z557 79)⟩,⟨Z1370,(R Z5197 u96 96),Z1370,Z1370⟩,⟨Z2342,(R Z5750 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3263 127),Z6423,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4680,Z7412,(R u15 Z732 15)⟩,⟨(R u26 Z1518 26),(R Z5309 u126 126),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2534 113),Z5823,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3596,Z6632,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3861,Z6855,(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4858 u72 72) u96 96) u126 126),Z7793,(R (R Z1017 u82 82) u88 88)⟩,⟨(R u34 Z1937 34),(R Z5471 u100 100),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2891,Z6068,Z2891,Z2891⟩⟩,⟨⟨Z300,Z4208,Z7019,Z300⟩,⟨(R u24 Z1197 24),(R Z5087 u126 126),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2125,(R Z5674 u102 102),Z2125,Z2125⟩,⟨(R u108 Z3109 108),(R Z6207 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z618,(R Z4538 u96 96),(R Z7193 u82 82),Z618⟩,⟨Z1401,(R Z5221 u126 126),Z1401,Z1401⟩,⟨Z2359,(R (R Z5769 u100 100) u106 106),Z2359,Z2359⟩,⟨Z3318,Z6464,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4757 u72 72) u96 96),Z7567,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5362 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z5857,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3645,Z6692,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,Z6897,(R u65 Z127 65)⟩,⟨Z1070,(R (R Z4874 u72 72) u102 102),Z7839,Z1070⟩,⟨Z2016,(R (R Z5493 u106 106) u126 126),Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z6106,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R Z4328 u96 96),Z7062,Z406⟩,⟨(R Z1283 u90 90),(R (R Z5138 u96 96) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u34 Z2156 34),(R (R Z5712 u96 96) u100 100),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3175 u126 126),Z6252,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z689,(R Z4576 u100 100),(R Z7239 u82 82),Z689⟩,⟨Z1470,(R Z5260 u96 96),Z1470,Z1470⟩,⟨(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R Z5787 u100 100) u126 126),(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R (R Z2399 u102 102) u106 106) u126 126)⟩,⟨Z3420,Z6511,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4780 u72 72),Z7634,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R (R Z5383 u102 102) u106 106),Z1765,Z1765⟩,⟨Z2669,Z5911,Z2669,Z2669⟩,⟨Z3684,(R Z6731 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4014 u72 72) u102 102),Z6935,(R u1 Z200 1)⟩,⟨(R u118 Z1111 118),(R Z4891 u72 72),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2039,(R Z5600 u96 96),Z2039,Z2039⟩,⟨Z3018,Z6139,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4426 u96 96),Z7114,Z459⟩,⟨(R u26 Z1301 26),(R Z5163 u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2295,(R (R Z5732 u96 96) u106 106),Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z6323,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z712,(R (R Z4620 u102 102) u126 126),(R Z7282 u82 82),Z712⟩,⟨Z1499,(R (R Z5278 u102 102) u106 106),Z1499,Z1499⟩,⟨(R Z2479 u44 44),(R Z5804 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3519,Z6598,Z3519,Z3519⟩⟩,⟨⟨Z960,(R (R Z4803 u72 72) u100 100),Z7670,Z960⟩,⟨(R u34 Z1821 34),(R (R Z5402 u106 106) u126 126),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5983,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3735,(R Z6760 u82 82),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34767 ok34767)
