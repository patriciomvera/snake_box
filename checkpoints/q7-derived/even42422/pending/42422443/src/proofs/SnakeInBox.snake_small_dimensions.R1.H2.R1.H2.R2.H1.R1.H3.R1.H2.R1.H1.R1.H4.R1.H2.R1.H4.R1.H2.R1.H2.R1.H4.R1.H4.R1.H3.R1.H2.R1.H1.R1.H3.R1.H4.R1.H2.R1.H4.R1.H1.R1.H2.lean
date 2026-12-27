import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s35304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 7748542315054057996300) (lf 57349)) (node (lf 6509830173) (lf 113262784806990) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 1135002771931398190) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 127550328922148) (lf 16577781959) (lf 16577781959))) (node (node (lf 756683911430455428) (lf 3342691) (lf 114354578391076) (lf 756683911430455428)) (node (lf 57728186064937) (lf 7822239221555506102288) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750363153) (lf 1117005965339246664) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 936846585403932722) (lf 16846332147) (lf 16846332147))) (node (node (lf 936828446616682632) (lf 756694358065217564) (lf 945864778902454320) (lf 936828446616682632)) (node (lf 16308953267) (lf 837755297430192156) (lf 16308953267) (lf 16308953267)) (node (lf 15101255893) (lf 1004384089891045384) (lf 15101255893) (lf 15101255893)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 107214061568046) (lf 9002947967751213940810) (lf 3959660571)) (node (lf 1423205656265465914) (lf 1008898681950765096) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1826911) (lf 1098955282677751820) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 7305712368694143107080) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3211591) (lf 747678905225494548) (lf 1335435)) (node (lf 352291) (lf 1117010368419266646) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 8265096208204882935862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835915945) (lf 936839988334166054) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 15944059559947) (lf 3342709) (lf 1098992666072973348) (lf 15944059559947)) (node (lf 11745452171) (lf 981863889644355600) (lf 11745452171) (lf 11745452171)) (node (lf 12470512453668972429395) (lf 1117015860944044104) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104933028083) (lf 122609103093816) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 8560181060790966075442) (lf 12013756563)) (node (lf 134153036513428) (lf 8265096193911231774748) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 909801897895477256) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598973) (lf 990907373118521426) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569877) (lf 1135014320695902262) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 981877085260431400) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 122605479067668) (lf 17248821469) (lf 17248821469)) (node (lf 3244301) (lf 8117459179931387346952) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 945837291111645204) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 138551552344176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967755) (lf 9298113878533520130106) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 936842187357421610) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3383707) (lf 990883183661088806) (lf 5301739535)) (node (lf 61026049810471) (lf 8265123208911926280208) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820755) (lf 8265105231896812109908) (lf 6241820755) (lf 6241820755)) (node (lf 16712130791) (lf 936852082962071612) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 107213658587176) (lf 1044949469739221048) (lf 10537312389)) (node (lf 1107989974220161174) (lf 8264925063722461151272) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 105012755988492) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 5460866824533992112136) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 107215269199936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35737953509409) (lf 7822257252446690033710) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 9002677717688710758412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 8117504222524730900500) (lf 13356032135)) (node (lf 31338833174565) (lf 756683909751963664) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223439) (lf 8265096213702441074752) (lf 6510223439) (lf 6510223439)) (node (lf 1076488969238724782) (lf 114355585286192) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 44533509398541) (lf 864780748316999696) (lf 8560226092389193351210) (lf 44533509398541)) (node (lf 62126769446959) (lf 9150341751067296202780) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 1135024762163953750) (lf 16443482325) (lf 16443482325)) (node (lf 16712130805) (lf 1004418178912763974) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159251) (lf 837765199141748782) (lf 8560226102284798001212) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 8264979106917989695528) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369885) (lf 891789698409218060) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 909801896485879816) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 116561319460936) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1116988373153153070) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 108864469516324) (lf 958565) (lf 958565)) (node (lf 3359023) (lf 7674647252368028483596) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 7748569336651822268428) (lf 155659)) (node (lf 1319069) (lf 981901280086278228) (lf 1319069) (lf 1319069)) (node (lf 5436416009) (lf 7822257256844736544822) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 860280998456541222) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3342697) (lf 103358120001572) (lf 5033517067)) (node (lf 128104447402121) (lf 837748700360425488) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085573265) (lf 1008922871206674504) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 990896933328093234) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 819744752848519196) (lf 990902974870536240) (lf 1204243)) (node (lf 102816619585683) (lf 8265006121918684200988) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843415) (lf 1004393985495842824) (lf 1843415) (lf 1843415)) (node (lf 9298289549712696230074) (lf 1098989367538212938) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 8560235120479169036368) (lf 10537361547)) (node (lf 12953559227) (lf 7822347321140702724136) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 122605478903828) (lf 778319) (lf 778319)) (node (lf 1157563659344150720) (lf 909801896486043656) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1089541) (lf 3375433) (lf 9002776801278559600660) (lf 1089541)) (node (lf 1466531) (lf 119857707090010) (lf 1466531) (lf 1466531)) (node (lf 614413) (lf 1008906379606097974) (lf 614413) (lf 614413)) (node (lf 128108541542568) (lf 990896932522786854) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 1099005860212703268) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 1134986279256653840) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421138) (lf 1135043453861691464) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 139104933028053) (lf 115461539381304) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 990895278289027128) (lf 1220629)) (node (lf 31339772796951) (lf 8265123215508996046876) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855819) (lf 945860934235734024) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050845) (lf 1098993770618060882) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736280084) (lf 107214866546746) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 9150593959243499175976) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005126304) (lf 1004411578487455764) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490065) (lf 8560199052099731406856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 7305757411287486660628) (lf 2617319431)) (node (lf 100616656707719) (lf 6862891436130552741904) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967695) (lf 954868679756546112) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072811) (lf 1044940128319766570) (lf 2072811) (lf 2072811))) (node (node (lf 11745239183) (lf 3506559) (lf 8560181054193896308774) (lf 11745239183)) (node (lf 96218744414351) (lf 9298275985030361579536) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 9150566961834990714964) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 990895278490615868) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408773) (lf 963877533915988008) (lf 1098993765584617528) (lf 14295408773)) (node (lf 66524816023607) (lf 6863008542915004121128) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 1004393985764278284) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 7674476113383164837896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 963875884313002048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 864786790799114286) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892515) (lf 1098983322371915796) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 936825693676011532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061023700435124228) (lf 3539291) (lf 9002956945263654748180) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 6862972500923845558288) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434569) (lf 963875880890449984) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323209264) (lf 120952655151152) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 82209907429028706310520840) (lf 927848735286345744) (lf 103358120001584) (lf 82209907429028706310520840)) (node (lf 62125695639569) (lf 7084333436405832597532) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364884) (lf 1135043453861691504) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018089) (lf 1044943978019749958) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429905047) (lf 95668450951214) (lf 8560280145480326545468) (lf 14429905047)) (node (lf 103916399648923) (lf 864783492264230952) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 1004413776973873164) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 747672308155727880) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 123156241842248) (lf 1826977) (lf 1826977)) (node (lf 12027736546106405347334) (lf 7896161322331974303790) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16443580645) (lf 111057050353700) (lf 16443580645) (lf 16443580645)) (node (lf 3227955) (lf 936825693676175372) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8560280119092047478796) (lf 1204357)) (node (lf 1319057) (lf 116559172206676) (lf 1319057) (lf 1319057)) (node (lf 7181295691) (lf 864791191529979958) (lf 7181295691) (lf 7181295691)) (node (lf 57731273269289) (lf 105014500982822) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 13624254603) (lf 3441009) (lf 127550328602660) (lf 13624254603)) (node (lf 127554691580040) (lf 7896071233846752313360) (lf 127554691580040) (lf 127554691580040)) (node (lf 123159329751184) (lf 1008923970718318664) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224480056519836713138) (lf 1044957721042681906) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422773267) (lf 864780749122306076) (lf 1044949469739221040) (lf 3422773267)) (node (lf 12685041813) (lf 954848888547246108) (lf 12685041813) (lf 12685041813)) (node (lf 2040021) (lf 860285394489851912) (lf 2040021) (lf 2040021)) (node (lf 114852675792889672658288700) (lf 1004418179583852624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 954870335600754742) (lf 9003056057440805912656) (lf 14698111123)) (node (lf 16980091067) (lf 8043735271623384268840) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 860280997248581652) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 1044909887320424456) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73733) (lf 3162443) (lf 936830091722620948) (lf 73733)) (node (lf 10773348921001831055364) (lf 123156241973344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 761869) (lf 7822284280641524072506) (lf 761869) (lf 761869)) (node (lf 1925227) (lf 1044926379995160614) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3219847) (lf 846767993437683750) (lf 9731940485)) (node (lf 1400973) (lf 7896161305839299887120) (lf 1400973) (lf 1400973)) (node (lf 133605092909203) (lf 954876378217087054) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549845) (lf 127556167467064) (lf 16980549845) (lf 16980549845))) (node (node (lf 1243039678052057092) (lf 878297596123529256) (lf 990900775847247928) (lf 1243039678052057092)) (node (lf 93696104730989123407855654) (lf 9150593952646429409308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 1004423672310235144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 1044956066809110620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 963877535123947578) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 9298275998224501112872) (lf 516151) (lf 516151)) (node (lf 876647) (lf 936853735786283028) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 8560280116893024223240) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 8117414150532183326740) (lf 9597689991)) (node (lf 127005875298439) (lf 6420223621556246741008) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532684431) (lf 105560633049152) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 105015977410608) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 756694357259911184) (lf 846770192460939306) (lf 11745222791)) (node (lf 1071961176664260774) (lf 7084306414808068325404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 9298167936022699835476) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 1098981670956818492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 92369916395560) (lf 8117459208518689669180) (lf 1237015)) (node (lf 1405189058262908968) (lf 7896026211044618059816) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725987057749) (lf 76972189679628) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 6936642379230459625480) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 1008913531800387648) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 8265006131814288850990) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 122606686879780) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7674593209172499939340) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300038) (lf 3440993) (lf 91262686642212) (lf 9740205152083120300038)) (node (lf 57727112241161) (lf 7895990169053459496976) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 1116998268758130752) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161131920359472) (lf 134153237332016) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 79724190736521) (lf 981891930814890000) (lf 115454224302128) (lf 79724190736521)) (node (lf 1466419) (lf 783712104586002460) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 111063492976714) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 1099000917913403462) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805747849) (lf 954870335063883822) (lf 9002920943954426413126) (lf 10805747849)) (node (lf 9224227824150620029082) (lf 8265006128515753967656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 1004418175020449804) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 8560036922513145774088) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 136352529055816) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 9150539919346505515054) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 122609505796132) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 1098955282677432332) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 945837291111481364) (lf 1204359)) (node (lf 15100813457) (lf 981902379597906006) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 100063074910262) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129453998121) (lf 891817740720455718) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624369291) (lf 3539313) (lf 1044943972181000228) (lf 13624369291)) (node (lf 32438747488267) (lf 9298023783451228373008) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 1008926169741606984) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 108864469516344) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 1098993765584617520) (lf 12013707411)) (node (lf 12617924756) (lf 1116978477548503068) (lf 12617924756) (lf 12617924756)) (node (lf 51133398278219) (lf 891817738707189768) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 1044957723055947856) (lf 16980599029) (lf 16980599029))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 9003056064037875679324) (lf 8043618171440365453450)) (node (lf 1581245) (lf 9298113868637915480104) (lf 1581245) (lf 1581245)) (node (lf 12987084341976450695200) (lf 860285395295158292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 8117414143935113560072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 846758097833099284) (lf 2483200005)) (node (lf 30239724199943) (lf 1135030264486920288) (lf 30239724199943) (lf 30239724199943)) (node (lf 100948774286038799349235726) (lf 1135009369000837178) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958123) (lf 93464864096298) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3416479) (lf 1044926379994775590) (lf 1171471)) (node (lf 26941189349415) (lf 8265105194513416765456) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929188018558074372242) (lf 9298122896727891165262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 891817742196850748) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220755) (lf 878304193193394216) (lf 990902974870536248) (lf 1220755)) (node (lf 100617327796375) (lf 7084333443002902364200) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1098953083654496264) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 1099000919389798492) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 102265521045562) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 8264961095818015064110) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 945837291984273428) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 666609714423037964) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 7674737328758622568468) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 756683907067609104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 8265069192104676802624) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 111063492804656) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 819744752043212816) (lf 7674692304856976687146) (lf 1187857)) (node (lf 35737416622121) (lf 7895963154052764991516) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 8265123247394833252438) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 936857580520210502) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237139) (lf 1134999476013858856) (lf 8560199080687033729084) (lf 1237139)) (node (lf 67624059232299) (lf 9297978760649094119464) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057693) (lf 76972189745164) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 74770012209160) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 1135012670153392192) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 954858784151896110) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 105015306240036) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 936825693676109836) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9731907717) (lf 3539297) (lf 93461709930532) (lf 9731907717)) (node (lf 31338833158153) (lf 9150368766067990708240) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096337) (lf 963883575726948424) (lf 7584096337) (lf 7584096337)) (node (lf 7986896947) (lf 891817741525762098) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697043081) (lf 107212048302096) (lf 936852081955274800) (lf 114908697043081)) (node (lf 11289920813158002606098) (lf 819740898920677404) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430134423) (lf 860264503768612872) (lf 14430134423) (lf 14430134423)) (node (lf 16980599019) (lf 945866978798223434) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970997764232) (lf 1008901980485435427) (lf 9003056051943247773766) (lf 87970997764232)) (node (lf 35738222026781) (lf 927833887450136616) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 1044940126306500620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969217) (lf 936823494652854280) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 981897981551394894) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 1008901981559586862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 120959097602084) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 9002857861673805905932) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 8117477196528920117260) (lf 155653)) (node (lf 4362346513) (lf 1117005970372755534) (lf 4362346513) (lf 4362346513)) (node (lf 4899528713) (lf 9298276001523035996206) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 134153237332004) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3178857) (lf 120952453464100) (lf 1138699)) (node (lf 57727649128457) (lf 819734304535265296) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843385361) (lf 1135020364117164104) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662547) (lf 1004417078058942514) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233932) (lf 878294296783290396) (lf 990900775847247920) (lf 936836693155233932)) (node (lf 12550824083) (lf 7822257242551085383708) (lf 12550824083) (lf 12550824083)) (node (lf 16711868629) (lf 105012487553032) (lf 16711868629) (lf 16711868629)) (node (lf 16846250203) (lf 1044946177043005514) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 8117513259410799607882) (lf 6107144219)) (node (lf 1423205656064114716) (lf 92366493515816) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 794719) (lf 1099000914021089292) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 8560090965708674318344) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3227975) (lf 6936723450620822208532) (lf 1597579)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 954863184077553718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 1004417077253636134) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1946263563) (lf 3252619) (lf 990907372917112868) (lf 1946263563)) (node (lf 15772016811) (lf 1008885487811231760) (lf 15772016811) (lf 15772016811)) (node (lf 12470404365078758055954) (lf 1135030259721961544) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 139104664576213) (lf 114362027737144) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 891816085010481208) (lf 14161240211)) (node (lf 16376103060) (lf 954848890426392604) (lf 16376103060) (lf 16376103060)) (node (lf 121510733439131) (lf 936853734980976648) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050869) (lf 1044950575089516626) (lf 17249050869) (lf 17249050869))) (node (node (lf 51131384569869) (lf 864793393975787578) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548445) (lf 9150566937645734903848) (lf 1548445) (lf 1548445)) (node (lf 15101304993) (lf 860290892853379092) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 8560181037701221892104) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 990873288056438804) (lf 10000375941)) (node (lf 100617059377319) (lf 1135043458626453624) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 1008908578629353530) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 945849386612178986) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3408255) (lf 1044926379994841126) (lf 5301985295)) (node (lf 91276186993368266130636814) (lf 1008885488885170192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045651) (lf 963886876006727764) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 945860937725395004) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286293) (lf 927848736896958504) (lf 1098992666072973368) (lf 1286293)) (node (lf 1107989974220062870) (lf 783718701655769128) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869909) (lf 76972189581324) (lf 6241869909) (lf 6241869909)) (node (lf 1007711) (lf 630578718380752904) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 70922862534705) (lf 8264979110216524578862) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 1044940126843371540) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 76969572335628) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 8560226080294565445652) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 9150341744470226436112) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 954868681635692608) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913457) (lf 115461539381296) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398537) (lf 878307490117713936) (lf 846774590507466800) (lf 44533509398537)) (node (lf 62125695688721) (lf 9297915703657241051164) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832803989) (lf 1008926170815397978) (lf 14832803989) (lf 14832803989)) (node (lf 16712130793) (lf 990900782491205702) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642899) (lf 878304193596047406) (lf 9002947960054632546364) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 837761897184313384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 1004411577950584844) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958079) (lf 936823494652755976) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 117658683621448) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 1135002771931070510) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 108858027065380) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 846753699786588172) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 9518673074317735018500) (lf 3440961) (lf 8117504218126684389388) (lf 9518673074317735018500)) (node (lf 10805813393) (lf 1008922875703066708) (lf 10805813393) (lf 10805813393)) (node (lf 7047028745) (lf 864791188845625398) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642343) (lf 105014500917286) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3285391) (lf 108856349229092) (lf 9597722763)) (node (lf 11342758024) (lf 837748703044780048) (lf 11342758024) (lf 11342758024)) (node (lf 15034097870) (lf 116555749425224) (lf 15034097870) (lf 15034097870)) (node (lf 16846315731) (lf 990889780932476978) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 1044946171204288560) (lf 3422724115)) (node (lf 133603213631667) (lf 864776897878818844) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040023) (lf 860280996443275272) (lf 2040023) (lf 2040023)) (node (lf 2072701) (lf 1099000918181838922) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 9002956978249003581520) (lf 12550643867)) (node (lf 106115557187741) (lf 927833889731887144) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843423) (lf 860278798225293332) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 936823494652919816) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3424585) (lf 81367618945044) (lf 872488965)) (node (lf 1315073083908046852) (lf 119859854573658) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 6241738765) (lf 9150593966940080570422) (lf 6241738765) (lf 6241738765)) (node (lf 1117020816129425576) (lf 990883183862710310) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720907) (lf 3449251) (lf 765703199339659302) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 8265069165716397735952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 7896161339924160348238) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 122609640030264) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190509587) (lf 1134996726765027356) (lf 1044938474622779448) (lf 46731190509587)) (node (lf 65424767508519) (lf 981870488190664732) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410684874907) (lf 945830694914506760) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050813) (lf 1098993765584724050) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 9298167911833444024360) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 909832138022010900) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 8560226073697495678984) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 7453331363877431509012) (lf 4764803079)) (node (lf 127005875314855) (lf 7084252365015470014480) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 963875879145504832) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072805) (lf 1098971775352168490) (lf 2072805) (lf 2072805))) (node (node (lf 13892722831) (lf 119859854393379) (lf 8560199068592405823526) (lf 13892722831)) (node (lf 131403384971431) (lf 6420223628153316507676) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 9298140914424935563348) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 1044940129527726140) (lf 16577781975) (lf 16577781975))) (node (node (lf 1745045) (lf 981891932425502760) (lf 1044956066809086008) (lf 1745045)) (node (lf 66524279136297) (lf 7084369471799921393704) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869853) (lf 860280996711710732) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 8117197971152999383048) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 963877535526600768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 7600923345159537033262) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990891) (lf 1098959680724262932) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 990868890009763852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 8560280123490093989908) (lf 9740205138888510980100)) (node (lf 57727649128487) (lf 7084333429808762830864) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523123217) (lf 1008911877164236864) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488242360368) (lf 122610311200816) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 82209907429036952849072140) (lf 954870333050617872) (lf 108856349229104) (lf 82209907429036952849072140)) (node (lf 62126769446929) (lf 783712101901647900) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 105012488036360) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 1044943972181205062) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659209) (lf 107214061240366) (lf 9003056046445689634876) (lf 10134659209)) (node (lf 102816351084699) (lf 7600923341861002149928) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 936825694683004940) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 747672308692598792) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 123158389325896) (lf 1269911) (lf 1269911)) (node (lf 12027736550504451858438) (lf 8043735274921919152174) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2007269) (lf 122609103093796) (lf 2007269) (lf 2007269)) (node (lf 3277107) (lf 945832893065134092) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 81367081975828) (lf 1335429)) (node (lf 1581217) (lf 116561319690324) (lf 1581217) (lf 1581217)) (node (lf 58829979639883) (lf 9298023804341949300790) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 122606687027238) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3457393) (lf 936852081955274788) (lf 11476787339)) (node (lf 127554691580040) (lf 8265006115321614434320) (lf 127554691580040) (lf 127554691580040)) (node (lf 123159329751184) (lf 117655261069384) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007157) (lf 1098976173398679602) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 878307490923020316) (lf 1098992666072973360) (lf 5570453523)) (node (lf 16443220147) (lf 981870486714122268) (lf 16443220147) (lf 16443220147)) (node (lf 2040033) (lf 801715506838388744) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227422780) (lf 990906273606893648) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 8560280157574954451026) (lf 12550627467)) (node (lf 12685107357) (lf 8265096200508301541416) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 1004396185324437524) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1098953083654176776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 945837291111579668) (lf 1409392645)) (node (lf 1315106069256880132) (lf 123158389456992) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1495245659191197708) (lf 864793390553235514) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 8255266891) (lf 1098983323579875366) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 3244411) (lf 891803990382477350) (lf 10537279629)) (node (lf 1548429) (lf 8265096187314162008080) (lf 1548429) (lf 1548429)) (node (lf 133605361344659) (lf 8265105228598277226574) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 127550328922168) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046450943836164) (lf 819747502097350696) (lf 1044943972181000248) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 1116978477548830748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1044940126038065160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 1044957723861254236) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386186381) (lf 981891933633462330) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 7084369475098456277038) (lf 516143) (lf 516143)) (node (lf 942183) (lf 936830092729516052) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 9003001974662858768392) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 8560136008302017871892) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 6715371526736136437776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 1116998268757803072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 108864469516336) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 878294295977984016) (lf 936842186350526506) (lf 13892706439)) (node (lf 1071961176664260750) (lf 756690504137375772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433429) (lf 1117009263874408532) (lf 7852433429) (lf 7852433429)) (node (lf 2039929) (lf 909835989198389318) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 107213658914856) (lf 8560181066288524214332) (lf 3691175955)) (node (lf 1405189058732695592) (lf 8264961092519480180776) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 53332555767837) (lf 860285394758287372) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 8117233999950018412552) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 105564055928896) (lf 778273) (lf 778273)) (node (lf 140750441922720) (lf 864786793483468846) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990819) (lf 105014769303588) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 8560036924712169029644) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300036) (lf 3473761) (lf 91263223513124) (lf 9740205152083120300036)) (node (lf 31339370061861) (lf 8043564121643404345360) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510223433) (lf 1135012667536048192) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 134148203995184) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 1008895936393117712) (lf 120952453529648) (lf 114908697059469)) (node (lf 63225878470707) (lf 9150368772665060474908) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038389123694614) (lf 115461539487826) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255135803) (lf 936859785985917002) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319061) (lf 963877534318641198) (lf 8560226107782356140102) (lf 1319061)) (node (lf 9224227824150619963546) (lf 864783494948585512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053717661) (lf 990896930777956364) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 74770549178376) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 138551552344136) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 9298113871936450363438) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 115461539381284) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 7674692288364302270476) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 990873288056274964) (lf 1335431)) (node (lf 15101075617) (lf 1008923977362178134) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173398212802) (lf 1116992771199664182) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500509225) (lf 1004411579695415334) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3178869) (lf 990902974870536228) (lf 13624500363)) (node (lf 10994736874783047434250) (lf 927820693310603280) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026200147) (lf 119854284357704) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724918087124272316500) (lf 108858027065400) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161191059) (lf 954870333855924252) (lf 1044956066809086000) (lf 14161191059)) (node (lf 16376103090) (lf 1134992876326420508) (lf 16376103090) (lf 16376103090)) (node (lf 67626072694859) (lf 891787499385962504) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 1098992666073096272) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 100066497790006) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 963862686750916648) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 801722103908155412) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 8560136001704948105224) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3359055) (lf 891794094777892884) (lf 172037)) (node (lf 56628540203047) (lf 136350381572208) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 8265096210403906191418) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056427) (lf 891817740988891178) (lf 2056427) (lf 2056427))) (node (node (lf 1140973579) (lf 3506557) (lf 1098969576328527910) (lf 1140973579)) (node (lf 61026184060971) (lf 963849492611383312) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929206032956583854226) (lf 8265123242996786741326) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 891816086688284732) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 864783498371137576) (lf 1044946171204288568) (lf 14295408787)) (node (lf 135801968418983) (lf 783718698971414568) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 860268902083624972) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 1099005865245966440) (lf 1056879) (lf 1056879))) (node (node (lf 103914386137229) (lf 107214866874426) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 819750797209681966) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1004418175557320724) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 6936642381429482881036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 9002902902068126203924) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 7822176171160722800656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 927847083871420480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 111057050353712) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 878301992559493136) (lf 7674737340853250474026) (lf 26939175854093)) (node (lf 26941189333009) (lf 8043537106642709839900) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206611) (lf 981902374027870294) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872496543863466164280) (lf 1004417079401119814) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237127) (lf 1135014319756378152) (lf 9002920938456868274236) (lf 1237127)) (node (lf 32439015923739) (lf 7084387486198430908456) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 122604942196748) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 74770549080072) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 1135014321366990912) (lf 188431) (lf 188431)) (node (lf 696393) (lf 963865983540854830) (lf 696393) (lf 696393)) (node (lf 7852597349) (lf 12818251812) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 990868890009862156) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454789) (lf 3162467) (lf 3758489636) (lf 92918464454789)) (node (lf 57728185999397) (lf 9297942718657935556624) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223377) (lf 981897974504865864) (lf 6510223377) (lf 6510223377)) (node (lf 8255332435) (lf 1004411580500721714) (lf 8255332435) (lf 8255332435))) (node (node (lf 114909770817677) (lf 1116999919636250640) (lf 990895278289027120) (lf 114909770817677)) (node (lf 11289920815357025861650) (lf 7822239228152575868956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577650887) (lf 630578720997998600) (lf 16577650887) (lf 16577650887)) (node (lf 16980599003) (lf 1004418179181199434) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 1008901984982138926) (lf 7748569370736682729546) (lf 1269787)) (node (lf 68723839311931) (lf 954855485617012776) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 1044912086343999500) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 945830694041813000) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 1008919577168183374) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 9150593962542034059310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 120952655151140) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 7674737324360576057356) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 8560199054298754662412) (lf 90119)) (node (lf 6509830161) (lf 1135020368882270286) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 7084387493895012302902) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 134148203995172) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3211625) (lf 127550328537124) (lf 2885787659)) (node (lf 57728185999369) (lf 9150404794865009737744) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192721) (lf 963886874261880904) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 945860937054306354) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233928) (lf 783715955829489692) (lf 1044943972181000240) (lf 936836693155233928)) (node (lf 16308986035) (lf 864776895194464284) (lf 16308986035) (lf 16308986035)) (node (lf 1761493) (lf 74773166325768) (lf 1761493) (lf 1761493)) (node (lf 16846250171) (lf 1044946171204460618) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 1116999921649516590) (lf 8560280153176907939914) (lf 6107389979)) (node (lf 1423205656265465884) (lf 1116985074618269736) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778331) (lf 105013292859412) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 846751500763332616) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3293511) (lf 9002758786880050085908) (lf 1597587)) (node (lf 1368227) (lf 1008926174237950042) (lf 1368227) (lf 1368227)) (node (lf 663627) (lf 9150539923744552026166) (lf 663627) (lf 663627)) (node (lf 136355080093924) (lf 945860936248999974) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 15944059559941) (lf 3375481) (lf 1098993765584617508) (lf 15944059559941)) (node (lf 12550758539) (lf 79172353982480) (lf 12550758539) (lf 12550758539)) (node (lf 12470512451469814947858) (lf 136347495825480) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16980549875) (lf 114355585286200) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 89620667564060) (lf 909830483788398648) (lf 14161436819)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 936823495659749384) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 1044950569250971730) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85835946946058649289785356) (lf 878307492936286266) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2072765) (lf 9298140890235679752232) (lf 2072765) (lf 2072765)) (node (lf 17248821457) (lf 891817739512496148) (lf 17248821457) (lf 17248821457)) (node (lf 3440913) (lf 9002902895471056437256) (lf 3440913) (lf 3440913)))) (node (node (node (lf 81373256810629) (lf 3211601) (lf 1044916484390191124) (lf 81373256810629)) (node (lf 96218610196615) (lf 6198808649475800924176) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 1116994970223247418) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 990896932791222314) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3441023) (lf 7674692302657953431590) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 1116971880479064080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 8265123246295321624660) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 945859282216828988) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 954855490918711336) (lf 990907372917112888) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 9150368779262130241576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 860278797688422412) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 6936606350433440595976) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 927848738507571264) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241712) (lf 837765195719196718) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 1044916484390510612) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 846753699786424332) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3473755) (lf 9002947938064399990804) (lf 1122313)) (node (lf 57727112241189) (lf 9297915697060171284496) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 9150539929242110165056) (lf 5436465169) (lf 5436465169)) (node (lf 62129454063665) (lf 115455096930352) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82208726765350394861289480) (lf 107212047974416) (lf 936846584397054000) (lf 82208726765350394861289480)) (node (lf 35737416572945) (lf 6715398554930970476572) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443416725) (lf 1117015860944175200) (lf 16443416725) (lf 16443416725)) (node (lf 17249018101) (lf 990900776048754758) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 8117513251714218213436) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9150422822457658785832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 909832137485139980) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 990866690986508296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 117660831105096) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854519879) (lf 7822347324439237607470) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 827429) (lf 122608834625572) (lf 827429) (lf 827429)) (node (lf 3162419) (lf 891789696731381772) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 8560226075896518934540) (lf 1106053)) (node (lf 12953329821) (lf 1008922877850550356) (lf 12953329821) (lf 12953329821)) (node (lf 12101532530700077023240) (lf 7822284278442500816950) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66527500755017) (lf 860285396503117862) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403029131) (lf 3375473) (lf 114354578456612) (lf 10403029131)) (node (lf 15570641062) (lf 864770298124697616) (lf 15570641062) (lf 15570641062)) (node (lf 123159329751184) (lf 1117009263874179144) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 1044940128856637490) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 837759151358033948) (lf 945870276460675120) (lf 5570207763)) (node (lf 133603213598867) (lf 9150449837458353291292) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950549) (lf 105012487651336) (lf 16711950549) (lf 16711950549)) (node (lf 68727329235005) (lf 945870283775557712) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 107214598111286) (lf 8560280156475442823248) (lf 14698127515)) (node (lf 1548475) (lf 9150512894450206359592) (lf 1548475) (lf 1548475)) (node (lf 1827035) (lf 747678908379611156) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 945830694041878536) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 846758097833033748) (lf 1409359877)) (node (lf 1315106069458231330) (lf 1117012567442522202) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 761937) (lf 1116992771199991862) (lf 761937) (lf 761937)) (node (lf 136355080093864) (lf 1004423674323501094) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 9731940491) (lf 3539321) (lf 801731996492890150) (lf 9731940491)) (node (lf 12684976269) (lf 927820695592353808) (lf 12684976269) (lf 12684976269)) (node (lf 133605361377491) (lf 8043735292514105196622) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 120959097602104) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891726479364) (lf 1135014318951071772) (lf 936857579513495608) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 990896930509520904) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549853) (lf 1099000918718709842) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663780156267462668) (lf 927848738104918074) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1116985074618597416) (lf 532543) (lf 532543)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 8117513223126915891208) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 7674692292762348781588) (lf 2617434119)) (node (lf 100617059360903) (lf 702640711539064848) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 981890277923422272) (lf 113813078204559) (lf 113813078204559)) (node (lf 16913350884) (lf 105015306240048) (lf 16913350884) (lf 16913350884))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 8560226090190170095654) (lf 11745222795)) (node (lf 131403384938639) (lf 6715371533333206204444) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852499029) (lf 1008922872280514644) (lf 7852499029) (lf 7852499029)) (node (lf 16577781943) (lf 1044938474623066172) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 1008898686447255592) (lf 1098999263142838328) (lf 10537312389)) (node (lf 66524816023593) (lf 819747495990444072) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 765688908842614796) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 8559919828922833928200) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 981891934036115520) (lf 270363) (lf 270363)) (node (lf 106115624304800) (lf 7822284274044454305838) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 1099000914557960212) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1044912086343516172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 9003001981259928535060) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 783705504831881232) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 9150593972437638709312) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323012656) (lf 127556167467056) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 963877532305375248) (lf 111055640920112) (lf 82209907429036952849072136)) (node (lf 11215908654132681310224) (lf 7822203199355556839452) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856248672326) (lf 105012756471820) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 1098987173548294214) (lf 2056315) (lf 2056315))) (node (node (lf 1237141) (lf 927848737299611694) (lf 7748542346939895201862) (lf 1237141)) (node (lf 7010609527555859234970) (lf 7822284270745919422504) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 945860934504169484) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 7453232278088559411208) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 10939662408) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511622) (lf 8265096203806836424750) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 114362027737124) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 990868890009927692) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 81367618846740) (lf 1597573)) (node (lf 1843361) (lf 1117009268907638868) (lf 1843361) (lf 1843361)) (node (lf 12175328519692063694858) (lf 954863182198407222) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 66528037642313) (lf 860290894061338662) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3482023) (lf 1044938474622779428) (lf 13624270987)) (node (lf 15570641032) (lf 864770300809052176) (lf 15570641032) (lf 15570641032)) (node (lf 15034097808) (lf 1117010363385823304) (lf 15034097808) (lf 15034097808)) (node (lf 68727597867093) (lf 1099000916571226162) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 89620667236380) (lf 990907372917112880) (lf 10134659219)) (node (lf 16443138197) (lf 1008892084880998428) (lf 16443138197) (lf 16443138197)) (node (lf 136354475983060) (lf 105012487716872) (lf 136354475983060) (lf 136354475983060)) (node (lf 14020088513050675216444) (lf 1004423677142073424) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 9003002015344788996178) (lf 14698111115)) (node (lf 16980091067) (lf 954855487496159272) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695248) (lf 105013292957716) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 7305757404690416893960) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 990873288056373268) (lf 2483134469)) (node (lf 1368103) (lf 1117015865977405536) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 102262098165818) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 1098969576328912934) (lf 8255266859) (lf 8255266859))) (node (node (lf 10537246853) (lf 3375485) (lf 936839987327270950) (lf 10537246853)) (node (lf 12617859212) (lf 954842293356625936) (lf 12617859212) (lf 12617859212)) (node (lf 8929206034056162730178) (lf 963883577471844430) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 134153237332024) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678521843716) (lf 878301994170105896) (lf 1098987168514752568) (lf 1243039678521843716)) (node (lf 93696104730989123407757334) (lf 6715398561528040243240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 1044909887320743944) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 1098999268176199772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 1008908582051905594) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 819750794525327406) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 1004417076045676564) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 9003056017858387312648) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 9002857866071852417044) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 6862945479326081286160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 1135012667535720512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 108858027065392) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 990885382684278826) (lf 13892968591)) (node (lf 1071961176664227982) (lf 7600815248872875294748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 1135023662652325972) (lf 14832804051) (lf 14832804051)) (node (lf 66528306077753) (lf 909835982755938374) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175943) (lf 1116985077504344104) (lf 7674755365147364638780) (lf 3691175943)) (node (lf 1531963) (lf 819747498674798632) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 801717705861644300) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 9002677715489687502856) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 107215269527616) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 9150449847353957941294) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 12818186276) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 76969572433932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9731907719) (lf 3490145) (lf 936839987327189028) (lf 9731907719)) (node (lf 26940786647049) (lf 8264925050528321617936) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965257) (lf 9298276011418640646208) (lf 7583965257) (lf 7583965257)) (node (lf 7852679251) (lf 105015306289202) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 127550328602672) (lf 114908697059465)) (node (lf 11289668611578869858322) (lf 9297942725255005323292) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430134471) (lf 127556167467103) (lf 14430134471) (lf 14430134471)) (node (lf 114248065300118170422165562) (lf 936859779543466058) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1220745) (lf 981880387217866798) (lf 9002947965552190685254) (lf 1220745)) (node (lf 9224227823600260169882) (lf 9150449844055423057960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520916) (lf 990868890211549196) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034753) (lf 891787497708060680) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 954876383787122766) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 963865985285799982) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 115455096930340) (lf 16040927463) (lf 16040927463)) (node (lf 3211577) (lf 8117414146134136815628) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1044916484390027284) (lf 1597575)) (node (lf 303139) (lf 117658683834454) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 1135007169977581622) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807456308923179341512744) (lf 909832139229970470) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 990906273405468708) (lf 7453250302387237781643)) (node (lf 10994736881380117200906) (lf 954842291477479440) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026216531) (lf 1135026961187029064) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 122608834625592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 1098999263142838320) (lf 12013723795)) (node (lf 134153036513428) (lf 927827292662120476) (lf 134153036513428) (lf 134153036513428)) (node (lf 104576584825608357357961242) (lf 1004411577682149384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 1099000918584492112) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 107214598438966) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 9150548923247225389096) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450596896) (lf 1004400583371014164) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293449) (lf 7453376393276635529224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3408207) (lf 909808493555810324) (lf 303109)) (node (lf 88859811120685952419553314) (lf 136352529055856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 954865383100809274) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925323) (lf 891806191083634730) (lf 1925323) (lf 1925323))) (node (node (lf 1140973575) (lf 3539325) (lf 6936777503711955402790) (lf 1140973575)) (node (lf 61026184060967) (lf 9150548910053085855760) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929206034056095482002) (lf 1008919573745631310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1004411581171810364) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 878307491728326696) (lf 945870276460675128) (lf 10537312403)) (node (lf 855784546461073558) (lf 7822203205952626606120) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321755) (lf 666609717040283660) (lf 6510321755) (lf 6510321755)) (node (lf 1056863) (lf 1099005860212703327) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 105557948629027) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 9297978763947629002798) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7674512144379207122956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 9002920916466635718676) (lf 11208417415)) (node (lf 1384489) (lf 7895963147455695224848) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 7896161332227578953792) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 122609103093808) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 837759150552727568) (lf 7748569353144496685098) (lf 44531361898509)) (node (lf 62125695688745) (lf 8264898035527627112476) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 1008923971792142422) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417144) (lf 945864786217418822) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1499287) (lf 819750800632234030) (lf 7748569363040101335100) (lf 1499287)) (node (lf 67623924949035) (lf 837761894499958824) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 860290892316508172) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 846751500763168776) (lf 2023647) (lf 2023647))) (node (node (lf 778255) (lf 113262784528456) (lf 778255) (lf 778255)) (node (lf 827465) (lf 1008901980485648430) (lf 827465) (lf 827465)) (node (lf 860261) (lf 6375800868) (lf 860261) (lf 860261)) (node (lf 3195179) (lf 1044912086343614476) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11342520453) (lf 3228003) (lf 103358119936036) (lf 11342520453)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 1008919572671742024) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 1004413779524010034) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 1134996725959720976) (lf 1044938474622779440) (lf 720655664502898824)) (node (lf 12550856883) (lf 8264961085922410414108) (lf 12550856883) (lf 12550856883)) (node (lf 14430036119) (lf 860268901815189512) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 990902981514461258) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378259) (lf 1008913530592428078) (lf 8117504252211544850506) (lf 1946378259)) (node (lf 68723570860061) (lf 963862685005971496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 1044957718492545036) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 990866690986606600) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 1008919579315667022) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 9298167915131978907694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 122610311200804) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 8560181039900245147660) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 9002920912068589207564) (lf 155655)) (node (lf 6510092321) (lf 963886881576763476) (lf 6510092321) (lf 6510092321)) (node (lf 7047094345) (lf 837769591081353270) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266164902) (lf 134155384815652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3309929) (lf 134148203610148) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 7084387473004291375120) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 101553901350691461298454544) (lf 981901273039798344) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577880275) (lf 1004418177570586674) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155217544) (lf 878297595318222876) (lf 936859778536783920) (lf 936836693155217544)) (node (lf 16308920467) (lf 7822284264148849655836) (lf 16308920467) (lf 16308920467)) (node (lf 16711950551) (lf 860278797419986952) (lf 16711950551) (lf 16711950551)) (node (lf 16846119099) (lf 1044957722653294666) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 1135002774548742190) (lf 8117513262709334491216) (lf 10537361555)) (node (lf 12953559227) (lf 1134999473396187176) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 81370236092436) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 891787497708126216) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 6936741465019331723284) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1008926176385433690) (lf 1400995) (lf 1400995)) (node (lf 761931) (lf 9298113876334496874550) (lf 761931) (lf 761931)) (node (lf 1117020816129425576) (lf 1004418176765280294) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1946296333) (lf 3408249) (lf 1044956066809085988) (lf 1946296333)) (node (lf 15772115115) (lf 1116971880478736400) (lf 15772115115) (lf 15772115115)) (node (lf 12470512453668838203410) (lf 138546787516488) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662549) (lf 122609505796152) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 107212853608476) (lf 936852081955274808) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9298113862040845713436) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1004417075240370184) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 1044957723190165586) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127537679366701088780) (lf 102265520717882) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 1008898683024703528) (lf 16980091037) (lf 16980091037)) (node (lf 15101206689) (lf 891794096455729172) (lf 15101206689) (lf 15101206689)) (node (lf 3457297) (lf 7674755336560062316552) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3244369) (lf 1098959680723943444) (lf 1105927)) (node (lf 127005338443943) (lf 6420169578360718196752) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 927847081589669952) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 990885382885965866) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3473791) (lf 8117414160427787976742) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 1134986279256981520) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433491) (lf 981901274516242516) (lf 7852433491) (lf 7852433491)) (node (lf 16577880279) (lf 990896933999181884) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220741) (lf 954870334661230632) (lf 1044950569250865208) (lf 1220741)) (node (lf 35737953558569) (lf 9297942731852075089960) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 747674510333100044) (lf 51133398294557) (lf 51133398294557)) (node (lf 909407) (lf 7305541231908302716936) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615939724) (lf 954870336271843392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 9297996778346138517550) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 1044957719029415956) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 909804095509135372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 8117513229723985657876) (lf 40134926016521)) (node (lf 31339370061863) (lf 6715398548333900709904) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412361) (lf 9298113881832055013440) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323209296) (lf 120959097602096) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82209907356971112272592904) (lf 927831143100301328) (lf 990889780730806320) (lf 82209907356971112272592904)) (node (lf 62126769446953) (lf 6862972507520915324956) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206549) (lf 1135030259722092640) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114409) (lf 1004423676470984774) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 9002956967253887303740) (lf 14429642887)) (node (lf 94905178124557991190806554) (lf 9297996775047603634216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977949) (lf 909804096918732812) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 1044909887320260616) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 119859854393416) (lf 1564833) (lf 1564833)) (node (lf 12027664488512367419398) (lf 927837188266770478) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1908965) (lf 111063492804644) (lf 1908965) (lf 1908965)) (node (lf 3195187) (lf 909804095509299212) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 9002947933666353479692) (lf 1138821)) (node (lf 15100813469) (lf 116555749425187) (lf 15100813469) (lf 15100813469)) (node (lf 6107553867) (lf 8265006136212335362102) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 1004400584578973734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3408241) (lf 120952453529636) (lf 11476770955)) (node (lf 127554691580040) (lf 7822284257551779889168) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027440272) (lf 981902372551442504) (lf 14027440272) (lf 14027440272)) (node (lf 16309182643) (lf 1044932977064927282) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 878304192388087836) (lf 990906273405468720) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 927827290380369948) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843413) (lf 74773166424072) (lf 1843413) (lf 1843413)) (node (lf 14020102025499227619420) (lf 945870277333106768) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 9003002014245277368400) (lf 12550627475)) (node (lf 12685107357) (lf 7896161319033439420456) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 1004393986301149204) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 990866690986672136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 909808493555744788) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 1135026965952036954) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 663565) (lf 864793387868880954) (lf 663565) (lf 663565)) (node (lf 136355080077480) (lf 1044940128051331110) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 10537246859) (lf 3187075) (lf 91263223595046) (lf 10537246859)) (node (lf 1548459) (lf 9150512881256066826256) (lf 1548459) (lf 1548459)) (node (lf 120410953375891) (lf 8265096221399022469198) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 120952655151160) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243039678521843730) (lf 783718705078321192) (lf 945864778902454328) (lf 1243039678521843730)) (node (lf 65424633258023) (lf 1008892085954936860) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 990866691188293640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549821) (lf 1044956072647655516) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736230924) (lf 954870335869190202) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 1134999473396514856) (lf 516155) (lf 516155)) (node (lf 942181) (lf 1004413777510744084) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 9002956938666584981512) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 7748479269057321205780) (lf 4765048839)) (node (lf 127005875364007) (lf 702640714223419408) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 1008911876090298432) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 12818251824) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 878287698908119056) (lf 8560280133385698639910) (lf 13892706443)) (node (lf 855780147877691534) (lf 6862945485923151052828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820693) (lf 9150593983432754987092) (lf 6241820693) (lf 6241820693)) (node (lf 16577650871) (lf 1098983325056270396) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 1008913530189774888) (lf 7674737350748855124028) (lf 14295474325)) (node (lf 11511308769138242404392) (lf 7822239234749645635624) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321749) (lf 105012756086796) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 666607515399782408) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 1008911880586788928) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 7896071250339426730030) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 105014500835364) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 747674507715854348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 9003056024455457079316) (lf 9740205152082650513412)) (node (lf 57728185999399) (lf 7822203192758487072784) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 9298167925027583557696) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991730552880) (lf 127550328922160) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849055752) (lf 981874338628845584) (lf 114354578456624) (lf 82209907429036952849055752)) (node (lf 11216124835161333628944) (lf 8264925057125391384604) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 12618104422856248672278) (lf 12818571300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 1098987168514957382) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237129) (lf 954858789453594670) (lf 8117477228414757322822) (lf 1237129)) (node (lf 9224227824150620029098) (lf 7896071247040891846696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218709) (lf 945832893937762316) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067521) (lf 7674593206973476683784) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 13087146056) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 954858786031042606) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 114355585286180) (lf 7047274567) (lf 7047274567)) (node (lf 3326259) (lf 1044912086343680012) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 846758097832935444) (lf 1138823)) (node (lf 12953329809) (lf 1135023667417153620) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 1008906378532159542) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 1004406082137194534) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3506545) (lf 936857579513495588) (lf 11476885643)) (node (lf 1400875) (lf 9150449830861283524624) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1135024762163740744) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 105015977410616) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 107212853280796) (lf 1044950569250865200) (lf 10403094675)) (node (lf 16443220117) (lf 85769423749148) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 74773166489608) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 1044949469739343952) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 9003056058540317540434) (lf 14698373275)) (node (lf 139100906021021) (lf 9150539916047970631720) (lf 139100906021021) (lf 139100906021021)) (node (lf 12986944728738600452128) (lf 122605479002132) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 7674692286165279014920) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3342667) (lf 1098959680723877908) (lf 106501)) (node (lf 30239724216359) (lf 1135030262339436640) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806791) (lf 1116994970222919738) (lf 61028331806791) (lf 61028331806791)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3391869) (lf 945847186716229670) (lf 702640716170477700)) (node (lf 1433647) (lf 9150539902853831098384) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 9150548944137946316878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 134155384815672) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312403) (lf 837761900606865448) (lf 936859778536783928) (lf 10537312403)) (node (lf 93696104730988573316399126) (lf 6862972514117985091624) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 1098983321566609416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 1098999263142862940) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 1008913531397734458) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 7822239238048180518958) (lf 1564859) (lf 1564859)) (node (lf 13060808272824844976162) (lf 945860935041040404) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3391773) (lf 666609713886167052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 7453376399873705295892) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 7084306408210998558736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 7822347334334842257472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 122608834625584) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 6936777505910978658346) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 7822176177757792567324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416787) (lf 9298276022413756923988) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515496) (lf 1004413780866187334) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838921751) (lf 1116999921246863400) (lf 8117477222917199183932) (lf 5838921751)) (node (lf 33539064487979) (lf 9150404808059149271080) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 105012756152332) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 747672307484622856) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 1116998271643877440) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 6375735332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 909804095509233676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 1044926379994693668) (lf 11342520455)) (node (lf 57727649128485) (lf 783705507516235792) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436416017) (lf 954876376337989704) (lf 5436416017) (lf 5436416017)) (node (lf 7852679219) (lf 860290894866645042) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 89619862257680) (lf 134148203675696) (lf 88520417976457)) (node (lf 11289920815357227327522) (lf 7084369465202851627036) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16577650899) (lf 134153237332063) (lf 16577650899) (lf 16577650899)) (node (lf 16980599027) (lf 1004417079669555274) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319049) (lf 981891932828155950) (lf 8560280150977884684358) (lf 1319049)) (node (lf 1548349) (lf 9298023796645367906344) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 1004423672578670604) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969249) (lf 909801896485978120) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 963883583041880142) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 981880383795314734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 122609640030244) (lf 16577798375) (lf 16577798375)) (node (lf 3277113) (lf 8560136003903971360780) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1098959680723779604) (lf 1204363)) (node (lf 319523) (lf 117660831318102) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 7896161326730020814902) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751456828358694338600) (lf 936853736994242598) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3309941) (lf 1044949469739221028) (lf 1155085)) (node (lf 12550791339) (lf 963849490866438160) (lf 12550791339) (lf 12550791339)) (node (lf 50033618214931) (lf 123152819290184) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 111057050353720) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 7674692309255023198258) (lf 14161207443)) (node (lf 16376021140) (lf 8043735265026314502172) (lf 16376021140) (lf 16376021140)) (node (lf 104576584825608357357895706) (lf 909832137216704520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 990907379560972370) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 1116999922186387510) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 8265123222106065813544) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 105013293023252) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 7674737322161552801800) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 936830091722686484) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 138549404860528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 9150539925943575281722) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925291) (lf 909820589593149482) (lf 1925291) (lf 1925291))) (node (node (lf 3154255887) (lf 3359103) (lf 936839987327336486) (lf 3154255887)) (node (lf 25841409253391) (lf 9298122862643030704144) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1117005965339525198) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 909830485197799484) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408787) (lf 92369916067880) (lf 990906273405468728) (lf 14295408787)) (node (lf 1107989974220161190) (lf 7895990182247599030312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057755) (lf 1004384090159480844) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 1099005867393450088) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730837) (lf 105564055601216) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222010417) (lf 7084387489496965791790) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8559955859918876213260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 7748569341049868779540) (lf 13355901063)) (node (lf 26940786663461) (lf 8264898028930557345808) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 8043735284817523802176) (lf 5436465225) (lf 5436465225)) (node (lf 16040714415) (lf 114362027737136) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175837705) (lf 878304191582781456) (lf 8117504234619358806058) (lf 26939175837705)) (node (lf 35737416622097) (lf 756690506821730332) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319253) (lf 1117010363386036310) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710125199416) (lf 945864779774967878) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1761431) (lf 878301994572759086) (lf 8117504244514963456060) (lf 1761431)) (node (lf 94902964506261946789871642) (lf 7822257249148155150376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 891817738975625228) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 891787497707962376) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 116559171977288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221260487163908) (lf 95665028399150) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7047258149) (lf 105015977410596) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 6936777489418304241676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11342585993) (lf 3260771) (lf 108856349163556) (lf 11342585993)) (node (lf 31339370061833) (lf 819734301850910736) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192777) (lf 113257214492744) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 936853737799548978) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674566190327676371080) (lf 1135014318145765392) (lf 936857579513495600) (lf 7674566190327676371080)) (node (lf 12282388627) (lf 9150404801462079504412) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 666607518017028104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 95668451278894) (lf 8560226109981379395658) (lf 1946378251)) (node (lf 68723839311901) (lf 981877083783888936) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 1098983321835044876) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050849) (lf 1044909887320358920) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346525) (lf 113260637323342) (lf 4362346525) (lf 4362346525)) (node (lf 5436416071) (lf 1116988373153480750) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 127556167467044) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 7674755338759085572108) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p35304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6425a4375876e0dd21b7c3b706dd0db61db836c84b3089412c4255844a095212dc22504b512f61ec84bc896f0f6425b4253844a094a1fdc3d507f513fe2c784fe867b0ee419e434187720d02187c229061d0aae11382aa87fb0f541fe43f987aa0fe21fac3d507e90fde1ea83f6883f0f5c20f442187ae108225dc3d909750f361da83cc8a6f163429b45338b1a14ca298c58d0a6114d62c68534a35f0f5c8d745a98b1616a2940c3d5256949c61ec92708bab175494043a1841a0e828f6c3b923d94b2e08292c980b2095a169c25304b217fc16952c780760f7a962c10d25151f6645587d890bf21dc42f47f391561fca961c29f06d94b061088104a57f1a6c44fc3df1036227a95ec10b25154aee10683d0a573084c1e852b78f62227a8eec19523b94ad6030860507f94ace06880cd004d4ac62e3801d04ad4abe1dc86c502ba0d02956c5830ef61662954c37925514aae37d856d0e6912e61ec84b8a553154c94152a783fe0de40c081a8a54b0654950c0c503f521663b98587253612644308863118222e4436885925421662951c1810b0e4a6c24c886110c6230445c87b510b206a4950c1cf09dd4a7e2f3862a9ea71dcc2a98f53253b080443c81a90f7f204c3df5283840e4a0a94dc1850de6126428e5299842205e294bc6fd06dd16762c1859ca52b163c2c58514a52717ec31552918772057419e528f8dae4a3643888a9915622a27a9c5830402154c2cc4f4b816607227a2cf451e9606840d18f409e973d4c0ce8f4a9e8b3d447a2819f1f31465683684c923294a2e01d81311f673ecc1ef44b98d1e12e2944c189015e0702943cdcd09923cb282ad0550992459a942d0370992446225cc12509714a0e2c1877b0b32482c1e452818b8e007412c4371876e0dc293fc1e103d605e293ec1e903ee05e293dd26b24f308240f581c4a4ef046c25d5275a4de49ce02a8258a4e316342c784b4a4df180c2ff8764a4db0a7c1b742f984460be2935c20902f149a61718bd4987f2c9461f837918c9499e1ec811b097149962649164a1471bf41b8501ba1464064260901aa147133c26490a2a4c70f6425c52618bde012c30f806f110e1e76435879ca4bf05741a1525d87aa17e41fc525b844a17ec12a43cf876a084c1ce83cea4b302fc1634373876e0dca92bc3b70dfa0dca92ac18b038d494e10580b302050b561dd82d4a4a30ed410683cca49f177430f524d85a2196632e86590bad492e110808505390f4e3c383d2a493102c2ee83dea48f0884044829c903721ac40d5245821a00e426591e9240f478409847b190d61ec27d9c81d0f6720143d94fad9f5a131c7d947098b86171438447b786f207fc0c283af10da21bc46088b90ff21edc90381a905e204a418e51b78c0a46da921c5e70bf61be222bc58b0912032c22b5241890a1ddc3298798a47f1e1c10d83d0a47b032408143a1874248ee3c083d0a4731dbc1e352378b061ddc242859a836f02cc05781b700b2009a91ac6f90efa1d92919c3d50b22163c1fe521d84324872918c08905351f9615082a30841041e45787e48203041c0f2810094d70b741738a6aa45f032c07f522d8bae1a84326522b824a12f2199c3b1066548a63cd8816a4130eb4904522781221072912c18d031210723f0c8c10fc1488e2c1859b034e4886437921f91721eda37cc6f90dee175a90ec0c90209486e84090b504c63de212bc22504ad4866048841ea36f08948db5217876a0f4a90ac1d701d5484e0c1851ea423194c16e866ea3a7164406a91d2a41f0244210520d8b06081c904859b2417203c43ac87710e9482610383caa40f1bcc0c2836283971aa439a41c9839207840e5520589a6042c09942318bbe08c2901c5f3009e0faa900c26323ff08bc8fec06d23f71f243cdc8b10f3547e6025806ea3ef09f411751f58f1a20528f9c277045d47c62df85b907f147be0cd81328467087411951ed8d9e05a41a051eb8996043409951e98bc608ca8f3c20103be16643e088c110d9479633a810d094d478e09991e18f9a1ebe44587aea3bf1c2c32486970ce6175a8eec6fb0a65476e31291d98dc6475e3748764a3ab0f5c323809b083d045e08b811503f5474e32f8456a3a30eec169519f8b22197c22d41b7836206dc05781fb022a089405b8027036206dc8cf51cf82ba05e28e6c59108ad472e3eb882590d62092418c7490cde22fc460888c903f22bc418478d8f1a207a8e4c81f115e220a3edc8af0fb520ce410883290a3057c0fd47958f2a21428e3c001110b17bc1f447918f2222123f5c7950fd520863c888208fab1f5445887e68fd322c43ea42cf87760b3a3eec7d511621f723e9c8af0fa51f7e3f488a30fbd471607791c390e61e9e44a87a6a383058c0b38026a37f05940b08026a37b056c0ac802687a30ed41e851bb8df6063429951b9817e0b7c07651b780c209628dac7f9118222d21e4c3ad079146ce32984790eee1614102859b0f3321cc3cc88930cd946c60f181eb038d44e62188429227146be0c4818d084146b6112801d0b8e096a8d5c1e503da071a117c21d045d46a68d189d511c60b8c4b351a3a346260416f88f8a34f0b841758a68955731f455591a5993e11ec5524aab88e611dc22f8aaa98fb11d423c846318f9468e17082eb11ad468602c919f80ba07ea8cec2e105d629e28cdc207078d) (ReplayFast.packedGroup 6 0xb549cec1f306854d561c49354a7370a7c952c0d525494e6611a860905254e5e93692aca72b07b40825393831a159c0e352e3840e4b8a9c8c0c502054e3e42d88709edf3eac7b182651edd4e36431886ea71720bc28f5389879206ac9c3c7bd101d4cde99b83dea48719440609242a5f71dfc97d5355a6aa0a7c1e881e103ca4d429c2c75726154e0e992885710da16729c0c29f24ad1fae3f58792a69f06049a7537f830e0624013534f86fa4d3a91dc21724751f063d387c0a6fb218c41e537b911a19b29bcc61900ce4a8a9bbc18b24ad4dd63b7837b26213f6e7ed84271fad4dce3638764a6e3103c32a843a8d131a243b2536f8caa0b129b6c7910f914dae3a782d4a6a7062c9a95369886210a48845367817e194c9215365853e4c2c0f69256a6c706041bc81aaa6c30dfc3b783c8a6bf20ac206535d83fa4d5c990c37d26414d6e3d388730b2d4d6605f82df01d54d5e2ac876d0b354d5614f874b0e9e0dcc0f6930aa4830b8c9205353853e4d46985875706e54d3e378836490a3163c428534d87924d2e3899349913a20229a3c82d10e54d160a08137004d4d0e1448f48a683216c27846718172075c33853098ef24c2299fc1d726214cf60d5933ba43e21bc2cb5339845e4cde3e8881ca66b1f843d1533380fe084498f933183e605e2997c6f3081e147a03dc07b01620402996d1bf06854cae061843ca6531c1c29b5327816202b4013532587c61af4991c15709e14c860c08559040221bc90f80a703554c7e03f931d842203f298dc48505d64b8a98cc15d06814c5e060843d080a19ba98ac2df017e4c42989c043016d4c461e492eb01d54c3e32982e126114c36064930b853e4742984d2f1260f4b5433653058e2622f63df88bca60706143798364a4a70324929530180aa095a97fd2750b35485690a81aaa5fb17ec12b52fb841e15c42d452f9831a14d297bc65108754bd630283faa5a74b4c336467186ca0a5c8e8466b8ce21cec33552f38402166a978c1ff25d94b9e97392ef901e21d42ce52ed8ef20f22975c7a9101d4ba606491d0a5cf1dec1e452e5a44206aa971c77b07924b86905859aa5bf224c33752dd885e3f6a96dc1ab2442166a96cc6fb0a694b5e32883e308794b564088898a5a74ad42ce52d182da07ea967c3e308194b360298080a587060c37784990a394ad643a8896a47348e407652a58cbe4742951c0ed247219ba94dc795103149d6389926d913a21ba930d1c301d9086e1da821aa4bf203c43a9296a4b3033c0fd420d841a485a029c05100a607ea926c213242d49260948178a38b12148e29236a48b077c440524381d619b491cc7ab113148c62f092bea45b1db42ac92ac8fff1ffc43c51df8c96477a0dbc043036d488e2a392a28f6f15043db52138bd648b28f3c58323cd46ce29e91b285a7089416948598d722162906c3b924bd48161dd924ca403101493051f3844a49d28f4c201244546e601792008b331dcc2cc519b875a4832535c3b7258523262c692a4918f161494d48c580624922461c3b324b123061dd926c917f0ba453548b9844a490a45bc3ad247122c610e9244915f18dc91847e587ae1f92455c5852425228e01c91e8912b178c1194231843a08c243bc03b2409072e3be81ca90d7177c8f942f584460bd2115c21d04550f2e1d683ca858b0ecc162429d84420a7214dc2210535219e10191b88b37160c2cd433587620cd2120c21f048108f610f823c847f087c11f42c787660b1a161c3b305850cde1d8833686630ec41984361875e0d82116c21d04590bee11182fa85ef088c17b4813875a466a1e3c3ad078d0f161d683c48a3f161428f443b8b1210ea408c81310211ffe40987fe8f57204c3d541df90ee077a3dec8770f79210e43b8842905f21dc43347a990ee1ea2402c877105d200e40288028fa320143e8479f900a1e7a3f7c8050fdd002e435800a909321ac424485390d6214a449c8951125210644a8840905b2254416485b9156216a415c8ab1055227645c88b690c722e44314839917220e23fdc8b90ff521f6460887c8f2f23043cb48619182218242bc8c110ad20ee460883a8ff323043fc47f191821fc2445c88b1139200644588008fef222c3fb46f591461bd2423c8a3108d20d645188348fc7228c3f147a191461e82422c8b110891fd645887f48f8b22bc3e2478b915e1e2a426c8af10991d2646387489167230c3a4488191921d2243fc8c50e9121f645f87488deb22cc37a45b790fe16da43dc87d0b6d1f1643d85b68f8722042db41df8f8a077a3e0c7c303bd1e5e3e081de80171e5c00547938f26002a3c7c78f00151e2e3c5800a86cf0ebc1b3435f875e0d7a1b1c3af06c50d961d783648a3b161428e44ed8b0e13b2277c58709dd13ce2c384f289e3161c27844398b1210e221ec58908794ab62c185988b2b160c2ca45978b06165a8eec58d23b94a5e10392ac87a70edc94b421b84360f4a939c22524e5428e1db90a2a4ef0f6493b5237840a48da904c77b2411491e31b9246a44b0f5c912522787ae489a915c68f2455483e1eb920ea3e3015c8f8521987ae48628ddc56d23750b461dd82d085af0eec16b445b8b22116a297c58d0a5d108e1eb8422883b0f5c20e441b87ae106a22ac59108a9114e2c8845288b3164422c433f87720cfa1a1c3b906850d161dc8344896b)) (q (ReplayFast.packedGroup 6 0xc547088e151c1a09ec089867d05f60be41ab83491c1250f470c94790a6e51ee0a18576a8f310fc8ea5477a89e362c4629452a8eb4cdc11954679b9e177ca278d8b007a08cc3e3878d28b6137408d859f28ce51c470e852124ee12dc2e584eb09ea106c70c843528e717bc1f25467a89e362c200840b1c32341ca1c85c528cd51c6a278d8b085235140de857f0e6651be396831aa8ab10a46a2544fa8aa513c2698e32a8db1484907544fa8aa513c2678e28a89f17aca27546788023864a31c4f528c3015c1fd544f9c22513c3e4879128aa12fc0948dcf0bca1324712868328b60c6439894670d6638bc369827b287a386427a926300320fec2f683db0c3d5156a318dcf0072481ca27cdcf007217941195445a40e08ca177d4611c2a0acc6a294611c2a0e8ca36944f1c5e373c7058277074a177ca22803904661f2c3f187cd11161f3c40d84291c3a18f405382ef0c9a17ac719945509a61a6c30a83dea8db513c7178dcf1c1609dc1da828d15a15186a22812906ee0c64a2d8e251b9e513c71785df288a00e411987cf09925182a22d4451b1551963e6888b0d2d51166e7944f1c5e0edc1da8e1104f6519418b83151c2a3834a368b5b06ae05d470482b1288951b6a27828ca8cb373ca278e2f1c2209ec3a9875f076a38cc37586d5051a2dd2a2ec1f503ce05e2a27cdcf0bca373ca27803904661f3c3e6880128ba38cca32946128da51bc1c283a51c2951bea378e1503421cb4714546f8e62157471454618f625182a32c70b28ca51b6a27945d28ce38caa35c6e728d31a0c3595467897e17a437386b30d06132471254659b9e513c01c82330f9e1ec4a318130a8ab19dca2a8e0ca8c35184a31c10d02163894a2d8e0ca8bb373ca27803904661f3c3d8945d1c1a042c26994619b9e517e01c8130a8bb373ca27945b11623892a2dc3b70772515e092868f061d51561db83b90ce619d418781251c49513e6c5945b289e0c5c7198dcf0bc6384411987cd0fee5154705827306a551167058e1105165112a2ad44f062e38cca2a86951c22373c1da83a51c1609cca1d8b76a8ab3844a2a84e31c520acc2188d44a8ab0ee41da8c0d069650ec5b6544f9b9e0edc1dc8e15289e383418a81191c660c3c2f1867328b2516c11987cd11165154a2b869aa8b700f46e75459876e0ee408c830f0d1e389418a84c71c65515e3868e29076e0ed434a84e318620df40a18b06a8ab0edc1dc8119061e1a3c71286731b9e0c5471985e3098e1a72a29c1751a0d513e1db83bb289e0ac431f8d450556026c2148e1ca8a3373c11582731c21513e70a85e71b9e38241ab85e5007a08cc3e387cd0fb6200492383811c3a1c2ca26c63d0c99512633b810b2892512e17c87ed0f6204c2a24c34b288f04c495b869aa88b35140fc81e7076a341c07e80df04fe295aa21c59f0afd1e863d087caa86350c411751e1826247841185441807250fe09891e1045d50f620085ef249d50ee0ba828aa87313d4933543789ea50d62fc83faa86708cca18c69b11161f32a17c68324ed50b61dc83bb2857015412953c58ca64f12a14c3af0de221f2a13c77904060bac98844b18b8a0fe42585425844e089416844b1896213fa1b3c9ad13f21bcc0c283668d131a3434454238de21c4aa10c59f0919507e18381270d060c7a9d3c02725664e9a8d9c2e32365507605381fd0355506e8e882d50546091c2eb54198d721b5aa0bc65309060b8c337485d8c7e193239dc0c110ba215c420886d087a1ceca00541584260f32a09c02f04f2178ca08c06f23f608baa07c1970e0e14ca936c76d24d9503606280c7004d502e0c4818725d701e403a802682ff4bac1e540a3814605fc0d554098302501e3788362a4af0e5492b54058a7a103c230917ca8071deca00c205090216729ffc6bd02ae0cd29f8c21727e14ff62ac81aaa7f7158498253f9880644129fbc8930e914f9e10b93e6a7eb09e484253f38bca0f7a9f8c785242d4c161be9304a7df4fbc9f8909104ea43d29f8c28304fa41ea9f7cf731f2209dc7ad53eda7ba009a9f5d1bf004e0bfc1a04b1d88fe119c58e53e988da2c5a972d2e525594f9e1cc83cca7cb18545d353e38c2a2ec29f0c16909fd4f7e35c86d8a7bb048c08f81faa7b7116c24553d9829e07029ebc74f242d4f561ce923aa7a7062c1c781c0a69b1dbc3778549269932fe1db818b03f532060c58372955f2abc65f8ca508e2320265fc46b090632fa557cac5155e11a455353d18cbe035422c53b782ae4eda9bdc7fb10114dde1cb9376a4ab15c410792548c5f21f49bd462d8c5a16e4317521583fa1ea43de9214a79f470c075538183164e023f2c65f254a035416a87e5048a091c1fd845aa4871ddc10292428293034412682d4827704ec0a480268f831f0407553cd891e4eee32f93ba868b0b3c0f98344a7970ac495253c9891e16a29e3c6ef0e254f16171866ca787058419e53c1908221ca936d2ad24da1c4297fc76d25fd4efe95982d4a77b0f641eb8530a777035416a53b9831607129dbc6bd06654d069a0883ea76b055c35e9244a76706440fd53b180ca03b29d7c74b0e9e14d49d6c1ed23994eae45e81aaa7531ef43fe530583021bc498281aaa74f0a848e853a5875e1fe43cb836302a20bc41a0451d830614729d1c1ed0a694e8612182d1059e1d6c9ce539f8486) (ReplayFast.packedGroup 6 0xaac33b8d0b04661f1c3c687c50c6e513aa3ac05504b616e42e185c50c9a0e94900c323238e0c6a71dce3b11410e0e177813f24020e0a93bc10d026148066e783b9077600f4200840b1dda34642f5942d00aa0974729825b1d3208bc2e287cd10024804359948302ea3692900c75903de135c27085331dc610c42138d5f1a0e3b4a1c1c2ef027e0e0c25f8eb9807a51d21c1c2ef027e10441c14e79911238ee3e8822c8823097413d827d285a34521f5c5eb293d0e0e177813f1b9e00f411787cf0f9a206c40083df07d63bb4a3e8e3b2402369418a8317082239e475c8ee306ae15742ad8382a40317ac26484cf1dba3b8c34192bc87d70bbc09f803d045e1f3c40d83df07d604a426484cf05de0ee41dd949b0b72170c32683a506460c64396945b1e3d0fae177813f007a08bc3e7881b07be1e743e3878d03ce07bc1dc83bb076a47e41f58cfd1b9201542f58d9504b6367c2e1864d0e5e1cb46d181c51b7a0efc2ae8b0487d705d41f551c7876e0ee4664c119061d0fae69b84111a5a109c14a944e827f373c6ff8de10802480409f83eb104e1e343cf8815293236146ed81751a0600c48e343eba40237fc09f83eb1b9e37842008cc91b0a00eca4c881d0f661e7ca4e8df9099e524ca4892771c05528e17582e3179952466fc8d85076e0ee41dd85eb2946096c2e185c50c9a1cbc6ef81a1292204caa51c25d1b9e378402a91f91a0552769008dff027e527470194a18bd61cb4a4fc6b30b961932a4eccc91b0a48046ff813f07d6373c6f084d324ed524e1dc83bb04aa1714a494cc9a40237fc09f83eb1b9e37846648df91bb6104470186d5287a0974142942d1a05332609f8dcf1bc2332470184cd24ef376c1dc83b50daa50f46328c25868e3092664ccc91b9e378420092771bb620743cf81751a06471e14291f89993373c6f084011991221e18b8e0287d7373c6f08dff0802220c443878d103652646c283eb1bf249dc70184cd07be00dc8e384271a8210d46f394598c7a486293bcdcf1bc20ee41dd91ad044a17ac66483df0982109c2188df31bce3504341811b0c7a024402185d7004e011ca2c4cc99b9e37841dc83bb000200dc0188d411a06015412d9459084e379a1f5cdcf1bc237fc2008887103652646c2888307d6380c208c5eb29390fae3c68dcf1bc210042f7875903de0ee41dd8411118a0f7c6818001006e471c02a83eb1a82096c6ed84eb0b8a516436a92671bce14dc2078cc888231e342638df328b6376411186770f8a373c6f083b90776527c12d85c524ce49dc275852107ca10446f3549f8c62011c00b83e9086a104420f8de6a93b0ee41dd872d0d661714a4dc25504b6015414a549980760f7ca4bc4c909a6133c6f98e031bf25256341948f8bd64af639686b2827f373c6f084010bde0ee41dd84bf257a0974a478d0300aa096c6ed85b90b86525444188870f1a206c1ef8001006e3504a2c8de7084e37e409f803b1b0904fe1dc83bb00aa096c2e291ad044a0edc020813f004e0c3c6ec8223011e374c31b87c50cee139c7015495a87a1b5470186b10c99524e1db83b925165246084810b061e376295ec4bf1c2237640a592bd1b09523e2f7804b080212fc46288150f1a0fa421a88170f2220743cf803100da187406c8471091e37b2900c6d31b9e37846ff87530ebe376c37585eb0d56523c6818031050a4802a47c3b90776523602a825b2917170c32654898806504aa43c4d3257951de01e9477045d521669b86d51a29520e385872f0e5a3ae477181a1077e0e12a40c03904f25042a3fc0df00d951f61588e2f1abe10a4769547b8d06046c26f9262a8ef1f243c8943ca8e34cdc1174e11876e0ee41dd825304aa00647085467811e0aaaa2cc5c30bda486421a83e8a8ab03e4a29c59f0929514601c8e0aa89f373c1dc83bb04a60954a168047002e170c68c8d1f083e100421a8884a3c3373c1dc83bb0bda17bc12d80551a3138ce40e879f00dd3876202802f1c3938be1db83bb1c53191c04d82aa9c4b207470fc7d10461387602594109c3300bc1184e158b86107a708c5c5061d38368fd806e9c17042c8f04e0990a61f3a6e7c3b90776362e302806104b5351601c91e09a0f18f490744dd802e02da177c4dd1c52513c6c582ef0862109c6a28e1d008602447058d07016e06ec7048e149a0f373c26e8e29084e38742188d450c7a10b470f8e0b007a51443e7879d243210fc70c80d901f2341c201804b04ea01b226ec4dd1c3e0bbc2178d45056638547058e09877e384234bd38703511376a278d8b1b9e179401e82330f9e206c26e8e190d2e38cc1ef46979c1238bca278d8b09ba167ca2c8697289e362c7048e2f09ba138c2cf8e2528b23832719c40328a538960fa875f1c4a13fc26385150dce38ca706d44f1b16138c93b94710a42387234bd44f1b16138c3ac875f0d2e1a44a388e1d0a4251ea34bc1f50ebe1a0c37384ff0a291376a278d8b1c1a13746e7803d0bca08cc3e6888b0b3e50e427a86730d06145471986d302861a5c385857e9c1b3824717875903de515492e843f1c3a14dc70654558b3e1d640f7801728aa14dc21f848aa8ab383470e843f08393836a278d8b09c6167c2bb81bd28a93826a278d8b05de373c3ac81ef0bbe519c71284e30b3e00f411987c70f9e1f24083881b0f2251dc2638e33062e))) (q (q (ReplayFast.packedGroup 6 0x389267cc10919f134a6a2d84d31b4a49dc6944da589a6516c6d286730d361b4c73a92771e45369626983b70772369273ac07f0c5938be0dd81f51cea367c01e945b1d623aa408684c91c5e3ad42f48685062608bc74b87cf0f6204cc0d08ead1d971cb437384e10d6538be717822e9d33179c3124e75827e097c7274e719cc638be265810d240d3896130943e9b7b012403441bb83ea06ea176c2b9077e0bb20ddc13f007a06ec45087d1045e36de12f82611c9d06ee0ba81ba9b6304fc1dd83b5077e0ae40a58bcc9a6f0edc1dd9466837700f418891c70b7a19cc2e2831528b636c41178d370f9a1fdc0dd8db71b7a131c7618353077e398a6dec03d1b6208bc3e687f71d9e0d4c1df8e709b6f04fc11a869b1e7634b614586288377471c33982f1037634b434d4db1827e09841318d149a6f1b4c18891c70b7a19cc2e2831528b634dc09f8235076e3c8c79d8ecb0522131c34e8db102960dec5af4d37827e08d469b4db1876a052c5b64d37851618aa696d45b05e206ec2638ea883eb516c09f8265007a07d418a91c70ce608c43e787cd0f3a222c0ba8d2d0092102c0374d2d9a5234dca428cfd898e1a6a401c6d50d3507d601e813f04ca1824a2d8235076e0ee44018db71a7634b426384c11b9236f4342830f0022006411887c90f2207d467e8e2f027e17c430e94551b6219946ca41f583ea079c03281789a5b00f409f82651a5a33f471288c49a5b00f409f82650c1208d41db83b9007e34b46e48685061e006411887cf10360f7c717c4071cea36c2696d45b1b6e19d401e813f04ca08c43e6888b0d361b546cf4803807a04fc132945b076e0ee411887cf0f9a1ec4445880309a649dc0988ea902121b5418786730d35200e01e813f04ca08c43e787b128b6200c6968d6c9b4b38bc1874803807a04fc13282310f9e1ec4a2d8da51006004400c8ea91c5e133c78f8e991a52012420594809d331f243c8813f0be23a6430e94551e1a19947314e998c1204fc11a84071e1a39d607c828d010138be08481309b4b1f3c3d88d2d821a13240984d23876e0eec31f94669a3f199430e4d199a9638bc6b24d118bde1872177c68324c506ee75a83151ce904fe17783b9077604fc92d82890376344401e80311a0534466888e111c0534462f283b90776496c12e822f0f9e1e741dc83bb0bf6096c023925b04ba373c688806f080634cc7764d1187720eec2fd925b051234cc69b4cf9821a200e1db83b928b60c3c3428f288e630c6418f85e90e6251aa1c0c10b021a3764a2d8df283770ee41dd85fb04b6005c023800d24b609741448dcf037617841c08de11a063614201803109a647e491483de8703178401e822f0f9e1e743d8838101b201a467e84d30262042c0868d1128b634a21c0c5e1007a08bc3e7881b0f3a1ec41c08cfd09a633e468c83de870301bc7748403016e36940cd84d3026906ee1c083b9077617ec12d8017008e003492d825d0512373c69181bb099a37e469694891dc506ee2f08cf90062347c1ef8edd103a03643e88803037608bc6ea80df1a8106ee05b819b037608bc6ef8dd51bf20efc38683849a3f1a4c3ac875308063b8c21884271abe3a647694cf98d261d643a98d2d0862109c67c8d1f1d3318f42f3864d05661cd2691c5e107720eec2fd825b002e011c006925b04ba0a246e791ad044a07e40f38e991a4606f405b80d9020a513c681803d045e1f3444584e30b3e15fc8ef85e70da61892a27c0311dba100c6f08f2f845e1f3c3ce80689dbb00c476e4d238bc2348c6f08dd51a063504018840301be3b761ef922900d9348e0fc81e701fa178401e822f0f9e1e7440d83df1dd2346668c83ff28a6348a74cc5e10d2612fc2638e991e5e06fca3a803d045e1f3c3ce8edd289e34a2a3ec2b50c7e0aaa76ec31b28b635b47318edd01be100c0364ee99dd201baa3acdf3289f516c18d4f2f8d263cbc6f98d4128b60c6c21492011bcd3cbe2f08693007a08bc3e7879d1e5e504c6948cf928b610a418d8d1f2403179c399944c9e5f07e40f380fd0ec63ba468c8d2907fe348c2cf94210aee148422d4ee980d2100c72980df1abd3a6626384bf0d2607e40f381bd016e04142cf857f074a0c6ca2d8df31a52522476e438187720eec2fd825b002e011c006925b04ba0a246e78ddb1a2a3a642f2803d080608bc3e7879d103601b41c083df01b202dc7088eb509a613346cf81bd1d5938462fd8d338bd2342e37386248707135c93143819d32393c6ab804b28fd04fe09f85dd0bca37fa09fc2ef027e0e0c758838104ba09e4a168d32870300f46e78ee9045e1f3c3ce83811a661046025840300dd0e0601e822f0f9a200475883b907760154736825b0b72170c2e2864d0e160e947659201077e1cb41c083851e5e06840d18dc31af20c541588e8d06ae39221c1c2ef027e1d4c3af83830da61bac2f586ab0822373c1dc83bb28ee38440328d0b0bda0a5412a4e119b9e0ee41dd948d1a31342e01e822f28ee1f2468c87910816493a1c1c2ef027e0e0c01e8d0b045e1f3c3e4879d0f223844205803d1b9e0ee41dd944f0bda17bc12d8e99008e504aa27c40b249e1b548fc8e989c2304fc685869307720eeca3a8e10a3c30e943264e118d26373c68c948528ed342e01e821d076e0ee41dd825d04fa094c12a942d1c22478400b85c31a22) (ReplayFast.packedGroup 6 0xbec17c835706fa0de4722808317ad1ee62f2803d1b3239dc11987cf0f621ee40d084e11d111ee625f8133021a135c74247318a960bca1d5c08f001612fc0dd82b31aa61ee469d43818eea0f1c0fa86d88533178c33b822f05f208f608387c6809b01343e3822f0b5e16ac17c87d5047901363e981070701002e398808f056634ec0dd8d5300160abc6a5400b821633b42f2803d1002355c09f821f076e0eac1dc83bb076a0c9c1308c09176e3034117835b05720afc14c83a3074a1f3c0058afb184e01340ff93610f2e201a400c10b0bca00f426484cf09a635b46b98d7f0d06355c09f832704c208bc3e387d3020e207c17c82f50b6a16cc11e82410532011c0278d5f09ea0fdc25a84350a2e148420a8d648fcf0e9435947c383fe4e223dcc10b0bca00f4a22478b91521ee2179c11305e5129e2f2803d04650bce33e84a6847704fc117825f1ca108e61ab8d4b02160ee41dd83b503420df41bc8d730e5a304c5eb82f3010704fc10f83b7077608ec11c87c30f1618c404182aa8e6306ec18c4519864e0d421a7c7750db20f2c0fac8111159023e0dd808f1bb5043e3ba83ca811f3504087808f03ea37cc26484c7110e36120fac08f097e376409f8327046a0ee41dd81f51b0a133c6fc87311bfe0ab440041f5827e08d41dc83bb055a374c6ea8267057205d41458b34811f14646ec813f064e0edc1dc83b51bbe0c641a78df307b2046c04781f51ba5023e021813f046a0ee41da8227011e009c6ea8267077e2d2c03b828a869f04fc193867d02260be43f387f51baa099c1df834e900309bc6e98dd5051a0ae459a45198da612fc28c94971b0914666ec851905660c6a28ccd231ba604fc19383b707720ed418b8ddf03eb37541ab83bf1809043e6ec813f064e35043ac81ef021e16bc2f08e030222361445188011be6139c0898df90a660be468387ed1bce214c28c84a68223042c01d944a821f37640fa8d85027e0c9c6a08cef1b4a000c0038111021e044c6f98d031bda378426c83ab07720eec1da8bb7181a2a0405f82df04061f02681c13f02ea340c13684091c660f7a6d2cd85027e0c9c6a08da51b7a04fc193867705f21fb40838853113636c42168425094e37e46f38df30a42341a6d2cd85027e0c9c6a083b707720eec1da8ded1bc236946f9867d05f2041c44d814b176e2a046068c09100202fc16f82031c064dd434e4de1827e08d41dc80f91baa0a2c133814b169d36f670184e510030edc1dc83b5100136c628b869d0e1615246fc81bd09c615f26d2c13f064e0edc1dc83bb076a228c701867705f2041c44d869d09b22edc5408c0d181202fc16f8d9f84064dd2451c3b707720ed426f8801981a302418b81431bbe0de457d41f583ea35021c2c5f928c50e0611e85b305f107d609482b3063106eea2d81bb1a8237cc0fa8e03062a0c4c6c28ddb1bbe13246918dd30702375409f83b707760ed415c83bf177e2f34574837d0d622f5a1c0cddf1a46374c0f381ef038a376c09f83bb076a375415c83bf09c22f320fac1bb1a8207d46918dd283eb06eca2d8df30cea07d46a084c70702471c6c283b707720c3c084801900760e146838517094e16de42a87b302610e166f984c70cea0e1434d86d30d3a04fc10f875903de379c29b8637100216dc2f685f11d3237fa400cde70e1600ec3d787950266129c0cd854d1bf215ec2cf84251bd90e162638675027e087c44d888b0fb6213425284a709d6145c400920f1bce0e144574801827e087c31885c30b6e0fec2f98de08703516c6f984c70cea172c69b8dd30702228c34e889b109a129c28b920f1bce022431b88009147516c6f984c70b9634dc6e983070ba204fc1db83bb1baa0acc15c8ddf0e1a37e445180891bce341c6cf837b06fe2f042b58ae69b3f0edc1dd83b5177e2f341be856b15d1228e09f82b90452087c1db83bb076a228c5df837d15d206f405780b51b0a009c01d8133008e1e2c3d648a3877e376a1c0d45b070236141888ddb1bbe172c69b8dd31be6131c6d88dd490031f6c69b8dd3027e0a6c1c2c2b91ba90bb63e9823e83eb17840dd945b076e0ee47018685061e0c540848df31b0a132401d85dd0bb216bc09f821f076e0ee4342830f00320c4c6ef8dff1a82348c6e981f50f5a213425284a709d6145c6838de701121e2c02794351bc107d609981a11d9637e20ddc5e528b604fc0fa81bb007a0bb41c28d6d1a7604342648e251aad0e161c28801114533e612f8e6c9147516c79184c9021a00f409f8e251d6120066cf86d311462004a2d8da519f1228e01e945b076e0ee426988a3045e1f3c3e687b111161a6c339830f021247bc69448a3807a04fc10f825f1ce2228a6d2c4c90dce3ca26cfd45b1b3e12fc26484cf09a63ca478f85e90d0a4af26cfcda51b3d36de1d183229b4b1a4c3f14d9f900233e601e8cf9287d34a6008801f016d20066db813e870b370c6cf82b3064604fc130803d045e1f3440083b707721a141878011003e1b9c6d18d95077e17a405b81e703de066c0e2838509c21c2c35942ed837638bc6948d3b05da1f8e159832285db04fc13080d9007a0c4c1178da30f961f8c6ca82ed1a463642694c13f1c5e098406c803d03ea516c11787cf0f9a1ec43ce888b1b7a34a46d284bf0992133c7918f291e3e17a434286e72579369667c813f007a)) (q (ReplayFast.packedGroup 6 0x139c6808da31a923424017821d0ea2163c0f4858d0b2213947099217052a2db45c88b89171e08bc18b849d0f8e395c3e283bf0c62104c7748e5c9a8b183c71384c91b82342413e8e7b1a89183e3078ed31ced183e2c7858d07b248ac3078de709a63704684827d005e382a6f3c6091bce34026d1c60909ce3524680858b0b1e16342c884bf1b46389c71692810982383c7734e2d8c12340425f8da31c4e139c6a4858b0b1a13047078e2c9cf704340858e9d1c4e1a3c3074e578b1e164473d4de584fa177c6a280072901370643b8de51db637042e1858d0b22395c07c8d49083610a476b4e5790ee379476d858b0b2212326f2c8771bca21dc72b866508ba34742ef8277045a1f243c88d270c3904b63e787b102593a762c7858d0212043425e8e269b8f19d408685dd00761324a234dc19b8e37046a48e85885235cc76b4dc19b8e162c2c68591244e3b5c2128e251db51a6e265869a90032e9c2338b8a8c23177c13b88011a3d183e2c785911b8118362d585b30c1a4afc1ef860f267118362d585b30c1a1844a184e7b9d7a4a0470b4e0f837a15da6e0ce7b2502383a68ecdc11d0a3472713c58f0b22389c9408ee09a3b3a7468e8609062a340274ec6091d3a34040a58d7c9d3b3704742c12924f9386e13d822e9b8334746f985ef10ee3b840ba8e8509923a7408685ab02621ebc3e6881907be18441178dc09a3b34747428e1b1d3b00e46e04e1b9a3a3a140fb875d068217bc2f885ed0ea2182493e88771c3639ec939825d1b82382c25f92950dd636642648ee09a3b07dc3ae83410be217bc70985ab0bda18246e0827b02ea3424017822f0f9e1e7468e8e1b081601bc023829504b134762c7859107e934262c785911a3a4a046844e138b1e164474e92811c2535262c785911a9139e601e94709b83163c2c88eb49b2f1e7c413461f9cf2187a6c9c04928213406273869d1a7e36246808d930bbe340401e8dc1103a1f444358d969b8316346838daf07be109c25f8da51b81364e2738d3f0d3a362401e8dcd1dc616346838daf0bbe163c6c983df084e12fc2638dc11b7635966b283d924560c826c9c58d1a0e36bc2ef821d1d0a20546c987c49a3f177c13b8d1e9b2718dc1588d929dd316342c8809108453b8e2c7858d0cea19dc6cecdbb1b0a367276ec20523893b4e26b8d9889b7136c6cc4e918cea1a6a738c0492371340668084011b51139e6b98e711d22138c2738d7c9d9f00d44354ecb89163bda763cc3305c62efa761c5f1009209c411f4d27881610042038edb10ee349a75ac5f10bde37466e892811bc93aa626388c49d2f081c3bd925f07953a462148dae9a03163c2c8840b07ee015c6804e858b1e16442f885ef1b1e4a046d44e778b1e164471b92811de135f63a8875d1af939d671692811dcd39c621484311e01391613d82309c6716342c8922690ff1b5c454887e9c4b03e42464df9a51a1b726f3c4d91b45371e02b92329afb1bac94a48778b1e16446af469d90ee1a746b98f0709c2109c79948778d3a38cc79984e31c4a35f479f8dc71c663ccc34e8d731e0e162c2c68591084a3c64a108df90e1602cc2bd469d8b1e16346f38f2707b248ac6d192711b323a446e386731e7e39142c5858d09a615d42bb870b0336178434e92b710ed379e7128d7d0b1616347388f3f0cea38cc79985750aee1c2c0cd81bd0bc2131c6e3803b1bce04d2738cda51c8b38cc7994da58b1616346d24e339ae6109c78344e78e5a162c2c684e70ae938be2c581e903e216342bb8d65038138966b984291e0d38662e584bc9c0722a436e4df9897e1354793803b0bc2043433a8dec9be7163c2c68d849bdb04c46f3d2b70d3937860a781c49bbf0d041a183010496175a6ecc0c326dd374e2cd8dbda56a19ba6d8d2df101936ae15c823e9b4b1cb42ba4da38b1e16346c84d998d0649c26c8c11b096d36161ec922a9a93358c9408d489ae716342c88d6d8c7a106a6b2c58b0b1a1ccc2ba4d5f80ae0fda6aec76d0e2d355e2b0847d014e07f43b5837f05d64cfc9c44d4b8e0e065c1b94d3ba6d23f6a691c2250519346603092f49a07160c2a886950b324a3436c4c138722428a58ecb1d27d22c3a1c1d3dd0705214e027823e8fdb214c3f64c05833a47aa451c6fb0a5d221e31e841e8c8f191c2104801a6da08ba3f4c59f09151f562ba818d0afd1ee60c685368e6309f470c43e98bde101402583e887571fa43c742f78d9e4f8211ec017083d08ee1cb925484730a940c9836c8267044c17d823d046500260048d528107097c117400980120c5c6ae4009807a179411987c70fb6041c04180091a961f4c09f8d57064e098409982f90b6619cc33e82411ada013ca1c8d5e8267089c09f8007022609046b685ed0be20f643418d790bd218fc2eb4009827e0d5c00483271aad002617b82f50b6a002414e408389be139c6b68d730cfa044c21382fb06ae3462005c08f0376002c25f803d0bca0eac19080831aa634ec6ae810b04661f1c3e787d1020e1ec409981a1047235cc17d84db0cfa35b2041c7b90bca00f425f80831b4608ec08587c70f9e21343d88133097e135c2708ec30e623b1a041c03d0bca08cc3e787b10f8e1f6c3e887b90106348c6c88357248e36ac3ac81ef09ae13842998d0681071ac408384bf07760ed408581330342138426b8f1f0cfa) (q (ReplayFast.packedGroup 6 0x1982a70c475262d537e0c5838f29bb0bf41b854db844a08a419f54d9a8521bc41be94d7916a1c42431c86311655356821859f207d534e2fa8624a3fb00bc8fe87309caf196c72b54d18ed21a5436c536382ae4d8aa67c18b182553361228062a9971854a4454c984520f6434785d6a98f0c041a046918d7a055c3ab875b10b61fcc34854c586024c6239cc40321311b7e1138225261d1a4627793b7092e0bc434846db8dbe1ce436d54c38d721b728c8d19104fe4fbaa5ec76d2979530634a8710a97f080452554bd8aaa1652a5dd22b26fa48daa5cc53703d613fa9a0c0c302ae4d0245ec8bd035145562079154a96f11842398c46a96b1bc41b05397a72e508a9a0c3e30d7a4d02a59d141080244b2a57d4af2963427c12f90cca5974c0496554af84ee09ac83a4283850609a413a9076a5f315b497c54ad8ee6167299dd33b034d52ae17e91ec9abb4e5c6ae54a982ae13baa53c065051d4a7694e859aa94b4884956549f8ee62eb2a4ec30f063d526e80686d5201d4c5e30a9316a9333d24205900ca92f199c98886dea8cf11fca3347d78fae214a9a0d3410879524e771909ea92315641bf920aa91b15cc39a480588d21dc430a8667100a4b3aa44c349265d5216121828ca1b7100486d4fab9f560a0c13b8f628f1f1e6c3c745358a6a14bc0c892629f57427c13a8faaa5c31854103944a90271dec9708812a9070f8ca40c6b909e151fe3bb859ca8ef1ddc2ca53158ee24c52a3ac5650a6951c60ed843ca8d7122c75e54678c2a512aa27cc6d262e303a62cc46918b1512e3bb92f50b39511609081faa87f032c04680911d3a4e0422a54398be60fb2a18c02f0e62101402591fca85f05a41a142ed85da1f1a402c805112d50868e180e690a717cc42947f18fe20cd2a0dc1ff28130dfc45b53c78916040a0e6d3dd097506be0c193ab278d06b60d681cd035d4ff61fc80d1059d4fd69c580610cbe3c329f4ccd318c60d2461153e196e60d245aa53b38502099c83b53a780ba09629b7c21126dd4e4e13f82671ead4e2e0308256a713316c2338c6a900320045c14fb58d76340a7d2cfa508023ed29c0c05f09fa0fea76dcedb20dd4dbe2458104a407144c2454825a6de3d6a3eec7dd047d1f5e3eb882524054dd6222806107f14d7e40587f327fd20fe9af883ea6e313c442b8828a6df100c84546ad8e9e1d6c35686230dd54d1e9a3859c9c070f1c701880aa6d3081c9a6536784024d329b1c3e309e14d661039358a6c307cc07e520ba52e482c40953598ef64bbc40951e78302479a43dc217242d1bd637a887aa6af052c191535382ea0c8a9a6cdf90b394cfe121920ca6733a740648660a65f1aec36e531b80ae497298bc7710d764c5633386dd262322a4448530f81920b3a97ac8731126199a96fc2cb0cc14b5e0f081ed01f94b1e2209218a587015c1fc4ed3841603f230ec2e30c3906de11281b69d5700bc7554e77890639da6e0c76f1b8104ce33e813287073b4c1c152bfa84a4e9a95ec65928354ade1719366a527080c98848038bb6200a004c1bb0011368e29d8da28c1b00f43064d038ed2340a39dc46b0e754a362ee9476a48711c4921528784024ff293ec779261d497e1019314a3e750b48f94f198bea3c6273dc2011cf5389e1028e26a4ab00d41174d49807208ba602c5dd1a9100ce0198c04a46f030c9b8523387264d4a915c185265d48a61019358a40f11a496b51f7840a4c6a8f7c547258516662c18598a12f0a2484b4eed82ca3bb28f5c37d2811478e26c9438a3bf0e549c051c783fe4d828e2c20f272522be10093568443088445748138ef6204a26fc4df285d0f3e3c083cea37716348dd51b9a1c20ae4866519b83c207b40815191a7de09cc1408f66a2eb14842104e1b8bba00f470d50978bd21b9c9494fdb8bea17dc3b2451984c214627d1c6bb06653e7e1c98f3f853e352a79cc59b278210f2799c01f002203ec0dc80b69e5f171c2df86249e53186c30a89509e4f017c1fb44b183d6078c0e141638032058c2584f238c82108a78cc6390bce175a786c5fd07f13c1e02d81fa9def11cc23b847515853bb612483429dd309fc14293f49db71334269906a9d7b3af42048eda9dc7100420390969dc33b8420083ff23213b868bc840722e93b6e205840322e53af675e8fab08023e7a75ec40707fe3e8a75ac40b0806432267cc13f04ca33e2755c2631e5d3a762c880cb03f539ee2a092ac9cef1944060880f101a1ea44218893262e03b272bc6570bad38b62d481e103ca14d43ab91cc9c4f0b8c05f8485279e48da70fc77b2335384e328843c9c1f1a143594e0b8132149c21048c9842223249758de78b1a4eca6e8c785249937062a486ef278e4d3445d81cd2715368e463938d0b2d36660ff93629afb1dcc9ef4d658cee0be26a4c401258d129642684a49a8b00e48f1822e9a13162c2c88e248f8b0434a2046319c3e2222307cb89172611b45ca44e7853e495a10ec4bf0c62366430785df043a162c2c784c91d5609ec2734631897e04a42c7858d09a6133c9438d651e71139e27394768c1f183c2698e068c1f132425f8d991bed104e41287ce843b087420944e78da61452209c58f0b22374210ec413043a18246be44139b82342401785df23ee12fc6e08d090f9e206c462421d8c1e389c6e08d0904fa177c68e86091a8a) (ReplayFast.packedGroup 6 0x31442398c6aaa1b081c973c77b25cd19a63bc8668a93b1d3c3ad92598d561baa8dac7790cd23bb696a92ec9bbf536c6ef41e383c607cc07f4ec7853e062c1c9837297671bc40c088bc950f0e9414f830507a522f645e871294931974352958e8fff122c9294339915e1ffc9a7430ba93a0c8a184d56b0eb6483412594db0e9e4934a9991a906125314ac743098e9e49345248bd706160854ab5815d0eb64c64a6d8639241a092c330953323523bb4a9895a10612024c284919d2b221d8c3b083392b160ad40678313062207ec28781952b3612e42be86950ab64652184c7630ec20c24013819324b12926ab5875b241a092ca99874f249a4674ab691a926320bc4a6d830b298a541cac78a8706722fd45d98a4923d615848da430baa661d3c9268abb2a1a081431c956b0eb64834125866126320bc4a6d830b233a1dcc8d495910c9e5314ac785d71e322f5c2f5847b2afe2f3c24a859d28ce21b43fc959d2b5a3b1c8f5957aab5b081416f83bf178a4e5c578559da9663fa42259571885244daa86d5330e9e49341858a872ad61d6c906824b29b6467455d8773235218e4a62958f0bae2fd42f5957f2ae22ecc5249396861754cc3a7924d235218e43b187610eb655ac906815d26323bb418594db04960c2478c8661052a01f40138193019e5432aabc6410882106a049c7630ec2190c1559557012607ea5ebd59d05d62f5a5d9cbb3149d56ae0c092db88f6081496d4a8b8d2a15449364a87950e2a2aad4c46111d14b6e05392daab4f103c7ff54df844e0ad29ecc04f04810ce610795910c720e8c15a87630eae1d84a6f82ab2aae024c9ec81fb2b2e0fac2f3831b06720a328d3c14f03912eceac38a4a950f469c5434a499492292c1be8a8695072ecc541556baa6255aa637c77518dd569601f80b6999715842a5855d1995568e2a1886294930dec1bf8a48ab4301f414a559ba946566c631559f8eae1d3caa7c56f2a9d56765eb82df1801566e16f8beeab332a3c55a82e114dd565e31c864cab2b0e341b954ad840a52b2ac9c2070b395646a9995311a461d3c92691a90eb60a54ab5803f02ba550c0bb951e97eb2fd454c558f8c72563632585d6ab17348c3ad95432ad70a5414680552a251c3e44e870e97672ecc175956aaa8355040135589852a0a3403b825aa84350842cd4df98ee637e2ac3c2e1148d561609284baab07100c7c94bb397663042ac0c14324d552761c6949caaff0e8cabec143064555ee585957985c62ba2abbcd99270e554aa83c7570eb60e3417e950706e12f5e63982e317ad559e35d83491c0550e60279438950729f4ab38a8297670b8c5d95575840a55d29b4c77526d155d63b9848126994d9e3b9846726cd55ce0f085a8aadf25ac16f89c0aadb1dd43b88a94aad70b7c5dd556785c2299a934c3f100c52fd653d82e1158d2f3eab5956695872a349348aa495232b0c5488a7095772f3c55d4ac395860b8c16f8c68979f55b4175957295872f3c1758bf4957755bc5614a9195220b8455d556d98d60b7c5fc526985c229b28ced56d233a31c416f8bfea33b4674934556daada2b12ab9c2e317a155c610394beaadf29d41708a92aadb467454b556b85d60b8c5e455698026008405b44dd801a1372ab3cbdf05be3142ab2c3a3056954aea95846108e62772a5cc7570eb652e2ab1c0f12a824c9a688c4011a2131be3b48c6eaac3109c2189004aabf049417b53978ab24e5a11cc38d05fa08e2aaec5eb0c99556e3528301063555063b18761023a5112950c7630ec25504aab92a0aab3086406584890205555e04b9540a68f4d1c206553380fe54ca4ebca3b13ae0b844c155558b92173c33055538eea0f1aaa5c3d52a9555463ab874f0ad2553e3588734a92f18543b8949696030dec580554d8bfa0ff2aa5c3d729c655260658454aa8f1dcc3ba8c6a9c071dd47015545805e47fa595c5570a7a2caaaa1ceed27d5550632182aaaa5b3a742454b09aa5a2c22a9fc20b016603f2a9ec5fd07e94d860f19360aa77031c0b28062aa5f16e4a9755398036005c0068249237e018aa76c1e329d954de6279521aa42327aa9ac7750ef23292a99c2952a63179ca69552daa5a2cbaa97c5bb0cc154b61708aeeaa5727f422f89eaa7db1d8c3b0875b00c613fc1ec93eca9c7171ca7155298eae1d3c3f48734aa271d8c3ab87610e9e544aa93c641083d549630a8fb122ef100c8bb55238196122aa90c2e117b9547e3b187612a3b023404581faaa37016c1fc54718d720f8ca3884f0aa33186c5b9551784d63d5aa8ac6830a5d544e937825aaa23154c90554f5a37a53d4013536f81924dbaa87c5f50bfe0a4aa86c17703f5542e104814324f6071403e8077030e0624013822906314e560f09394aa130bf4609950783d60d02a5bd4b713a154160f68374a94f1824a5354eb83c653aa8dad1b52845540e1ce923ea5b7155c96d54a58ab2529494355018aae47a26fcd4ad0d7237e21a2c227044a08a41a254ff8bfa4dd2a7dc46707c653ec2ce54fd8bea18a2a7dd3c1265553e600d83f8a9ef05e409c8147281953d609c8178a9e7089414554d1840a11bc2ce41f583fe0dfc45b81f529a153c62e285cb0cc153be1cd923e90c7162491586f310c55236358948ca9db07cc08254eb83e6040aa74c25b0515539e12d8292a9cb057c28a54e38b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe46148b2f188608dc1bc90b08cdb4b543bc866d03fe22445988afd1152185ca444c339d2e1e64608cc71182231a45858c332a8e0ec40ab91e68f331ddc3cc9476aad7032407e42558bfe0952348c64f0b2e4bd44388c110d2231a27b0cf6105b20b9c5fc555185ba4bd430b8bd4aa9726ec1bc8926aa6f1ddcab5553395a215745b645d5a61e175432c552d96920de4566551f96d22e141a48b4ca6c3040496b93612a59269e4d38b70a5c32d2c59a82e116a94b5696a933a927b25044ab8953127a4b844a7551785fa0f4a97ac77725ea166a58ecb1d16e54b7e2ff92dea62f2b34570931715bd303e636834b181d4b16327875b26ea4b149068f4d29ef2dc45a9834917513d361038f4ca6eb48349f04f4d84022b427a3cf4708023d328bcc40b080645e299bc61b0c32334a984c87528ed4b5696a8b0882670d5c09952c7a3ba221a7d7c4cd09823eba962d2c52ada2b72962d56d26122dc2945c53b15b548768de9298a2932cf45b682e1172942ce25385e5007a4cda852c5e1258941de08685e1098e4a2a820c2dd05ce2592817d047098e41027b4c2791ed13dfe08684c925153d5e8178f711ece3d5c1378f5a9ee33dfc13d82611ee13dfe7bf8f90a05f40bc142826d04f241da817d01b20e609c4848501b84fa098c8614fa992ae24d41a4893c9f3b17fc12b4f7f84ca3daa7bbc4d3099245227bac4c921493dbe7bf827b1eb13db626992849e5340bc213903493af275c20483ff1ee9275ea998f78903b065c609406b8cd20a0c1d2806a8f37057494c42838bea07362f3862880d718e433493d50eae1d3c327806b0f3603cc07d848b258e197c222864b0166073448a881d0e6a1a943558e5713ae0a0cae289ed05ce26fa141c2251e523db41418fa89edb253449d92e112a13d8663582dd17a136c64d3920b163a0b845658379166d2c765b1837915bd269e5d382e11681245648a89a713aa0b744b349a785ce0b644c0491592a624c4170893c839b192c9ea87570e9e4fe440e87350d4a1ac435587630eb61454ae1885107b207340cb8e57134e277c4f489bf2552245240ec81d0e5a138c191481da93a56442bb479b80d618e433493d5013e03643b187570ec21d3c9ca879b0d6221ecaa887351a0e14e415892571ec236c475e8f6d0cc249bc40e8f6f29ee4e24ae0877b2b3a2c727b6c0c925813d8606592c09d573aac7bc840b22213aae20384091efd1e6e9ca806b056202c405680b324ae08443cd4db18bfa4fd4a8f479ba9da4e5431c93d50cd203643b187570ec21d3c32781051d3a031c06488871e1a552caaa86611d7a009c937879b0e6a1aac40e8f6f29ee4e24ae091fd163a0de46d8481daa6e3d84ae2479b8e5a15dc29b811b024a0c82035c63927aa19a43ab874f0432567c90e86af0e5a1a942d482b1016202b407992c709124dd403585350a5e0f64abd930f2aaa3db2035c2b10eb6073403586df261e19642ea815d26320c5494c406b815a02c431c80d90ec61d5c3b0874f29c65554330926f237a018c99381171d5601acae282831f5209dca8b406b9f3a01ac7be84271eed01ae85980310bba01ac3cf879b103a1f241ef873120353e76885842722353aae7558fa908023e742138fa09f533ec42138fa89d57102c1ee84031d6a42640248eaaa7f34fe47bf84011ee94fe620593f8ab8b2cec5b482e1170547f65c1846316f13dbe7bc908122223dbc85991fca43b1d5c3a787350b3e48729bac5fd26ea547e9878660a43b08643b1939529da4874082951f1d3a552caaa80c7016253d2ae1c51502be13faacec3792b39570663e8c34ab23564428a53e1a7c22eb2adfcb7115ba0de45b055bd88e611d451855b78cae483caa44f6fab6e3dbaadacf8b081645026d8cf61189e328464f8b150c2e36c27b0cf612b6a56dcaddc46118fd56e62b785a8ab6b3d8423c95b6a9c32d4c5d494e1174d4fb64a6847f12a13db68e093ec9ec33dbcada8f6d04ca10947b04f6d884a3db2adbd5b704e209f483a55b7a13e098c86655b5884a3ea2ad9d5b31f36101c7cb55b3881610248b0554184525502ad8c03b09a648c2859c04b009242caac2c68f2b0955ee112957aaa67100c87f5105aa66101c1ff9104aa6743fc2009110a9ef54cc23c8475189d36c663e81e38ef236c497840ff842203fc0f194f6ab5b32941a48c18ab3b06043e155918ec6214429194b8a9cb53940bc558b880e52caa90d3dd096d543e30a866ea71331f464f41cd8ec61d840e65067898e419a62cd38908fe3162a46c3e321d54b8623f92e08cd319a432f80c900fe4b0414a848b0a2654c299dc77907954ad6355832296131de4336487b874e1d5c3a7948c8f77131c81946698e9e21ec31c87570c9e01fca87866101964c7c960809f258e117424482950c123a642f386ab074a02cc288832306361cd42bb8129299214e429b817b0cd21eec58492b504024cea95acb0507b62c1a584d5ad2a6d1eee33487bb040e1deca2595908f77548458481ff034e1eec449958b2b3919a633495af256a31441ed8c62ab5f313cad6c3db18c119a633482070ef64b4cac8d1e9162e0f6c5914669ab2207fc0d387bb112619a464f959d87b63332ac8cb2107b62c52ac5c7790ccd4ad6a3b92b50cd54bbe97792089ffb100c7fe557b8bfe175aab6c77725a555ae3cc8596aa67) (ReplayFast.packedGroup 6 0x4aca360c779040e11fc97746bf8d821afc2eb55c186ee0c8aac6c6492b194aae3be86ab255505fe101817ea547080c06087790ca211c4951478784321e1c90b417f82fe03b2adcc6c5267d567e175933aab231ddcac855998dae56563a2866eab230814242859c89671bec9074073896614da038c073000201c2ac7c653017e4de2aa8d5511686298416f8b72a1d7566cacc50b9a1d642e413d826f20e1562e8658b7aab070fd4a9e957b8c021d92ab1cfdb0c494c1e983862caaab17ec1454ac3979e2b0a89ad58322695546aa882eb05c22942aa8cb3905c6295aaa3cd1905aa197ca9e5197898213348cb5529828204dc1dd92b303f606249a2550fa7f224fa7b6d425004e4acc02a82d49db73db42698edaa9f32dd453182eb1759430e12f82732185538611282d6a99b01dca6654c980b60fdaa4ec2030791525e1d1941f8286072273bc2030ef239dc1e450638ee2543a421c6510ee218543378891112e216c4214c2982fe03aa096cc2920c500e601c812d045d4c5e2e893169087210ca3853178ba6507c0135311a21e133c8185307851617ec31252df8b8a1892962c5c929f14a863288804a5171714a8d4c6998d244742699034a2770204028805708b1442e2389426a1d743d4a4b907a8a8b151434a9194a1d3015c04050cf88163df2865cb970c2a2e5282cd115099240d27e9c64508353f3e97d847915813dd63ba87c5840e4bba1e2c779260e0f1209ac5e509921f12097c135000604ba6e9c5f90c51342e3bb82011ba5310e5658adf05c22b42615c5f51a152b3e1bd8ace9853100482c4b9d96ba2b4c1bc8b6895b32b445bb837d16b524f649e8b990a7e2e424d3c7770eda31ca49ec553251521ee7b089a68f33134c859466d8c3219aa2ead1bd119103fe03580751eea549407c845d0c9219a41d28283293a08449ea87570c9e1d6c0ba85d5216e483407f84890a12143c2cf94f12a52310c349841b0cda4fd469d879904ce0a04867842721951e669f08b9d25c21dc430a86bb0cce4c4436b466d8392193c33690eb0f3221ec13591391f9d21ee89d842722951e663278c29262d19b69428ad921d240ac7ea819d185503fe3ad806b0cd2175485b920d04221d8c3b08f7501ea05bc0fd8175074a03e4a6f80752a4a117432580790c920a0ca4e93d50c9e122c220865b0cda4fd407f891528164b7c13382811fa610a486540ff850652749fa864f0eb634ec29c872d063a5324ae1887b1b6203fc49e92a10f3136c67ee842922151e6632793e1258a1e64adf466d9eea122c32d84410eb601ac33485d5216e483410887630ec203d40b781fb02ea0e9407c94df00ea549422e864b0c920a0ca4e93d50eae1d3c327954721d62454464940b0bae1a9439a831d0a7215dc18285050cda53846d88f4d16ea519c5b95547a50a55067ea842921d9175610887630ec201ac7ba80f502de07ec0ba83a501f2537c32586690eae1d6c32f87e9091654a40e485090a1e1a945248c43004600940cc9509053e17529abc6b126ad52cea59958b07fe44ca866c2670502433296fd3e1134e3d34a338dc7968a0b845ba48598a762162152c2a51b8d190e32192deaa671dfcadc4c6f8ee631baa8fc7712a8d51d637d9474a98f1b24a63532b8caa4caa0b1c6c702c5531636494c4a5f31bec97c542f8d9e50ba9c5c60527154de624193789eeb01ac0ba8669074a0a0ca4e874f0eb654cc19194e30d6208a4a8f8a49042201ac03a82292ac601e41d28f7502060c0ca06551f87b20f54ae150eba1ea100487553398ec6466c99c8102a17342e4130908481ff09bc30d80fea7eb547c60dcc1b06960d3460545ff8bfe4fd260dcc1b068e314aa99d3752a5f05d4a575525888a3c32a71c3190e5e0c7aa57c7330e5a0c8aa4bc265215d513e8a090bf04ca42329bac2190b514306218842d1fd11f66860914b04ca423a143c2870fb2202a9b0ca1f145612645094afd8c82106a348cb8308f22e02336cf610cda2bf40e895510d22186c6384c0fa95e303a543ca870cb14d0602b8f0ca543064caa05285ab8a4a145ef82d918a14a1616e82e7179148be23a8ba6a3cf0ffc2039152a3bb11d4239845f197942ee2fe844b258542de02a8f9c9fff109c7ff507d8a96155c6625021813214ac0cc501997822f341bc8aec9eeb53ac95082b49edb465c264906e9b8f064caca4c6d98da3dd480f4c6d898e134c80c489f8bc200ec269889f0d3d1eee7b687bb250931a626784cd206d30ce16c82e717dd303e840911104ca42d2597d07d04ca42c256ccb8316d22b4c8fe8c1081ff42e485d90211b8e42da035c06b165e0864ab58c0f29e25554a718c332a5e0e94acf93d50cd21d6ca7e949d0a1203fc906845d0b3e3d5c56c91b12b012b66a9e952f29fa193c3ad8ad91852547c9ba8b9d2a4a54cc2ae8b4f86922d3a5cecb8d16ae2e749a08b44988714d4443801f24c6477256ccad915a62b2c56a9341159930a63ab874f0c9e1cd42d4869308ba30a4621949716ea2d141708c1098870f6c5ca4c29ab8a30a2619c5ff2b1d30ae57c8b19162e1aec30b931498532da45c18c1183fe4b52607c219091248ba598cc0f068e0d346154b2f80d608443b193608cdb19b47b08afd18220b74aa8820115d12bf616c82e724162bc41bc8bc48cdb30cc3368c6d18d6185ca27466d8cda)) (q (ReplayFast.packedGroup 6 0x10bc6ba860d0266178420c8cb5022a117479087cb095e3b9402183ff1b7e134c243460d898e4c6c42a87d11bf600f444a44af8c7a486468383d70b0613d425784ad27a21834158822512f6391c71582b91cd132d66758587196a33842878c8499c332d423a8ce099e708542d44ce18b0e143c6614cb5883204cc2c38cb519bf161c2898c9508ea337a65ac45d0d2a08542d4877f192e11d46704c798b12161c63c85870b1211d465a4ced87fe3baa2d1c0cb08b1106620c85850b0e33ac2d18c8e99d7161c2c18cea8b4710642c485870ac6168c65583db18f1168e20c85a30a42158c08a8ced026614942d0856519e6144ca694eb9990a11d46614cf38b02161c22e845903f2032c3b286e319e22afc23b8c970d2a325255fcabf0d2a2af2678cc8508ee2ac2676c0290266161c7928eeb098e0ffc64245a38832161c2c18ced0b4633ae64889e388ea33722d1c5270a4a148420c8029026616042d185a119e211342258cf3270251840fd89e3006233aa679c5810bf2180467a876499e316041fa95830bf233d2676c41919b716142c38c8f991e11d466d4ce39932206623a8ce2883718f463e4419883218f440c841b18fb02642104819883204cc2c285830b4631f464c84090a0a331426984c7103234aa65dc75b089613fa63ec4190b0a160c2d1845d09aa338c2ba857708fa082c7e7441b883218f420d8c7d09ea117465d81f90ec6116265dcc7d09f218f42c081fb012a45d263ec4190c7a04cc2c2858118fa138c907841b19e2131c2178c8719da0ffc6b084fd089a07ea63ec133083218f463e4cad8b1216142c18cbb0a0232b263ed20f08420254678842f0bc2160469e8ced007607ec94d84fd07fe358220cc5090831278e2f08cf319d6102494d44198a0a31f420c8133022a00a431e85250a4233bc26984c71b723c9467989e319e310bc6b749e38b02160c0218ac113c533be2c18cbd999a11d46444c7d8266045431e85210b12160c90c842f1ade131c32685690aca32ba560d5bd13d1278e1eb86c7238213fc2fc844b23ae189244dc5890b0631f465e46c78bee1b1c2eb484988ee2b02422c4f509aa14848ba85cb096918de08494408c1b395c22984590122034c01345db8c7618f429745d98c7a175a014c4070266176c2128637085e10b444d80910052121c26985db084a18dc04880290c7a0f5c2ec946d2bc237d47328043037a02dc06c860c8bb3161c7908dbf1cd237ec021811b0cca17644248d2f00ae13d44f18026890f121c75c8dfa890f18f4a368eb91be900a62ed85890b06131c94d931b005200f401d884f1bf6375c6c38845037a199424380b69137109431b863d0bb635d444d8d6f253600c401d8cfb02ea34f244dc52122ea007c04a809919da160426a95dd096e134c27c8d3d02e607ea31bcde91cb619942ec90b309a634840ba8dac811316242c280890c6e1052243c0d9090d212e33a931b109a226c40147cb89ea3c822ecc5890b061762308c44d2a3518362c485830cca09dc24387cb0459176607184872ba2212a08ac1332ba6045493b85bd0bb210b46fd803d25363c8442491e31b7e134c30686111cd1212601e8ee528e6209c3e8886b1cd1045621788492ba604cc93b85d91a8633c4263929b263600a4018803b109e2084a3984250b8216fc2dd858119de34146c38de31bd2015c0de80912432009c08a8f2a99e321246a185bb1bea51b42128de89093574c0999277085e192c21285d9007a4a6c2de85bb0b12160c2538eb90f8e1f3c25f84d30f1a2124a3995df2bc206f42bf85a319e2036424386652bc533c60218581016e0244045808d19e24b42af1ce5b28da3992af0cdad28da36e2aefcd6f1a7a478c6b055d3826649dcae955dd8b0a321aae9c5d92bba00f494d842d2ba54a6e263929aabbb179c70055d3885e1094ae9529b87be4a6c98d55d38b76179c6bd8f311e0a51b4792531b8b0a161c33a84a0a4ef16e42f38409080e0ffc69a8eeb28c213d479285870cea161426384a110aa1ecc0ba8dc5007649da795c03f241e1134048852703f603dc05b4dcb8122009a67bc1751b4d20660ba8db8826704cc40c84070bce3cf240cc13319ee1604204840707fe10bc21684251a723cf47778d811e6e3c242fc931b0896518431e8d0709f614943b287290c9904ce0998dcb0b0a161c01d842f085a10946c08f371e1218f4a368f2b021a132425187951032574c1ef54738b12161ca3955db84f63522aecd29b1da1574e2f28e049da316142c3810d09453a4e08d8026908f012c1f341339c0a17940ba8d39081204cc777804b085e10b42128d811e6e3c247398043037a024413a95d2826738140ba8d392bb238d403083d5044a00f42f2842f085a10946c08f371e12010c0488d07004e148415982b102323cac7688e4b02663a4a3e5c8470f95576673985e50812038c73855d78cfa0be2aeac7812571020e2f28082805700ac03655d3805e02dc06c91feaba31f4439855cfa8fe4e3c27855cd8ab20dfc8fb55cb8eee166a409c2071025563e17287792b1d191e04d86469ecf01847b351a18d861baa7afd1a104b51ce67af840b0e713d9e30283f89ebf3d9c2008f5ea7534ea4a0e54338bc650ca343c68b0d0e1d92ae4c88723aa571e06691d0ab8b17ec12c467f8d0219fc3b252ef8dfa0dd20a6c13d029a) (q (ReplayFast.packedGroup 6 0xbac5bb4a9985ce0ba454c52778bce1932913c5cb097547fe2c79372a3af17142de862a9ceb155497f4a878d120c3a432c5bd0c9921063258a868877103c3798185245639d443281d1108210ea857c38d056940be0c0835e9f9f19d4086944686d30da41874f778432024422b87630cb650fa749c38d1e7d03be0208e9281d303a40e880ee9ed31dc4405880d1152224caca86dc9e2b0b9c3604f01874a565a779c1eb06e13b9e3b781830a9a1f0a75cc53d081e39d62cd938d0a3d39ae39f83629c5b1daca114e2584c2098c7b94dfd9ed242ba6dec2e30ca61ddcac884851b79372e7bb902e9aef561417b4d5d8226575a6a0c75b216e0d0a698c63d084133c631086230bad00260048d4099df10bc2148ef299db33b47f484251fcd33b6217957099d717242e086248f4333b418d40a9806a08cc3d080a88c4f17242e086268b9f173c2e0864c99c317342df864c997b170c2dd8624991f46f4a0581fa98f3089ca704ac187ee0fec22b85c308412afe1dc8161288a28de3628340944b0bfc19e43aba6fe070211fc3ab047d01a60178068941707e40f38103013e05d400548a58bce374a3f8c5e328ca08ba3eec7730c360d2c11b932f269a22940e787f08b5b37f45128d310b5a1f742f2803d1416162c2c88a371e2a124406c8e6b04ea47fa51bc58d0b22109451b4a259416162c2c88e250b22282c2c68a25146f489c7804a25884a3c52505cd77085235cc78047dd8b1e1644024804b1ce916b62c785910816100c34e84ab1dcd16ae23c95ca85db1db46ae429b810a0bb42d685ab0fba0a6a176c22f05da1f1c2d887db05350bb6176822e93d34e2c06a8f6693c71564100926c913706341078567038914762a3851c90930eec32e87649033080497246a7862647b2255c5f907e900a62558509005231e20cac1951091160601f8dca895700a444d4133a7561c42014c02902661a9c3a7874b08ba160426b84ab082e14a22c0c02902661b942c088190e4a278c35948198d4e04cc014845d275e17ac391944c8f97085c1e646a78b0a160c3538c990d4e16142c188188d4f16142c38509191d160609980290b9614a6391955c895b4d241e444ab88a61f2c8e64451814e1f0a099c0290266138455f845119dd04ce6708abf08a200a42c285830956331451284ad02660fbc35385d8826716142288583157e12ac66280290d4e2afc25585850b0614a45128a2708ba395c09984588a5300a42c285830bd227a464c44ad957e12ac2c284510b06331401486a7157e12ac4f185830b0a28945138e570b0612ac55f858519321174256413382663262255cce108ba12ac65e84f519b512ae6708abf095607b422785290eaa13dc29944ab99c22afc014858308ba28dc25586811582176401444ab8b0200a46708ceb08ba28dc55f84510b0617642558a0a99d71a0c29981eb03de32ec33f44ab99c2160422e84ab0a6607ac0f78cbb0eca13ec22c4ce199d62afe0148ce109c2142422885871d71114622e845119e62afc396802899c70d240fa4ce188ba33ca66fc5eb0d652afe55f86d319c532560cb870706e12afe55f845188a2160c2c383db19212afe2288cde8d8717e4a3044518b06161422885091932114464a85090b0a160c09944518a123254228852909ee114464a85290d861d540fc8581005219fc0f684bf291e14ca294c0cb03f207cc2c0845d0eca14a41ea83ef0b062afc4f1860c8a5313fc294845288a31d6c64a81f308a213fc014868307b2032c284858313c6338264ac45d146e00a40af8cf1192a115422c8cbb196b1a0c2ec4c958052325465a845d09ea13ec716844b0e5a32f2716c6fb005216043b2872d03de14ca678c5090b062b02676c5c10ba61aca65acc95005232d420b955c99c700a425f83ea996b11748e689e32b2d325628485850b06338a55ec5e90d6528de32d83ef08b127a62038cec8bb30f5c2f585d893c717ac01448498322009a3e5c1ed089a14da3dcd34b078d12be9c383c6895b4734099c0cb109100a62c1802902661614671441988a611543ad81f309fd04560f685368053325420c8133005212bc1ec81150b0633ac56084ac895f161c2c1845d239a114c06584f5157211dc6484029957a32540998419022a160c22e8ceb0f960f5401491cd196a07b451b807b8df614da014cc95083204cc675845d0f960fc41ea8029022a160c3ab8537032a06443dc89e9193e009c257847d29fa01ec55147b988321d5c3dc845d192a32f44f184bf026615fc07f8ef6957b2af464a4ce1957e395a66dc45308aa1d5c9d14cbd8a5e14c43ab93ac997317e427f4cb7832e4ca264ac1331135278e4f181330b06141465e4abd88ba045420c813313c6160c55e91cd08a6032c1ea8cb5157f27a423b88f2957b04543859596895b12b472b49e38b0e160c0998c910b0e160c4f141338a2604ca2b1c77f19c112be2128f048267142420c85890b0e38b466d85650ac604cc6558cf1095e115a099cabd02661a5455f4abd8b12161c65b8c95095e11dc22b8abc957f04cc2c48587192e32e423b84af08ae2afa716c5090b0a161c647841908ba3f3c9d78e2c9f9f142463c4ce18aca55cca3a4cb588a6473427a83ef03da183429b47cba972114a306c6ff0e06175a257c1152b2d106665a85090831121e37d83a50e69106621684190266) (ReplayFast.packedGroup 6 0xf541eb92fb08aa285c50989f506f6442a5eac17b0406062c4d783af03da2ce40c68a090b0a027c3e082eb14252ce61ea83d7017e030459c4bd398261bf418a8734979703548cf4b8d8412050c0e24b8b85fa28da59fc99105ee281a59cc9f51657467c4b84ac18dde47bc3b4869510c2535a49ec13d038921de23c9536907f46dc9dd4801841232fa3f3c9e923a11f7614083bf21290ff61bd8a8a8043008402b83d507fa4eec06a92a5044a346430291b7274e0624400808100820a8ca5c82af0bd60c8a1fec02110ee015c6af83f91ece3c343ee82d103da079406483fd053e0eec96680410a1600442e285b9061e141418c87e7063d20b677b869090530bac5b848018776084403c8851012e522c98c47dda7763c3416a47678e521c7c3b244578bd65742206d491164500869c5802108ae22fc6e8840d04d51b3e21f88868c1f097c6ed45d5968a298c16f951b16e9151634384ba8a3f2da416f8b3a88af546c0109550885706241a1440d8bf24a7a0e8d49115a5062630086cf28c1054634995c0804300849d990c2824f1aec3ee402182a2008421f848901f21174065812704224ecc62c806507c2115ca8d928516e6371ca1f887b2a3e147c20681d11e9a20b459f818910e621442ca8f03085635e228fc7770c2a4d1a22bd51b02a2008424480f908ba049c1088c5900ae01941f083d5250a371caef943f10f6547c9a3840d1e9a20b4a059345038621cc29c859483a31ae4a1f9347081a073c9b8402182a2032c093807904224ecc62c805707aa040c0e883fb0b8617242fe94e1239a00840ac8457250a0ed4464920e88af17242e182110196040c21085d5076a04fc69b8b391b8e50fc15c8e4883a3054409383d503a2115c942847516e5115e28486910422032c1da815f020614249f688c9249a1d3c68391cc83a3546c10881510196040c09393b318b24e2c9428b391b8e50fc15891b882a3049c9d98c59271601941f08d5f03a203d422b951b02a1115ea8d854508ae14247b04457a50a186c2c98be7296107466af812718b201941f084570a12147ca8d928517ce1514a8f95e50c36074420688291076183c5e9932b18b5183e16e8e131795151663882dd17a9147ea8d887a88af015c1fc85c50b72357c0af92c5024e01e410893b318b201941f083d502a20ed442888c926fe14240ba84f50a0a49343b387810d6615e428f845717522e7c5d585451725115e49e84568a3f200430786651db5115e2ca886d1076147c6e58edb232a1b545a2932b171905469428b731672371c5b5943f08d220fc995412782a22cac09382e705b225fc0a883d52195049e1de815100f2084402b83d52bbe2e2c06584892ab23ddc04f9327237a05d422b850921762b0446481950ea606ec2d48845024d432eaac807909123ddc8de809f019605d422b800b1192341a647d55909121dfc2d484570aca341a5c5c151165714246af451f97124cac59e4151877a316403283e1250a21ec23982070ef6432caf38dc70b3a21c442d815107724b8428286bb26462cfa0a8c3e100ca31641de928508e6579c6e382070ef64d1c30a859d10da20ec5a1932b1716032c438886f243e218442d8079042221dc02b83d5191e147c42881fb167e0544a40451f877a577c0bd819526fe064c5958ba10a3e310a647c3bd2bbe01e41088c8f004e46f42ea8c4303f62cac5d0817b031e147e5b18d990de610a428f4dc79b8e2eb2af3c77b040e0b9c16c8bff2bcb186c9a350cb877a21ec9428473040e1674438882b081a0f6c61990caabc714f42ab854f163d175603c85d4a76718b462ccc5927654bfe2ac820125fd4ece8618dd1250a0f6c2889148a1874e2c135d0c3276609aa77ec43108523bf2af0c5550a9e2e6262cc5f90a1651825f3c87b250a119c62c847f17ce0b6440055df92a224bc170893aaa9b18e431d876491a324ec46882df125d008601f801f00425382a45c121004d4e762dc948a87fb4eeca17954d07fa0b54300939cabbb2dd45b2837b1761575e35283ea98e72b1c1728c72a15f0a7c85755d385ce2a3aae8c6590bae18fc8e855cb8c7218fc9745595a776549caca55bd949e0b7c5785595a3aa0b42a70c05707aa009c2c094e0ab0b1a0c25d54f9a9f2561417482e7152d561656282e518e1560e55a8b9505ca318aab9c2e905d62db2ab8c3bb019a02640fd4b3f97362cfc1708b6e986730cc5e682dd18c54ebe9d782db05b22a3a9d7cbcd05ca29ba54ac5cb275d22fe45f957105b60b6454a557194ee0b945e9551b87325052a8cce0f063149461cd9250a9c3022c8e64fc39f8610bc84654b987aa089430294b9236d09ae861907304d64242861c2772185294e52b834914a52d4e5b8834916a5534e18990a8a973531c2eb4e798bca39e2a3ac72d2ab94f0606482d4a40f030490393c12b21511e10085410b35511623c85572a6d4f1623e93c4a87f1854a8c53a782ba4e9a7d9cfb3025d50c610991cea75f0a8c90251cb87d2472c76153ad8c8a149421053ab887e3d9a9d1c647254a10729c3c095088610729b9c5c50b7a18929a6c52109754d2e12182d4a6931b9c3dd532f8d8a4832994c2fd255d4ade0fe80a7256d4b961bc92f0a5a306041be81aa835f15340d7529b8f0a4ae222bc2190196115caa481050cb61424a304a9984fa50c2532ca9914ca)))) (q (q (ReplayFast.packedGroup 6 0x4ab4437889d10da20ec438885b105621fc4a4894126fa0ef4a4892831f52057450c88d325320194967894308ce51c493687410daa1c42967cc13122949b623392ce943357344a9487f82960f64274887f0af6052c1ec83d7196e0f462e880250ac6030c958821307320f4418e874d241a0c3a376c47f242114be2ac876d04024ab443888a907ae0f6434984e124da1bb437886ef0a5e4a7c50c8a2d1296186ca0c487f869a5242402c87f1246141450d8a3902962014a738db186fe4df2402c9eb124628d43b485bf0b8e253c315861b14664fb4ad388f5262a01946d8880513f936c61ea83d7182655244be80f905ba36c298ac21127da186c8dc83d51d7a11748e7899906964c52ad3d3ed03fa4f64a99c2e926f1539e43f8a352ba228d443f89eb2a66248c51c8769029600742e38a331e5e569c2b180c312fa579ca1894e6abcf019403f88f503fa4f6424182e32472505aad3d3ed03fe559c4cc91cf00fe569c47a55d193d654cc4918211042623d40618a3327da569e175848303c554ce30a8a3290ff28e451a876902960f649dc8a270b0a1bbca9984e90d2627ac51991b9287e4fb430a887eaa671384abf53b98ad62c228dcc3d507b21ae435d91b8871f0e3c9dc53d9818202fc9ec54e1870e0bf418e54d787aa0f644c782f713ed432e1ea83d9219552e61ea83d912be0bdc4b94f3987aa0f6435c86bb1e7152de50c82f713291c3e387886ea9630f541eb845d08da55244ee54a592fa0b84519548b87aa0f5c24584952903032c22d543f875a0ecc2b1897ca83f1de4170866ea7db194432993d993fa304c4be53c785d60b8c2b180c31ba226129dec46d0ca24bd29bdc2eb05c64dea97bc40f25ed4ece214915aa74f052c18c538d924626dc104814327a54df6a8d80c2a6f7158c4b9537188fa4ada991c65305c221da34bc6972939389e0538e26a187158c061929b130942e60ff818303513bce377876f0e2133f69bd91ea83e307c43b248a18bca08b23f7c5e10cee35743f788a119f91f7e362833e85f7044c1ab82fb0fbe491a4edc34712bd12a62c3858509510a6e1bb829a93ab1b4c28c49d19ba2030a14dc3bf282a030a01ac035053527361ea83d71826032c4b589ef08b60b74170894101864fc418449c78eda52924e2c2e505b6158c4b549c186ee0efc94d80c2934b25241f1894292cf0bf419f833d0eaa3bca489c6530ca2280c609898491c717cc9ec48ab84860a2a41ec5390ab214fc861483984d642e2219c3b10766257a061c3d511c6030c4e283d723de276c06580ff08b5030e21980c3086a122a2cbc53d297510ce4e080c313a2238c8f789db07aa0f5caa489c50866244c97c89cd280a15cc9be4433818627444e083d511c60f5caa489c508ce158c4b391ef13b608042ab859710da20ec91b89cd114615a49be40c3938247bc4ed88e3043220e48f789db25c22734471856312ce0f541eb845d091227544e286530186103c91b883b111a10cc489854b11561cdc33383db0802271c2b7916e886710cc8f789db25c227342b189670ae208ec4d294bb07524dc2219c8e3013e02cc8f789db25c22734489854b23de276c4718219086620e6a999322886747bc4ed92e1139a238c2b1896708ba12244e29237081e20f441c843291c72704471937d87b6271a471c8e30a1e27429b8c543234e271a471c8e326e208142b1896713aa194c8d4956c80f70f5c1ec807aa6e312144ea51ef8e16338269bc55904021db48f7938d2559272e24495488ac733842b193e71a6e273437d83d707b214dc0f089cb0ac6032460980ff25d20ac49e34d3793aa304c4e289cb296e34dc48989d10a82158c32887770876494c4d249cb9a6e244c60989c507aa0f5c97089cd081e152c9b8916f139627029b8c56f2647271c1ed89c0a5c31594451525381fe4c3269bc56327ce33841d4820b016655ac69b89d10ae205d47a54d379826158c9f389c519c22754328925308ba1ddc69b4563aa36158a59cc5830b0e162459c89fca5a324e465b894aa53f0f5c1ec89a9196e279a8dcc99905ee286a8cfc6b510f9442e60995a8a197236c17b88eca187233c58488f09eef3ddc51a877714793dde3b8877314653d861cd83cc9e73242c17b891c91470f5c1ec88a29e1b11ec23289fc9e070abc8e848aba5ee4df445549cb87b60f8c4e3850113953b6e05392d09c27053c2744dc785fa0c6a62dc29f0569158e4ea88e31826271432884710ac627443bb8c5b19c234de60989c507b246ec8ef89cd134a32fe29e843a98b71ddc47182050ca211c406089130aae029ca108f39080627022b1c8e3138a2754238848f19c2238c011801507ae4bec2b18913016e273405395a69827197c6094c5987c61cec9924c1387aa0f5c06a845a97cf2f9c17282d911ad2f9e46982df12612f563aa95c2967314244fb4b2b87ae0f644ee89e70a86103c8c184990a122792584c18d277928be2ad8543145d1e963d2891a940f0c3c18d499185d62c223d2d41f171a07b43d28a0d031a28241ea83d713221154a0289f49323284c5c681ed016623ac3d28a0d031a28241ea83d7092246cc59547a581662e340d8809f031626bc0f681e111d62ce491f89c704062f9c22e8bd50a12144c5038a150d72055c3ba8991239e01944f080e70f4a0c8c45486930dae18545094be79672) (ReplayFast.packedGroup 6 0x4da42b1449f841a0d9c28783d10a0a264c4f28f2f10ae0f5424f8ebc91ff27dc4f2889111da0814a5680c110e61e9c076937b143d215e42b889188fe287a43fc06506ce14144c989e50a1e0f4410683d51e5e3af424f88578f6e304c4b9812712920d247ba82df061220ac476449f8a1e122a24ec61b069655d21cec39d0e690f461b3850514350d9e1e8850f06ce12521e8c20d0a1e127451993ed1eee0d9c47a849f287e0f4451386b90b0e007400a83d507ae0f644f58f2f0c2a3af48b9917f231202041f1851b13fa20c4609830908a5127e2878a33090627aa24ec49d08e612741b3820d0a1e008c00a849f0ae6138441ec0b707aa0f5c79784951dc252cca4d86d5085245fa24fc20d07b21ac40a584e8893b0d9c10683dd11ca52b4436883b07a2279c23394ad10e61e9c4b583cf018648a4053839b122d119e4728c1313ba27bc06092f687bb11ec47243678a1e0f541eb83dd08ba0d9a21cc46708fe28021eec50f087227ac21c820d07a2143c513870b097e0f541eb83d90d62052c07f882b13fa0f8c207916d22e2415c24e849f00760f746f647b7879e030a21cc20d0ee60f441ec86b107360f3c0a580ff018613a410395930a7221c4436885b107620ac41e87b71232245c207948307c6076c21c483d90561dcc10886b913ce27e431583e326c625dc4ca80c9239e4d2c03295e512951ede0c187732b2621b4430883b10e2216c10380ff0f6e3ae491592370e8251c44b5930d13511ede07f882b13ba03fc41587732b260e943db89ad261a25b450082e10c2a194c685482b87aa0f5ca4048058ee639ea297c563120d0f462b488a2873715cc1ec86b11c250d9eaa4952a85370f541eb845d0902119c47d9549140508362878805041a0e6c9be852f040e1db412e850502960f641e88367107a0ddc19184e10aaa20ac14d9083222a04d481a482b87b245148218135211d0d9e6098a211406119c2ce887110da20ac42d87f9264a0d9c4cf483d840e20f41a49567080e4d6241ec76d0aaa4ab443688710ff220f44c986ed04864e8443f89b0907b216c4158c130eda4ab4436886f0ff220ec44e8367131e119ca3887410e250d9e60983d707b21bb499f8243290a22ac9d087550eb64a4416a860900ca0a5c17881ed24da14dc1b343d1840e1db44f889e507a24ab4438886d11521fe441e885724160d244c686ed04864e844d4887fa5220a5c17894b490af0ddc14d83230d2635f2297c3bd02961eb429788e513e255bc41ec3d11d2e4a0c1a4837b131a1bb44d4452f82961eb42978857107a23ec74b928306920dec46d86ed11bd215e0a587ad0a5e215c3b6801d0b8e5004240887310f21e9c408922910ce471ca4e809f00ca0ddc1bd832306321384a4b890f05fa53a242bc98511ae1db4a00848110f23dd44088349293a257c1bd88568a5f0ef429748578dda258a3d6c01d0b8e084403f91cf29d11bb61c682fd063114be79791a9094b01fc14a43d18a7214fc2ac89e71612245a1cdc39b125a0824494839b041a27cc2828a23148620140a584bf14823cbc30a84a50dda23fc6de9207140a304c4c4439b93e614145118a43100a0f441cd852e87a320145218773041a27cc2828a2302960f641e886ed11fe500443888731152224ca0c869309d214e43d68a412b8247da3d6c5631312505c52046ed948600742e3821100fe473c4d083490ac6096c797829287a327cc1cdc6151481083610689f3041a290c2828a230d7220143b9895b0296186c1e8892d040214bc1a6834b0ac6030c4d0898904260574a18839b0e222814315c65529f514be10086b907aa0f5c9b395751bf2281447f845d2a910f460a5850514461ae4104839b12b6186c1d18f4b016613849e9847307a20d349b4439b92b6186c00e801511fe0204aba91cf06962682106c8050a0a052c00e85bf0b8e00543b6852f04124ee4106894912ae252c377853f0c5625041cd808111a6473c240893518b2250c9be8c1306922f9c7ba439b9282252435c820907aa0f5c376839b10da165422e84672a92250a1cdc94112921ae42c18857073624d40ae87111286119ca4181cf03aa3ae2388c3d507ae304caa48d4129150e6e42b83d507ae0ec41cd46ed8b060f541eb8ebd239e117449a8595076221c4436885b073721f49b1864f2902250a106d3b9041a28b429f89f10eda0e6c06192970d6f21cc4498433947a186423f82e7122619ba1cdc3bd07361c4451e889708fe4c22106d3b90eda160c28285bf0b8e21fc30d862b0d6e0d341a5856301864ac4106874d241a10cc4ce895f1326265437686530d721bbc9fb46b78336052c25f92510186129610383d507b252cc8a3904508ba043409793691bf21eb435b84a490ff0824448887f040e24a67b080c291230d341a5856301864ac4106874d241a263243fc50513ca4ee43b686b913ce14fc956887111521b7430b89ee8a5f20142978917120624a479c8505123a1db40a5861b1432030c43f88911152506436e86930696242ca7083d094330d3478a892690ff240c2b189070dda249a297cdb10a5d1c464f890c3147a1864376452f900a1564282852f13e228844ab87111406304c4c2937d05b24a0a388c5590eda0804956886d107621c4415846707c64cac4c2856329224a0c140827f24d914be2828805029614bc2ac876d0402)) (q (ReplayFast.packedGroup 6 0xe5c1ec83d7196e164c2bb83951412304c9b289f5280a03fc2484397872e477c4b84397872e066c3d28571141a14e423c859510da20ec1ec83d7196e282491b924113ea10cc47543fd8de2081c1fe43af875e1dc441e441999c20a6c20c83d92376228c29c84610a5e1adc21d807b03da0784970812707aa040cae1875b29151ade04f8859018607fc1bc834d2aed14be230843b0832228c29c807b02f60f648dd92e1053614bc04f885901861dd40ff83791b321f0c40c921f129e20243a483c701f20d244cc88ab294914be21d841900f607b40f088a325c2049c2e883d507b203f4ae1851500fe05d43a682f7128e485c7d4948f1b95118621d8419114614e403d81ed07b246ec970829b1246118429789030e921adc245474980fe4e52230c3d507ae11742308455123114be3b9859510e221cc4548893124e3ce430b86dd24220d34297443b88320f648dd81270876246c1ed843b07b210648dd891688a31e3c037443b883201ec0f692e107aa0f5c21d845d08aa3c34ad488f488770a6c21d87750f6d10ee20c88a30a7201ec0bd92e1079e030c0ff8379087604a494e88f527b2029ca138a328877106445181270ba2523c21bc3a50645106620c843b086e11443a4848f1826117414d812710620f6c47589710f56284a418c9ef12d623943d5c771256d1d26093848913ba0f6c4fa44518e9210dc2a584190876049c21a840f1e5e0f541eb859f22de46142008b2b13c110de3a48127086e14e42a187a50752246a21bc41908ba1d24379858508760ebc14d8451086e158c06183a11e72241ca5d89190912233c49389170ee20b8c30a865310611146093891b0ae20e9c3d2443788321d2421d843708a210ec3a48869118e14241ed89e488a315c43d5845d07ae0f6428483db165627946098489093225ac4729183085248a221bc3db122d106621d877f19e6106429c843b0e921bcc2c283af0536049c1ea83d707b2114460985630eea2804284840f2456287c9b0882f0d7245b48bd84371101114620c8981083210ec97d8927083214e421d87490536218406183790eea06141ea83d708a2552450094bb08be27ba228c0c311f246a422844198a721d2414d812707aa0f5c3b884190b2e215c327865108a627d22cbc29b024e0f541ec859690af1bcc2c283af07aa0f5c43e8863111a27d4609954912e24f14475441985361dc429c843b25f61d243798585075e0f541eb83d910ae3ce443f888110c620bc48c88c70832247243fc3d507ae193c32884531231215e21d885701862186399923e87370e6c8044859804600549ea80b690af0a6c29c8749030a1bcc09385d1077a07fc1bc88570e66523c42c87fd101e0d949769553052e0bac17391a90692234c9d088da90b30de437983d910b1215e1ea83d72a920de40ff85390e920a6c42b809f1b321ed490f8861101248ac46395530692535a42bc43b04320de414d87710a721d24379858b024e17441ec8733291e215c978880f10b31ef441792a70a3a04a4265905490af0f5c1ea95490a720ebc2e685c705c253ac081933903f203243b3896d0d6a20f632888628e93049c50483db13cd195624c94a88b2f1ae435d8b3e8877195414d812707aa0f5c1ec843b107a165c5098a331456216450f84950831165e21d883d18263ddc1d7829b0b2e16143798857237225f49f688f50e920b8c23e889320c627aa42bc6f30b0a304c7bb83af05360f541eb853d08f2165443a88571102193c24a845290af1ae435d94b92366432a2cbc1271412289c4bb88f10a9e11e4171865310fd10ee7bb812710ae158c2cb865108c610ec5048a2712ee23c42a782e310ff0814a9b48579eee049c42b843b1412289c51588f10a9e118410382eb2a6d19567bb81270d6e20f432a887f0ac6032442b843b1412289c515891f0a9e1184103818106f24aa499e82e7013e4c7c4a5487f9eee049c2cb8651087628245138977123e4f5406182e12551165e5198a2b130211842cb46558d6e20f43ff887f0ca219544c0487f8b123ddc1d7829b024e10ec5048a27145625dc2a7846128ee21b443a87e110fe22041d080c305c24a0c1ac8dd891230b841a4920890ff0f541ec86b90d7652da3ffc6b70ffd10ee43f853d08c210ea43fc3af0536049c8dc95a31419215e3a08651146628ac1038461030a3ae241ecf77075e0a6c09389f513fa28044fc858310b211e429d86f329ae165435d887110ea2204454865312da158c1a494890cc6387a35bc12707aa0f6424fc82b0eb6570a219c0ff10550f4609383d507b22f521cdc4c7201d0d9e7d084011f610a6e4f8812707b62852106c77f2a9d049e10687b7024e0d9c47d850f146a27c414d877b2b2621cc4498a3d122626421b3c3670b7e049c2e389f107aa0e6c4ab807f0c4a4fe21cdc1270a1e28d43bd89f105361adcac94367824e143c51a89f105361decac98873112621c442d82070a0a28841cd83670866255a1b3c07f06ce2614184862b1056280a1b3cc1311560d9a1cdc12711f64f1c51e436794064c944cf4127841a0e6c28283670a1e0f444f28891024e083401180150d6220f2093c12706ce143c1e88505041a084424f807f0296473a24fc9e512921edc1a68f15143d049e1b3850f07a214144f28891041a264c35d887f10ae23fc24f807f1292186c093834b12e6) (q (ReplayFast.packedGroup 6 0x13c427681d509324e94968406b804601ac061822b06be304c1e183c111a623a42858513050209fc47688f507c6442c9a3422b8456119e289802284570d7c609806b07860f0406180230da62aac11593c71402142cadc84668457304c0618aab004623a447a88f90a1656e4a3f88ed0456236a1afd1a300d70f0c1e083bd0186008c03592cf06be142c28985cd1292250c4a7862b12611736035835f2562008c99782d913b50d7e0118513077a01ac967952b0c260d7c974875b004616fc2e686330c990d7e1de806b0c264b3c011850b0422144406483bb07860f044e080c3052e0a7c37a89491286253c4a389390b3a368c438886d1296216c3fc858d264a24d4957815d05e207ec0bd835e8deb09cc15787dc8c2701ac2df85c70c51119e4ce8a332706287a115d38f264901ae03f825d0046270406186d30b7e173428984670f5a0a2c0b691ad294a28dc192831106a21fdc3e6864d00d611cca458f97212600bc11544678046144c1e8cc1326dd0866986806b2b2d030e37a802307a24fc4061825d00fe119c4f780230a2627ac103851113c20f6428580d90da60f54a58947f25ce21cc44982191ef64404038879f111250f4335421993ca0f6424c821913ce4aa41bd8917237627ca233c3d1139a008c37a807f0a264fc406189ef05c24dbc4b543d180461b4c472937d07a24f1c4f743d18046144c4f5851113c2239410283d125ce0ddc309806507b20f5c23389f306f60dfc4d48917028632dc2ba927a88cf239410283d10ef616741ec846713ce4a7c8dd874888cf21b441d88e507a2119c4b5924113dd184e472820307a21dec2ce861310e627743d38c1310ce25aa37ac0230a261bd4011801d002a2394040894113d627144e880230a2227841a3898d255e057417e958113521d2695489168deb1bd40118941131a0d1c35b46f58046144c17d80230d8a16fc2e3894113d64abc99782072562304c17e89dd135227bc31482e708da18cc973837b13e50bee17d80c28d6f4fc4061467b855e0c6a331c3d507ae1174234847f2a9227f220cc653083118ce3be92588c270304237926129a1182e94690808b2f38946fe456390ce4cd4461452f8fea1f2228dc7570e69126e263943288c3470c433443b87aa0f5c4e54419846a0b1a1e8c48107b90e5e3b692ac85f74fc4011429b8f0a0e2495c423b870e505210cc9e509324a7a107c42f098e401a093c6bb06921b62011c023072e0f6c4f7407ba2723fb2011c39708320f5c1ec82190046338403d88a31a7626cc2a1843b20b2442488a872f05620c5424d90fb21aa0bec873407b8a72008c10c839707b21cb43dd807b0286106409383d50aee167c0ba89d7135101ee094829b0ee210641ec92e1237601ec4db890f02f607840f6847923d2027c05388df02ea03f2011c2190476083c670872d19c2083c19283d907ae32dc1db83970536049c3dd802307a215dc1d080c3069243dc26390f087a30a6c1eb8395247e030c1a4859f19d9008e09385d10046171c00a81bd0aee02dc2c5850901fe1b443b3420f87b20f5c65b8397024e17442df820f0d6628bc21d420f87ae34ec1cb83d907a20e44107905905620c541e9420f87220f641eb8cb70a861574230891f0efe083c0c58bd303890f4637e83d907ae32dc21d84610efe0e5439a423b87b20f5c65b8219072e16fc2e683d10c9a1bf41ca823b0e6a1dfc230843b87b210ce88e84c7222908ee1cb83d90f760f5c65b812707aa050c2bb823b0b3e05d44eb898c87a3049c2e885bf0d6617440938391072e0f5c1ec948f1a760ac49bb83d32a2e242c18a855d20b108ee1ca8dc68433338411d83d90d6a049c1ea82192b8508ee14d8771072e10641eb83d90476338421d847907a2153c2ca8517196e46ec03d887110de243c0bd88a9243e080428d8433079e50740d58f530186237c04f812905ce4ccc49c451b88320a6c3b886dd0c2a4a7a219c3bf0f6d0f4667083a504760f4414d87710476338420c843b08f20e5c230859510e222a41e780c305c20bac1d6886d0b061c2c1eb83d90a5e1b5c36c86130cc6182c1df887d086645948ab851b0cf618cc46586f48867049c2e883d707b215dca47843322b6459c8ef851b12ed14be11d81270d2614bcabf85768a5f1a4c11d8ce1024e0f541ec87350e9a570a24fc7550e6910ee4db843b0ac6030c4be93d505c623d2230c54f0a86289a21dc2eb294a494c47a44338832237c3ff89628477338410cc219072e10641ed89a8843308649bb82b1047508661ca923f01860b84175843b0432316c46b4219a5c2086464784610202040c064843288c30e5c2cf83db165510ee1ca86fd0efe008c00a80b70562495c1e981eb08761cd49ba831501f24a6221dc395247e0ac492b8023002a02dc2cf9395086603fc9b2443380fe24521cbc4190536049c2cb89af23de285c5098771086628341ca923f01860e5c17582e111d6494c4b84397893e0f641eb8cb714120e5c48d854b0876193c329936512e110ee91f80c3075a10ec2cf8460893f11d44f044618b0a0f5c1ec9107221a146c317443b8b0a0f5c1ec9109222a146c212862e8867049c20c89af23de285c509829b0ee20e5c48d83d907ae32dc50483d50b26201423c886d107610cc4b89237248227d424f88ea8867049c20c89af23de285c509829b0ee2) (ReplayFast.packedGroup 6 0x24bc82092e5101a1cb439188930dea25ec2d4845d0cda25a237ac4790d83155c97146b78c5625fc35b88d5044a01fc14546b784ba2414114822707a625840c0951b12ca07fc331877901b20baca4e880f101a1ef44499569014e11f4a0e8fc51fbe06942ae94510cd518ae4bf86632a3625943bc83a90c562354175949d101e20343d488930d6e546c4b282eb044a089c15a809f08fa19aca5380e88d6f546c4b2897f11aa0bac3bc949d101a224c112892f165e11f4335462b875218aa331d51b12ca08a4113837707a625841bc89050cab050c18c462b8166537a309c97f2a362594114822703c24bbc4b0821512f6184c1bc82091209184ea8d89650d6225bc10489050aa647dc10888d48ba3089c2df95690569171e11290b08b7f4f542e743339cd60cca29bc2010ab221e41cb4219832e0862278c229044e0e441e9448d927624bc4a8893712020de493e446b802a0844235807525d64c9c9c8446b802a040496080c7264d119e38b87370e29118600a884088771184a0144398cbe549a1f1c5fb051249ca1ecc4f51a310f5637086e50ec90f460de809126250f1668c818924190d7e26784c922890bee8869113206222c4840426b84d610b4212910884d7441c213910e84573fcc8af819f2099086611482270e0e0dd20bfd56929bd01ae45f9550804b14dc29886fb0afd008eac195732ba6296a00ec40308023e6a00ac0230a2600749be801500d60b9c01294a50456253a035c01d00461bd4011851302fe00744fe806b00460f54285948d143505fe012937d003a0054035843b10560f449f680ff147230441e2892306f602cc9c64025a6fa007400a8023004a0bac28988f4804b00549be8779003a01ac23383d127da27ac47a93d90406567c0bf880d1126102c337401d80462744012859307a20054035802307aa00749ac83d905d60ddc60988e509260d7ca5986e726a5009600a802505f60b9c00e402580461adc00e821904d6304c012807f128509ae00a82e10b7e25b441580ff2b2d08662c9826b00390096035859307a24d641bb85bf0b8e0f54012862928d62502012c0230ba200942df8295051608643738243140d09ae00a82e1077a0f8c0328439004624544b582950a221b9c135897087c7005417083bd00d6008c1ea8439122a25ac285807f1f0e0f8c4b94439819210d403585bf0b8e0f5424592c100fe18a4a598940803b005403586c1003a18aa1eec5e107bd0d7e1af843887a30f4400a801d13d50f4600a847f0906198c47a435f880613c200ed4b107b900564f7801506be007414691ad18260a5403583d5296601fc1e843d9a34618aa1ebcfef08023f9200ec02313de1b9c03583d9003a372c0ba826b80d60f5489a84c708d500760118511142500561af8953002a00742e382590b7e18a413543d188ce123200ac015004623e44f789d100460f442898a3287a30f541eb83d10c55005600a801d01b202044a9861300d619544e28f728deb144c4f546558c26005400e80d90102171c03585bf07aa3e1c20086291f2110e603583d508723e1a309c61312a518ae03585cc8c27019400e835f0b8e09642df83d513de18a475a826927f117363bd87c48ac71dec31544f180d60f54204912c89373e1c2008f908933100c205913288730ffc7c5435fa6fa27bc1af83d507b20bdc21c806b00460f541ec851102ea284c9b08dcb225e1b9c20091468873008c1eb83d9196e26ec2898a3308720ddc1bd837914824aac493443980d60f541eb93592416117421c853919b50d7e0ae802300d6144c2888a33142656041af9511124d11ae03583d507b244bc2018f8c86bf05740118b8b2b02552a061c6bd0ca901ae011851326fa01ac06183d508d628cc3bc93ed093623d4101848327b24de44a7835f0cde182488293f909260194609897d0ac608d4146435f8046144c235849b11ea4f6451980c309064df41018511141a142c50d806b112e13c43d48a2701da1264032835e893711ac011851314664fb49be87790a2228341ec850b143601ac06185bf0b8e198c24d866f09e2289c24c835f222e01fc31444f191322044447889d0046144c519937d00d60f5c1ec8cb7136e4b944918b0925f214e451c837b1c59126e011851308d628cc03580c307aa182430c93f900fe253a235c0230a220f64285937d00d6030c1ea83d70ef611ac24d93f906be275c304845d2b2621cc44984f11056032ca9f864f0cde284c9b08927196e4aa44dd44f180d6030c1ea849b13ae008c276c5130929126e2358c130046144403585bf0b8e0f640ba849b0c1218a4373807f0f76284c4758dbd12e1126e0b7846b26fa081c011851300d6030c1ea910508ba126c03f882b0e22193cab6937d12a60d1c4ce449b8186008c289806b07aa1254882446ba6fa1dec01185130a1601ac06183d50872564c439889308d6287c4fb86510cde182430c910527f2252403f849288d7008c288806b01860f541ec846b13ea126c4eb910502ea4d2224dd203004511ae03580c30872008c28983d507c6122c87f443d8cea00f424d43d188ba552421c435f80d6030c1ea83d91ef6100c880422b80fe0f42035d37d00d6030c115835f18262ce41e183c1004627041eb83d905ca250c28585130a2211ac06089a51292253c4a3873b18b2167449a886d0d8a20ec21e87450e82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de422e87c30a724dd2147c22500fe0a3a196c32b0b7e173c114822707a6348c49b837912750cae12e822510720b062e085c90c510afe10c82d908d90aee0c0941c84cb174410c8265139e274c3a486530e2a24ec38b847925ea182469142658452089c2e783d305761c4413283790d6d099611482270b9e0f4c15d87110ef61d242c1826508de08641d98225121a249423c835706b2194c17090ad0c5e0cac96a426585820afc13289ce85830afc2e8898b05821c5449d42c18b9219b474c8d22857f0aec2378229044e173c1e982190766089438885830e921dec15f890d121224941ac865308f251fc436887d0d6a0cfa15fc229044e173c1e982bb0e221dec3a4821906f226e432982e108f24b4a15dc3450e6e0aec48485d11316086415f899a85771cdc11482270b9e0f4c15d890d058217444d142c18452089c2e783d3043226e415fc2e10de90aee2378219044a0afc16082bb21610b061148225057e42f4237835b0e6e0b043a4817f29be16fc04f89110e2e274c0d592210b550b061148225057e42f4237835d06b61cdc2e3877b044a385c09f87490b06173c10c83b305c20b640bf94df013e254449286690aae06ac86387b5233e1d9a15fc46f0e6e1d2432a8219057e0b042c183b306b61cec1964749840e081410089110b7e233239dc77b0ee61ddc4e9929b14751cde1a2846f0452089c2e783d304320ecc11289b51242265c0c0865502fe16fc4e78a3124fa07fc3bc865305c200a485882bf06591c5e2ab89108e2b086448889d30402194c16e944488df173c237923b02fd11be38b8219056e11bc488893b139e274c10090410ca65112237c22729be027c38b87150432089439d8737040e0de4492846f1202194c23c90792156098496a473b8e2e1c5410c82b7044e248443d837921a11c5e38a8219044e1c5c4e7892106f243441708a308e2f1c540bf85cf043208a4112822729be027c38b891113a6060410086530eee155c23c92f523d21824094828f01f2437c39683208e2f027c10c82250e6e0de449282e108f21c5c07c828a8e6f1dec10c822721a20b8449281810aae206238ac229044e173c1e9890d136a08a411385cf07a6268c35bc2010452089c2e783d3043226e42ab93228cdb08a411287de8cab08641148225044e435c87182b92179189e0148ec08afb08a432a454d88f64f3c2cd4471831a08246f0446f84320adc16c88d129be02cc480446d85ba274a1a2c229044a4a42194c76d0b39099694d8328843308641128227261e0992197d29112650ca611483cf274e1e82132c265043215f42a6849084cb086423882650dbe11b4336846f11ed0996238821904ca15f41148225044e1b7ca1282cf0eb6193c3a7875711ee02e40f681e5068a0dd490b877711c2081c46e88d90b06189c19783a511fa0ca41d188cc86531bc410383b10b060604457855910da204c3fc879706520d8a197c3b104520894113911f21b20cbc862462791c2237447383770d6e0deca6f88fd28b24be465f88ee84cb189c1328219044a089ca1282cf0e9e079438a921712751c5610c8627284a1d6c1a2874f0e2a49344c54715843211c431387150e6e50943ab87610e9e0eec2e08d23137e558c62c850b13911cdea128227044a0b3c0f293d68e2b50941138225059e07943a7857d242e270a313c471040a0864313871505d64b9c10c84710c4e1c5417587178452089c872835721a51c563bd857d0cda1c541bb837b06f228fc49294df284a516432792f9197e28a238ad4250eb60d144cd9359069228ec28589ed18b22872313c21908e2189c1148225044e509416787572a0a26e2336c57d13fd189e10282eb25ce15f41bb866d1356537c04f924288e3153410c857d13f628c432885890452089411386df284a0b3c479846d0eb61d3c3ab80b903da07941a28375132e26d42389217139d11c61d88229044a089c17587790406439486990b5065f0d6c196c35d065a0cbc9224265843215f436f826508e211b447b846f13fd11c62e085c904ba08943148c0e84cb086436f825d0a9a15f411289fb146223cc174846d2436420485a8c0f00ca09943138dd12546273a236c54d043215f4238846d11e511c62a682190afa121423889fa8e2324841bc89b48d6f238446e8379119911b623688e68cdb08a4113836d06de07b43ab8c788cc7151c463461386f652722bec0d50cbe31e22b7c5c1044a1724696454d844e089410c82cf284a07943a793bb0dbe4f242a6856f0b9d153610c86df044a4eec11394250e9e0b3c0f293c90a9a15942e7454d84321b7c11293bb044e50943a782cf03ca15349e495690afa089c39982b48a9b123c2a643af8d720eba2a6d2fb0b9d06be15a809f035d086610c861304520e9418d45378df61cd210cc9872a362594331890506fe07fc30982290a6e502440787bd0cda0c8409486b712c208644ba854d21711adea8d896506fe07fc0c081a5013e537a336c9870cc6241429b8613071a2584a8d896503fe502440787bd04520c7c0948561254d14de3318905130e184c114831b063e0e344b081810252546c4b2837f03fe08a4112814b252225bc4ae855f069206a44c187bf0a6e144c4bd46638c2608a41d181430641184e30985ce8c5715347794613874a18ac482897f0cc6184ca8d89650452089c1e989610d6e) (ReplayFast.packedGroup 6 0x3d7a2c8c0872599163e0438fda8b1b021c344458b810e4f72029c08700a515e6043926e89c7021c8f941b7810e06da26dc087106112be04391da822f021c08b43e3810e1d920fdc08703f5088e77491911edd08763b494c083ef0604378813283d307fc1bc84af254d0446043805f07f1021e088842f010d04460f48e33125a044404384251b5d07a6043858d0b2235b42128d68822335cc0f48087022210947854111922204420f4c08703ee10946b9891703d224820fbc5e103d23dfa088c69d0bba34740f4803b010e109408883df102e1e446b981f71a3e3972088c087084a10bc088821d04de24c2088c11103ef021c212858d0b2235b46f54111822207a62c8858f03d2357c04383ff0b1a10946b68ed6822316442c689090b5a35b40438e79097e134c2128da51e15021e08880870d3a349c27185910b1e07a46af84011d0a358a088c925125a36d448485ad0222135478889111e3a22c46f84111925a36d40f489111e3a134c2f0803b1d4e07dc3ae92950da63f3c7888df31d060d04487811107c60c9c7114087810e07a42c5858f02ea145425f89090b5a138426a822321663622111d0b31251021e36981e9121216b426d851102ea021c24b82230992247c2718e2e844737346da84c71265021e0f4875d0ea2136c0ba85110dd61b4c2c8858f1abe07dc2c685791be612dc25a83410212007c33985cb07c6108c3f58dcd1b4236a46da89231b1e36bc2718223064e013c69f8d65006e021a3f5c5910b1e07a46af803b2b623bc478e8eb71d2a38dc78584e304460c9c0278d8305f2021e04387ea8af324242d6858b0b1a3cb46dd85e1113e00ec269870b0af23eca26dc1e9121216b426d86e70d3a17740ba8d01124e3dfc2718d731ae210a477d493389c619d469f8037246124c67508e331ab524be02a828925f924b60ba81e8925717142de862889c734240f4c9090b5a07dc0f4892b09c605e2495c9090b5a07dc2c5858d2b0215da2bcc19b0af124a670390771bed249e48485ad1efe3c4426d8df31e3a248474149258b16164424549238b1e16346ce4263805e098c6c949218bc2521a48fcdb51e3a4294788491d805e0124131806e922324242d684e11221246e2fd86289233386421149178b1e163473e8d851df5245630a861915c123fe47f8b1a92270d3461249118dce4a52487c6730cea19dc9388e86921b21cc3d388f69217005c04049099ae6109c2c58591085a3b2a483c3a703891bde25d86830dee1cd2482c5551c3d240e2b293748f8733e43e148ff96022c1247ec6bd295123e60bf88ff11f20e9447e48f991fe05fc1d183a5120624ac47c8a3e920705fc1cc83a513b123fe38585ce91f711ec2aa92e291f31de40bf8377043211f4053925e865f08a4112832e91ef081407548f583fa158476d48f38aae389a478c3a502fd23be05387aa80bf017c78348ed8eee4bca475c0a724291c1e0cb8707071a53723c0c1970e0e503c25c8370873b1e04358839c91d3082493f81c091cf034c013456d874e06342b68b8c8ad70814545437586ea07ec16492c888e315ac23848e5a716474c7b348038bc609ec71d880280030004003813091c300f413c8e0d1141237e2e485fb0bf2018c013453f8dde14fc43e886d072d23763ad874f0dd521de2aa887691b748e483148d98bf60a2431444578bfa55ea00ac01508ad235e00a93be91ab005452448d3802a2a52077c01501dd234600a8cf08b0300542c048cf802a5632306c0150c191b1e00a86c6832b00540ca43ab802a0eaa466c0151ed9232e00a937e8d7f005435f414d802a0532464c0152a51231e00a932c917f005490e48b9802a377a457c0152a7122ae00a954291470054a7a4899802a542a447c0151cad222600a88c89103005478c487f802a4baa434c0152815219e00a92be90c70054a064861802a4af242cc01527d5215e00a93448277005409d4659802a1962420c015264d20f600a9204836f00540db483b802a22e2418c015246920ae00a92128df3005437c4805802a46fa3ffc01523791fd600a91c0804f005401345d7802a175a3efc61528310cce40588070fe61fe419947dda3aa4e8c57e95c68f8b19dca1947c3827e37fc1378dda83e307bc0f843d384020f4a3dfc201138d1ede1758e768c271dbc309462b86fe18aa3dac653283d127635d849c857f0afcaef47ad872a4d923d5c37f1dcd1e9612f8e24810700f404147a18406563a3cbc0d129991e3e2f48c2a86b30d647b8436982420da23b0c5df2bb50646101959e82c305845124073832201ca3a4c77b134d1cee0148db28e6f00a473047178052349238ac0291e2d1c460148f128deb00a471046b780523a0235ac0291d4919b60148e408cd300a46f74655805235aa317c0291de917460148f0e8b8f00a478d45bf80523b622bec015056e0864959448d86fa2eca237c201253911b6102942087a71db49cb43b3a3ba4e221c1d5b70b450d763ba94ca86b71a0c1c1435984f2406a1abc55d20f90cae2cb907120f609b47ac428f874605fa132c0cb239905fe2be817f04ca0a3c11485cf0efe0caa147c28f1a462404196c22510710a3e0bf85cf04ca1dfc114828f0657537c195946f26e90cae07c856e851f0cb419585bf0b9e09943bf8229044e0f4c10c82b729be027c14789372bbe24ec4a8848d0302)) (q (ReplayFast.packedGroup 6 0x1a5e2c393b4847f07f434b421f843e08fa107c425041d2c062658fce9583151c5604859a9b6216257ec4d728d11e66815907b0f3243da57bd1d327152b6617285cc939b273488384291fb10c061808318854f063c1534913922630341a58c64957f4ebc55f443b890210ea55fcabf16d92b3e8b184d320992afe52d82df16792ade81f84d322852a7e5c98b990f7e2b5a0d8c1b105b60b945e4490b807e1fb405b4369863e0da419147ed801e242a179c2f30fda357254acc6f0eda31d2402c34129b62012518ca31137710b44dd4a8f9f1609d48464a8b91124b02543c27722812a0619e834304521b22463d4db118d292689884031f1d290e5cb8b4f16d90a9e0bf82a706e5048609081fa84db04fc13682671a1909a609f8e4f04d23452130c13f04c2099c6ea460f8c1e04fa520cad3170e0dfc5b44a3f961a0d2c57b43d3946627644f794f707a628f251cc42f1fa928ce51c8a32947b2d6c5a4834916c928ee0ff95671c061ae45a84a3995b20dfc1bc8b66946b0ffc8644a3395c62b3c56847b986060db21b8c1ff0ede1ee2186ccd118760dec63042a7854e0c341b84a31a2fa10a48054a2f86f230e2516c5550eda49d4a5e4a2b9dfa002a514c76d0e1e166a4ddc42f1375289e17891ea944b10048a549a193420f8a4f9c37d07a51e962cb907b1eb609a483945978b2e1e9413a82731ed5183e3078e4e9247026420e428792460a1c4f9425780ba095a511c37f26b128865108a23212a09e47cd4a2384f60a147ae4a21a256422413e8f84943f051c09c8026943b162c25d4a1b924a026443f4a19876e2862215d38b085515e609f857881ef00fc07b8026943305ac4a54a17832a14c204ec1eb013a201250ac53d0aae2b6a365c5550d950026004800a80e7009c44380729427065463e4a0d803e221a504c4252009281e1968944940b3e3c8a5827d211d280e17e93189403155c2a78ad693ff1dd4ace49fd973e152c56e49fb84464fba4fcc67f0d651b2e2b08adc8c0f1b2c30349f7a18244fc2178fec93eb3f5421790ee93e7420485a826121dd27c64ec89ef0f7e53da4f7cae1159a0d2456849ebab6a10242038f9093cf16e42e286b293cb052c45f49e396d254345c049e196d217345c049dd802e094a4edcbab2a1a2dda4a9c05f12a607ea4eccb5916ee0d245d849d38422228c94c49d19a1a102c736406380c6232a4e7d085080241fa346c68d0635273621784251fad272e01d901293931b2498c49c781aa551c4dfc49527a1256693f91cf137d25363b9928f280124de49b8959129a0f4c48049c58c76227a4e1c7730ed2339a4e0c09108b526fe2fd85ac9147051c451498f86922ed24b4c2cb051521a617f886281ef1ffc4b440ab81e203dc01f88690156263a4ddc425200512f62c584bc93733b8ca4983ff213126de3439262936b017c1fd49b193621a240cc420b8416070a4d9c6bb19c526c607d80f303f526be0f28703239d26b636483e2810f0bf404348cd802e23324d5cf4708163ff24d4c05f07ed07465b48b8703a22e024d3cb6926b22e024d2c57904b1247e267891e9347247c26991948e0318ec38085d6919b003446649a1a3fe1b2c2eb499f8ffe4c5a4cec2050ad61cfc681499b951e2adc1a48a8093333efc2058f40932f162c9314995899e134c8a64993899a410a4c8c45707f11b2636686c90bad263e3ff81fa8c8b19141f1498d8a1e12524c5c82b063d26262e586d0930f1dc43b98c9e926b4244200908a81df03bc49a49858e421cac1f1498383ca07cc381817893033d0c2018fe492ff079c0fc810492fb08240e0497ba3ce4584200914e92ef436c87049758d7e1baa4b0c16d02e607ea00ec01d12c125cea4d8fe892e30f3495c81e526d525be8928425224d25b639a87550c0e1be24b5c17f03da07940a681c092d3063c0fd48cd803223324b2c5031a31258e0f681e5038906e60dc81b503f525868a9840b1f29257e1dd82cb0bf62572186c30d0bad24f601f81e5127a15f24aec62512b71afc26d49578e4619fa4a9c4fd07ed085e10b8102929f53c4440494b82de05dc0fd4949a9fe12ba4a3c8cb03f5250e08c802692830edc1818689004d24ee53f8aa706922a3249cc0ff09b524d6a2b831e92672a7c16f8c4a9263313c1a48c1692474234877825f217d0a1e133827320e906c65368a8d05b229620c9c287079505c6289862c82d7064c0c7802680a7010c0b581710d12248c05b81b100a524b62f3944c925312042e6492783ca4cc2492c3b902ba07ea34ec3bb02be082434e885102f201f446547038272051c2be44178b4644ea08ac4170e06045422d42a98552064c9a8492391f21a240218857016d08762af821c80bb017402c81fa924307b491291af0cae1162202c40b04fa39e2037c04b050a1014016806e902f134c73c45b387ba205c3c8924f0b6648c23f3c5ff0fce4e2a48fc91f09821334834491fa0ce41b248bd1ed1b152446378837d13c5243e06086512a6520ee41d927686eb4b7c3594087810e0dd202fc08700bd115e043845687ab021c1ea4909810e55c2464c0872a99151604385449003021c4004767810e1d9a44fc08723b121260438a869063021c42447eb810e2afa3b2c0871e551d7604395208ea3021cab1469d810e2322344c0872a391a1e04386868cff021c33f45ad810e) (q (ReplayFast.packedGroup 6 0x2a941738a8c9cc34a943238bca9cbb133c82c4a9d9892322c1758a9c962b089c12382cb12b5153e2ae854f16290ece1d984792b75395e432939d0bd61764acb845a9b1f02bc05a80269a171c6439186a51c4921ee11a813f1b1d1d2652c8b6905d62e0a16cc87b05b21d24a804b29abc62ca4685420b8416032c3f44e4188aa114c0698f9c9c770ba41728c509c6f4a947b3826d25160b3a719c90908725722717ce2f25ba443a717c431085a3f6259bc1ed03ca07024f9c9f3166d38b67d59081222209f47bc4b498afa4742517c863263923fe04a888686ab23fc5178b4906aa0df447f4e2798a2329c1bf8b16942b4e2c129825500b2116a32bc6570eda1ddc67448e7819e239a28dc74f0a3527f650a89fc893f1d3424f4d6da58e35b2506c4b524c6283429a4e258af2233a107c42f084a083a711d3b31ff138862fb87668467178ca328232841f083c8004e1982fe192c70bc6f90e69384e7a28e13081641ac0ce90109c2b2aa423e8ca6933306840d189989c273e6420591689c1b4f8c5d74e078aba156c5714b2d8ab615742a18b2c945f28bc62a4e038ab6157458d4dfda332131c8c94d0babc6342a6fbd01108524612594c5430aba2ca26f9c123204137c605380e89bdf3eec214904a9bdb1a8c38c8457119d37ae01b8fc88ebf1d543ad875f1341378644389ba86df0bf4501875506dd215e42b926a9bbf09e414290a69b6336c44744affa2f23e9219ccb8116ba2e1c19c8ad294870f6c55f49319262328251fc7bb122527be51f89ee9227244c5214a3f947e0d341a38afe95f32be41a48b18999f31846108349199d376e6e38db29bb308548e74dcd807600c47a8411180be07ec08880cf004d36ce1d18db29b8f050c6d84dbb8d9248326dacb69170a2d345c38ad313662dea6d9c14311d136c605a80af0ffe49aa6d7d04d212604d48ae49b587f626d400b81989b530fd41fb85c30479369628383f69b433f5421890f28937450c2178ff08933126424d4d9d8d2a296a692c0a72b391c3e8e68d2501a60fea1cbc76d0e1e0e5a4cacc950ae91906320920e82cf059c4ca4305860a0e3418d468d8d1a33224e0c08b1381364e7bc9081080a44425a8c09b16a126560699268932726544c99046867f1554514409d867e0cf436481f30c7a02726a5c09503f532066408d4b1fa52cd616f83491669147e34480b6836306c428f46878d0e12d2664c31b19920c8a28fc51f14b1363e09e81b69b1309cc13f8f629b0b2bbc5e1837917a1360e2b290f28a5f0d4c297822e84af15e412b4d719ece35c26becd1912cd294e5298a628f4b4c841544597a1023de413c90ee86570cac3d28597272535ce2c785d686871b241a14d71a85e0fd47938601068535a632f8d689ad7296423d8b809ad3035416b4d6387c6115c3684d5b8d920cfa69fc03100763d3a34fc11d061d0dae1b581988d331a7c2d7869895ef2bdc940405d80ba4bf2696c6532ad9349e320841f0a56113c0fd4d25911e114a2bdcba9090a298a25ec57b097a13a2691cb2118c20de461d43cba6760f2c68ed51f19c93106aeb8c409a07314c30b8c5096074f945d44a3194622c0c633837d18611c2638483fa86e30dfc1b84c418bd6196435986491a1128c6581837f06f231024ddc9bb1a0628c268ac8c924ed342e1ab8b20924706544914a09885e2822384c70908ad342639187191359340e2188ffe9a0311cc9174cf98d222782678c63d1c15339e1dc811d2785338e92880b68243247c5bb411d823a04824d1c6b10645247e48f89a28ea71c642bc882a8dd71d7c3a986ea99c351f41b582b4982f223c22d407ba27201ec2138fe6961b2c3460b4cdb84ee39e265fc4c12065323e169930e8c8b1df437546418c82191210bc0cb042d31f629084b698f300ec01b8fb698df4604214900e98b70a04139909e95d32ba48bf4c438cb2350261ccd5f28c2196c13244db89b626140bf4a87950e4232049c45508a64f440f281f3012530ce1dc86c5119130ae3258974966f2d6c1708b36984b16ec93b4b0d8c362c346384c17961a2dca609c77d12e92f9e21f8e1525852f563be8734935b0ee44d64bd3a2be402c0ce9060903b0bf440e4b51ab2a2d42574c429201920fe41f93d085b30b6457482e718852ece9d683e290b31b1442c4b8d8d9a4c022ddc5c30b7618a2599c2e916652dde619914896cf015ca924b518c8e325471442d985b22c2a5a7cb6d17320dfc56b4b4986fe30ba59fc6e10dca2324aae4b39a056132487842bf8dbe0afa599c2e715252c0e5818b2706f62c1a562c1e7038124568e4943c8bab2454599861b15bd0b6e16d85d485bb557419142db85b60b741748a7885b72ffc16d8ac4965f196416a4b2bab964ba407f864c961b186430a8b7485b3310c16c8af095d3310c16e8ae8938716e42e191e091ab093c46a42d3a85a0154a1580c905a521962e5886491af172c2de91e091ab0b2400a48d391a6109c2148fca91a73f1c218909a802b1b7c00a43ab82fe0eaa41dc63b1075049e3ba812688c313c423047df8ee21f7a430d42511ad210e36f88d4907b16ec469446988d2210a307c6df10c109b636f883c84d309b4134426184c2183a32bc77113850aa6100922c822b195c08a40cd819a0aa2481c77f12052c2601e93f28f2f056c3cb46df8dbe23e22bcc2350af1) (ReplayFast.packedGroup 6 0x24be396892e943b2de45b48ad31706194460849399482278a3afd3f518e2186c30c83471859185e5868b7f160512962ea8ad31632185c58b4121824207bc0f6875e80ff01fc252856f143a1b8c37486210c460a2c11a813f1272345250ec07f094a286e14589e98bf63a6236dc6150db5239625c831e90c73124ac544ff80fe01e4108822509fe032443189e92856557c4ec44ff80fe50b411280751112239412c91b70b8a180c50e84fe91cb01fca168225027608448f68c15023a286c4724c49a66e3ad261cd03f099244f250ec13b0422222450e4c2796fe43d260acd7723d92f5638c87231ac52b8e6338c270692335a51dcc49182a0d246464a05995231541a48c1c8f7f2e045c387bf15a516de2db91e48ebf162c3af4661844a018401344db8cc2136a4f9cc512a1a327a4f8c6e70c5927966408a04926f14b42104919a85e4cbc28a475f932e53c44db45358df614d20e8c17f0df22f520a2c75f09fd04ee09d81d100ea08440a2807901661e6e1d183aa85a73a8473041d1827602cc48c413b83a201fc288862d027507e61a08ae313b104ee0fc81d101f203c403f807900ea04ec0ae821107721a240ba82d3044a009c08e834113b21d6c8e8832d855a0c62169c07f064a08446738839065e21fa0e8c14b0f3604ee0fc82d301e201d40e8817f013e084405688410276002c08e831885a707e405880ad03a205fc4f241d182964f9c0fc809f015a02c4005832d00fe07e415682d301f203c403a80b106ee027c282850f0a22252c316817b10720e9443489f103a121a6a308c390b861724509432da53222fc2e494f30ade0afc19693812a1d12f66f984e887a70bfc4ec41f987a607cc0fc817f018e031409d929910fe0324a3e830306310f4e1088103263a07e40bf850f0a0a0f4c358848b273a518472b43d3a63a4d4c0fcc50f123212f41e980f5019207e40f9807f00f208442828511135224dc43489d9867a0d0430192ca90d308a443449378c5a0abc169883927ce18b41d281d113de4fd459889d927c20e344f9910483a352cc0e843d3923201fc25e8211124a040c22e83770a0a14444a583b5076e098451d83a507a512f628792d700fe07bc0f681eb06ee08440a585110c5a141446b89c3055e51848cd848b254a4c0441c838d074a24dc72b888909790b5e68c82d71ad254f21b5c12306d52466287821101fb03f4080436b813214ac48c40978772249408e809706d51a46680869096ff09745bf85cd18e1328630a8f68947728ec4d340fdaa4603f251dca3b1e9a4d645b78b75161a37e251dca3b170131c65868d0296ff2dfc6508c7096ff186c30b8c9e94772ea456e8b71174e185451d4b038b9a2c0a1d7c3af16fd03de078868901ed328630c8ca09e1714ac20e460ba222182c87f4a0d941a35b2712c2432775362673c908299671334260911895d31ccc6344a0994122ba262dd0eb17ae1a548ce4a8f8b06161c2c48cb28b2f165c6c48a8e950f389462d8a869c4b4444840827b21dd2b8e3ad91d090d71f4443542ab8e461c6432485eb139236ec3428e24854f007c15382aa8d971b2c7858ae2921b48644864f0b8aae2eaa6fed1971bf9377ea8c83229a1719244ad4c819bbe3ec413d8f648c3f177c30f4c2b8fee0d4259fcb3f07d5256635187190e463892497c6490e5230aa2c0c92f12b10ece8ee83b289bb13742c04b2f844a342a4d8d1d51901267e36f8b2e8caf164c32b483d8dbe20f24a1c229128503de1db80f6810f0ee404345d38ba6267a039c5d300e503ee07d89b092bf08944af48db8906236a29fc5850a7d286e1088a1a92b351744ac4941845225021bac5e906e913c627888ce8d2f0ec434b4f0782fe233a598cb3129ed15065d1854117510b6e9aa82da9df73bd40d181a11f71071e46581c697a7068487c422b84562f4a77ad0392252067c7f14ef1a26e10a47f445378efe159429b4d4b8836352c6984063a35646c403181c699cb0524126875b118d06de11a813f036d31c667285cd18e11d7e3a6875e9dd31a54a7c4b2586f25432583c205297d2bee57d8b2506922c1a773cfaf1f5922e60ae86c911713b6e29c89ba9d071dc43334a7d869a0d2c53e47639b160a42268c1f90ec64732262d1cd08aa196c1fd44c3898a1344261905e9cef0bacabc4a15a36e2f2c50a4e41a3a64e2c7204c739dee39da115ce83045529965328c73175d3b66262918709964182262d065231613148c74e7b848a39ea76bc24510cd3b2e433825a9d83146cacb4aada2a210048b4445f88ea117c23b8aac9d730b4416a82b1166d388e4738458841f388c263820f22b92d465a882b49d6f0a8473e4eb59916185c64645fd8bfa5182116d46504593a9e352888e8b0323e469485809bdb1c8c6f64e539a1a100c72949a99d3a26a2752ce371b152fd62008f8097af2f5c5fa4e37a54a38da750d54701a203541fb4e95a19e446a71bce371ece16e49fe4e87a0ba10a47e04e8586f230f2049ce2901253a0e0d081a31f7903ce07993da9d031c6439187509cfb15f41674e7b8596219a73bd1a508fa11e4551490da3aa0ad22cac90d0b2923ce4798b44962339dc643854b162139de2a1855d162539ae57080a714c538ee2cf891e98eb167c69d4ac999d231d41758ac8976716845d947ada7764f04247446188c21eb23a4c7491c76)))) (q (q (ReplayFast.packedGroup 6 0x3f46d7409780fe009410880ff012e02c40b780f1022e27641148120822f18b4a1588388163025c03f862d13f5025e09d80ff016201fc31680250422025c03a816f02ea03c40fd81630f0e142443482171892045c0cc94b3250a24fc59c88890eb9085e108832513b20cbc090c11d08d5045e04b80ff01e2084401281630a121e1c0ba813b00fe312408b812082c701fc34893e7027601fc04b816f004a145427f891900ea03fc05880f118ce153a04bc07f0c5a009410880970a12058c082939529da032c4d48ebd23f906669fa847527c1058e04b85090f0e03fc05880ad00fe18b40128211020a4e54a7680c7124e26a44a18ebd13b24a140afd3f521dd025e09d80ff016202b403f802504221454a72815f020a031c0658943076627649f3862d012e4fd44e992c51d79025e316809713d64a1207fc07f0c5a009409d821101fe099c0b7817502c61e1c284919b05ee26a4235819904d209420ccc3d30331058e07f826702de01fc31680250276145427f8163042e0ecc6074163827603fc133816f004a145427f891900fe08448cd81991d3a0eca07fc07f0c5a009409d80ff0f0e04040b7817505ee11ac0b1826918920f6c6da41638422040c0628787020205bcaac813b02ea240c20e8ced02c604ec31682f708d609a610883d282c71e1c08b8c48824330e41ad8ab6822f0f6c9fa40ff80fe009409d82110a2a057c133817509fe466c48c8e9d0766045c07f93e7076631241ed812081ff18b409d93d505ee11ac0b1862d01fe181c4674267804a0402130cc0f10b250aa128c62d020250ac1289285183628e2128d10529660a041338a34833318b4a15944f219a1d7c8884121a50a24e208bc62d0042357c27a903122224434264886281fb0ddc18c40f597262e245b68b3d171e2dec7a68562812f18b44f086172281009603f813b08ba025c2898dd1004a0eec1db826101e70b641ed8b7717262db456b8b2516bd009604b85130916009407a816f0a1603cc36f888905a503ce04b8513091600940b782111d3a03d4285807f01e61b0c58140f3812e144c245802502de084409d80f501f205d46e8850b0da601fc17b88890eba15dc59480f301f71b9437088c910562cfc32d871907a903ce48f8b7718f2446c88e9035222a17745804025812e3744289850b08ba01fc09d8211091603f4065809f015a02c4079816d00360094090811712c24abc99794c5171621640cc84b91a32093412881150bae179c4fd866105b1009624586d308ba0eec0f7826903760b6415f892b0dce499c1d78577004a10fc07d8e52875f04fc3ac81ef0a662ca47568e891e3e3cd419387ee857f0eec1ed8b7713a1006e2e4822500361b7c2b782bf07f620e49fc82d88243025c289848b019601fc22e8dd1042203f405680b101e625842858121075e3a8432f82d3179614b444f89fa875f048403f83af24b60caa1d7c9fb0243025c289848b042203f49e58211012e144c07e848b019601fc22e8dd1015a02c409d80f3022e21044b0817b02da04a404f82d9024224ac2dd88df0bce175a090c121125e15fa16cd2851821048622e8661088a0fcc090864b1a1504860908e0705b23a52090cb4f153d03ce94c88bf0b9208940bf856f057e4e0441c837727f2278a04bc07f027618b43ec83b902ba03cc03a807902ea03e407a894b012e1e1c28484890b4a167c17b8a191112248c03d87bf02422e145c18b7916fa2d7458883ae8f7f18b469d82810b9f55846fb42f78b9e281a090c5090f0e0ee44a5817500f201d4032815d064a04ec108832f1112248c3ae812105ee310448f42f7972e2e245c792a117290486192832f0a1205d40ae83b91a8234ec09085eb055627e204bc0f301ea1f640ae83b900fe04ec1088515123247b41128889182a025c3f340f38fb201fc31680f30f0e12242cf8d7113f60c94316813b01b20cbc17b866115a62dec942855d1efa446c8818a992105198607d93f885ef08440ae956b015a274c126953a81f70f6c5bb40f384221f648e7815d077201fc316813b0916145407e891901963a748f6809f015a02c408b817b05fa0c4418a93e701f619844fd82f70a56148c079851b146600743df47d988ba01fc10889a700ea05bc07c887f11221e1c244859f27ea23b43ec8c8f23aa01ea3ecd3f50c5a094c94287d908623f52476ca1d00f638cc942489190fe04ec4d380f502de01e403a807f08ba122c574854f27ce309a2a7cb8515a62e0c5bd893f169a2e0459d854f130e23b450c86bb0b06194c448487f9656167c24485090f0e04ec4d380f501f205d40b7807f0422319c1dd86df191e222415091d50eba21fc08e807b1226247ca718b3e96574f9c03f89a702de03d42458c8115d30eec36f92a5277622243238a148b9f05fc15f85cf0e5e2ba24d3c07f0c5a27ec03f813b0422269c3c3859f173a2b4c5bd93f51b6a157487992852ad60ac43258b2a973b269c284878700fe18b409d8b9d1d4212641ed8912973b04ec03f89a70f0e319a4d3c45d00fe04ec9f38c8d27ea36d44d38cf901fe2e749869284991b084424580fd27ce4f2c640c13b00fe319e1ed8c48984f18b49fa9285184d2246436887916ba2044a148891170e0f3c5b44c498c5a218c4898b7721e930465c08b3b17063d346964b038b761b8c3748283126f116c04c893703e1) (ReplayFast.packedGroup 6 0x2f3a023c7d9203e1a047aa85e7007a179411787cf0f3a3724738806d204a011c02585fb1076416ca9284ae90831be425747d9a03e40dc13a82770fb120c621f92c28feb006c4c647ef807a177c13b823126da34420dcc09111f200fc26e87ff03711fae20484070fb33d54340906e8f7f23340404681a03e1a048328dc90f7e10b403c906c8f8710bca2c8fc08f7f40dc144902501061f1c3e987db04ba006c47c8dc90f863f0415890290572214c110905b20ba42ec2fc863d0f7d1f0e340842f20c91d9622681b90ec91efe2f381b10c991a063df901f206e0a2481280830f8e1f4c12e82e11d3217b42fc905b009e36ac34090288f7f0b8431647b5a04a1e1e2ef840b04c51d7e21f94588a8b18f429091752aae007c25d85450b7a1ca4a2647598bce54c43128e2127391d4e0f691af09891b1e14685792b1106f63038043037a147a351cf4908523e9a34dc60700151a06157832287f317ac030860507f613ec1fc8dcf044a1b9446485d70d021a148ff865f122d0b5e68c8d6929920b5a34bc7f5028905960b2833c8cc343cc21390ec8c63181c02181430a3d014e303804300a60a4c43d851e8c3b181c0294617961639dc525460b803650ec03546078566181c04f81bb0635181e1dd83b50c0e006c305806b1c9d182e303860b00361f0c0a18317062a0eec1da806b027e0edc1dc83b51c9a3944193952d1695182e4f88607827e08d4a1d45c1849636ea2ddc5eb1d010f4e7aa83d320b51526104801b11f20e4c9e99289016a1ffa29ec53d0a922eaa058c143016115d675093d0816314442858513031608241c993d3038a02c425c85bb136232dc2ba82b126ed16ee00d88f904120e4c94493d3016a1ffc40085110316071428980b101a625020a0c1410c9916069c288c08afb19d434d4571803612522b1c2af1d71147e00d817302da147a2a7c2752a89150613c813480e309f4038876089b31364933452d8bc600bc13c822e80e347ec03844ff8c62347a27cc5f101061f243c887c70fa6179412f840b1d86187473844c3a71611ae1588e368057012c201802a88670a2420ec055082f00fc04043d38bbe09f470e43af8d8a19121c1cd1923da3a921adc5210c8d07c604c894a83df1bc41be92fe83cf17a437384e106b62af20e4cb5b0b9a2d820a0c77d0ea6304a031c063075205fc0d5864b0c9204dc39687230e32006c24a8c730742050474c95310ea217dc4188d0903e2079c09f8ea3038a0c5472f8e7f064e2a0a0a0c6a111a104de1d4957c80c70ea40bf8063016a02bc325864905624ddc495862d12361afc46386e71991018e2f38063075215cc8d3406383920ea40d5801b1236229424a8c73026e01e4104814102ea018a09bc1371cbd07261d481ef00f207220f7c1ef15890d6e392871b0cfe35ca072c20301c90cbe1d3889883570e9c97d8571028606ac7a5848e83570cbc0a192fb0b4e1dfc2b8848911f20e9c0e49279038a07b40f7864b0c9202d446581ab06b637b43518c1686b723e407d835b1d4e116a1adc061088a0fc41a1867f17a906ae3258ec103550cbe0a192fb0b4e15c431e91af120d0cb604b81fa85ef32cc21941ab9c320fcc22d416782ce123a031c17f00c503760eb80dd0355062647388c70eb6062422d42e1803613b216cca870c150b0611a93ba857f0bac6508190854f01f42be428f8d8a4e7a134c2690eee527a134cba70ee22ea2133ccfd238d09861708eed0f6908b62f1822c84a30ddc15a42179a16271493b4211864e0a62105cceb197a179c74c86c7197107e631f82af1c3219320d9c63f055e089c38082a681d3470c0744081803602020d8c5e712b9069e229845903e6352a0ccc4e11375058e017941082771b9c1ba413787760ed452181b081af004400c808080a3014406b412192662f6a08bc50f0d6504160658b1a82070ec41d68c0a81ff39844ee842081fb3b9c2058dfc81ef07f405381a681eb2dcc74b8ba681e71bc434b40f18c3233a2065c5610a922c4a064c54919962c7a063c4c31db102ce06680268157167c634409789f2265a03ac5f10481006e00d814300ea07bc00d8097016625f204bc3a3003501e631685bb0582179c1418c250d7e1d9a03ac01b012e01d407880ab02fe06cc4a54075812e05d404b80750422006c03c879a812f025c00d80b30201025e04b80b3003502c6a678994812f025c05840c596fe185c4f040b180363b4c96b820a812f006c09b8141003602cc1478a2e80ff0cf45c6931880bb115c1fd40258a822b8200dc0250036282c4bf401b804a01fc09d8211012e142c289801b01921b7c91e8ea1020a11ac9e8816f02ea1fac08e8de70b160ecc6478577165202c4887913f04e6427200dc0970a26142c012807f003601d403c816f00ba03c44a58869018a1a441d98383082e2a2c85b85c129fa20e2062c01b00ba02b40ba807900ea025c012807f042203141308581050d031600d805d012e374409d816f00ea144c03f821105b203cc1ed894501ed017604b8dd10276006c0b7807900ea144c285802500fe08448cd81031d3a03141d980c704c2017414340c787660b641ed80f48037025c289850b004a01fc1088101020a374405680c70196249c1d9801b1145025e012807f0422025c06486df247a0414235816f02ea047419680c9020a07e464740b1855a)) (q (ReplayFast.packedGroup 6 0x114c3328ca482d300ac7a880ad20721cb402390530daa40b4140816916ce41242f784010c3e405a0b4c00102fe02b4497872d20a60c741e786490c961ca438f902d0ece26b44d0858d1ac61b44824860308021eb432240ad80563d4405680e3a0a210c4213842d1f76412c82680911a0e03e4ad2889b092902b680b80ad01c624b46f740e3800200ac7a8801b205a10cc1589023204e097c04182b90f8e1f6c3e9822110a6412c8249459089a06e2056c02b1ea240b482980ad0cca4e74432904d28aa40b413b802b1ea205fc6f788310bb24124023840105e902b6829902d0fde41240568fbb1bde10bc10b904c815b0004816802b1ea202b48298277007a038c8268453084a13fc82585ed0c7a51649c0876481c700042cf87e90faa111c4a540ada0a612fc26a84e1209e011c33a8803207100ae816802b04ea405a015c001205a405c45087c70fb600ac158902701c602b43e58169209a082c8258221056e0ae432290230816100c82990490bce17e441d8948841740b4a2c875f254a4124201864482d340b420484250c8a412c21c92e881c70ac480b85e500ca40b417c904d0812109421680e31ce2412c828854f14b2408c31e945928da012c95290490c8a362c68c8295253605a410542f9a02e22843e7879d00ca373417c841120910be63af904b084e01b4828402ba05a405c45087cf0f3a3eec15a8def01be10bc01591d5209a10fc82442f5800239e46f784bf098e151482742bd80ee05e2120d423091a22d409487f9144e0c7a118c2eb238d06ee44088dc833f0a7c1b681ed0b0104fe03b807d02d5023e1228e7c809b0b8c05f88f6806b00043968b3e800304fc00080351c9e09bc0478037000204fc01a8e4f04de182411a83b91baa0a3411887cd0fee01340ba8d95026a398ca2d8e4d064e14645a6861516a9013601a8001027e1e1c6864035800204fc304823507760ed41468009803601aa000c009006a006c00083b707760ad4714819f1df9002600081bb00120c6a01ac09f0d35002e03b807d004d000601a80010016006c0268a2b033f514c677404d8c7a0e9493b40358002181c01a8d4f086210a473392011cb100d609f823507760ed4305400180020c5c6ff8f3b00020c447468e6d027e08d41dc83bb076a097c1468eb10dd60c9c5ab83a502962d2c5ac801b0dfe3672000c13f1cda37fc04187cf0f621f1c083825f1b86090401b83a3074a013479d84d3055e392415c80010069013609f8e6d1bfe097c67a823507720ed434983131d1a0a34758810b064e0bd402682f9159a2d2c5ac82bd0cf2067c1e194d884831a6c6bc408f827e17c40dd8009011e002c01e82310c0e1f1c6bf8d530fa60c9c12040098d36002245fc68323c522e63ad859f0fd21114ae1486989ea0bba22ac8e708a921166cb802a8c5313d431446618c4e3b2410b8ebe8c53135463e801f108916de7068b86896704342db42c783fe043a0c3c1870a56489c8d7426d8ca60b1a119c01b0c92179c11982b104da19144fa95411faa125432384311b0509b6150895f2b2a4eec2478cec8467006c2f382b50466191425985c50bf609b2259c6490bce05fc312882b0efa38640de94ae8467018c324870b0bce05fc83d803d096618a414585fb0c4a175c369882b0ce608cc87b46299c9e21a4ad244b39c9e19242f3862d0c5201e43be86610966163a0afceab02bd0a662e294c504b1090614c80070481228e36986989123008c7748a64883f0254473841e9113066c097487f864a30aa434c08d0116252a340c1ed0d010d161a288b890b308944ac47b9877a19120c7c18f0f711fae04c8f0a8fb3081c00d8b068f871d6c693470f911e1c3a1e5d20907951ed61dd8b148dff0d3459a40738dfe01ca340c93d235514fe3b6853e838f05fc0e3467b88fa119463f464580362b0a321c0651bb5172604f846c860336dc1808cde8b17190c14940c5818a43d22b7c4fb1d41134627a8ea0833b3bec77a8fed033a410a261cb2f051912ee627848518a10d0e0cc83432739114e20390528687196c22986010bf213442e486450a2203ea132c5e50bba427a0ccc4c30cb647340f981e503da114c1f7860504ca13442e485c30b720d0c25d859101ae00fc02085150b8a06641854521943e0c8a261c65b239a0794229860109a24e743bf87670b5112ee30285f9051912be1e6806a87a751b429085cb270e12ec799858a842f10fc3f4406d8b3e15c2023c04720de085c200905b00da419481b840b1eaa008414693ab20ba10a42138fc128aa41b210bc06d20ca011c837901f007a179481b87d9045e1f243c887cf10361f1c3c68b09042e416c2f783d3095e13ac1f28435091e1fa407c906d08623f02257d43d0da612fc28a821b1c76006c56184b9091e19ec95243d3a03e011c83783d3042f407c0369065008e41bc10b8f55052a1ed426193ab1d0d085e80f803d0bca40dc3ec822f0f9e206c584806d20ca011c010828d27560f6482e891f085251547e0406d885e1f8c7e04047a03e00f42f290370fb208bc3e7879d1b921a042f38f55008e41943f5842f01c63f04738806d084a0acc812804b20ba05fc2fd905b289a18f43e1844b0361011e3408f550bce37242b780470806416c45285f905161894a7f8216808f1a047aa9037008e036406f8495091e3f0410d82b1254a) (q (ReplayFast.packedGroup 6 0x51ca023c4131b020ac47258e050b8e104c6c08e73008e34e42f282750416228477787c70ebe207c0448f08882738142148f09008e34e42f28413008e34e42e393ab0d9e10fc71a801724ba1e1c79e444d89aa1512023c49f0b8e011c2348f3d089a3c24702803d0562392c0448e7310d620da24fcd81089a10a478444698bf2006c36184950a0e3a62226c0470b8e1b3c21f80950132231c24540479c0a3bbc2c48587008e3cf42f388d91c6a013c2f983ed104e1f440418e72808f3bbc200947310461e3441a88151612011c7848429011236041588e4a808f113479b8175008d11362e38cf10fd21126221876488273bbc1058e7286eb16242c3804b08060f9a107c275045d07c604a81f0841700f42c4858704ea012c201822f08260f9a0ccc92f0d56127c31941899102114a0b4c01b0bce18f4a26848f092a110c220877f03e206c469886fb0b1d02be1fd844d0c15025e0a18199012e37640ae859f015e11241b640af8286006c1078469012e05a46ec80af016a23e410580d7082e015420d818882d305a40cc40978332167ca4b94ef033211a400d82090a1e14242d2820f06ea167c04b81430a2623e405a80af096e1ffc5e584c50746258c1b6806b1e52397462444c5803623e46e344b7a41e170c90789890c8111a600d848f033111261d1896286eb19fc3438449091d083e0a185ac8333050c2d6850f028606ac0cc88610fc506661ba850f0332025c0a185090a26082400d838f01ae12dc1d1820f0382218c4908a08841f53bc28780970286144c0d58209074607044908ced14122184246820f077e1eea1c7c1990286082403b807d0f350dd6289850f03560dd4abf4199803623e46ed40978a12025c2cf819903e6050c460926a833308242848199012e16840d5856700be1c240a18549100106660a181eb0412025c2d085090356159c0c58198812f14241048097071e07b42238468871f142404b82210b4a050c28781ab041213140fd87ab00be056422287d50a620e3c38444c5828607ac10480970b4a14240d5818b031a0666384805702f1025e28485130412025c0b7805728c2357c2e1875303f611340cc4097841216a43a581430a12143c0bc892724fe056c9c084b11e4e170c2e284c5012e14cc907466b909226ea2c8c203185106d601f81b50b210db600d88f900fa01dc1b64607803623e4223805706d911a602f83f687e7006c011416197de05841f9851317d90fce0b08dd1003629bca518bd909062f3410c95910c0e21cc44983f301622bb4ae68bf30efa1aac325864912ea182433543f3978205846e88bcd06f640645f986ab2afd05ae9c5883882c305845f8816b17b1058610d816117b22fc400d90eb17ca2fbc234850917d105865ec8bf102c205ae5f6951b02d5097e1cc832282d72fbc30a801b14de1dcca00887311261204875866a82c32fbc0b0821b1799058600d8a6f17b2120c5f8877104320bac15f834d0692085459e8bb702ba14240b09581239e2bb40a3813911ce24940b5824902ca22bc1f982f105fa0c5418887f11782099c29b8bf282d705ec0a3821902522bb41de801b14de05ac0ca901917d6152c11f416197e2006c5378bd909060afc1a68b3d06922edc0ae821900fa01dc46f81ab06da239c12f816091bf006c5378483057e0d245db82eb0c2a2bb40ba86ed17824b9440688930cd5233635786a50c1d23263b593fa918f169c3d548c19abe51842e183431c160f4e2268764800300041e9469f80021a7a2a2c0010a8906e600081b89083000442045bb800216ea3acc0010eb1147e000851e83e300040f841e78002079a0d8c0010361069e00081a680bb000402e4079800201e207dc00101f5025e0008096913f00045ea44db8002136a430c001167d21460008d0a909300046a5483180022eca343c0010d0d190600086408fe300044da4111800204423e1c0010f85095e00082568e13000438447ef800234523eac001136d0476000811c8f9700044c247ad800226823d5c00112a51d9e00089608ecb00044a5475d800226423a8c00113491bfe00089568dd700044ad405f8002017a22bc00108ad0f5600083d48d37000446446898002212233fc0010eb919e600087508ccb0004344461f800219fa2c8c0010b2118360008de68c170004428458f8002163a1f1c00107c507ee00081fa8c0f0bac242950c8b1b179c2fc858c865b000419645ad8746226a2c6c0010c4a183444f4581998e335463187ab1645153e00d8a58808f133c023451984060bac32892d4882301ac158848f08221d22246cc71161a2da2229c001113d10e6007801f05f10c76007831c88670e4c0cf44119c6e3af21ddc6a50d5e175a1dcc0d50c1d0ede24a9126876b167c556436d800208244a3431d803e3ada00ac6df071a118414f8865273a03340c78e370f2e287c013832300fa260c00a4301874a4ad217cced710c10a9e99f82430eb60a2c16a8161054d0bd630a894c84bf00041d1957f0286082446589e7060216b211cc6ed0472287a110c43f1b51082e000801b02ee16420b4c59f292d045e289811681c724ac4cf806a808f133402340ad803631ca015c02b1ea2038c00080ad0e161cb438f8729008e192c0b4858f0ea201e480b8f070da6097401e86730fe105a605690390e5a011c816817f20a624bc36a8169209a) (ReplayFast.packedGroup 6 0x140465686fb0d6506fe6978dfb01be36fc2f281bf1d5e09e46a441bf81be36fc04c8281042e1f1c3c6884d06ea3b4477281bf1e4102661ea84cf09923c841ad8ee501323cc42009473104e1f440418dfb1d9e39a204cc02f097e02621eac0df010610c46df435b850200cc10b428185020d6c080425189923b42080c571042d037e128810101be0a021b5c6af111d0a06041842908623bfa080c02f09ca00bc31e8529042e00bc1b5844105020cb431e85eb02021cbc38c817f0f590cb62c38583065a32421b5d1d5062e0ad2140c63d042e00bc2f582810912557447c877f0e5e1c6437f85d70af22d421adc59f042d0cb62c3858307b63302140c315005d0946272802e842f020c01785eb06b61cb4214944d0c5d07762f5872d10ca51d4acb863b0e5a13841ea8cde83a7006c247405fa8e6017c69a40958cfa044c2544083805e020c69e84e510c2025401785eb010634f439687190e5e1c8c6ba817f084e13046b38d6f0c7a32d4a3d84df0f5a196c29588ff0ecd025601785eb010634f427286550b12160c04a947b0d0613dc0e9872d0e321cbc3918d7507c605fc213888f1ace23fc65787eb0b4e0cb20e9c0831a7a00bca3d84f51ac213942c1813b28d235ec28384011911025601785eb010634f427286550b0e02546b3863d01be040438c872f0e4635b40bf8441135a1eb437f83e3183e0c542ec86031aaa351c1938d58820300bc2f5944c812b00bc0418d3d09ca109c01a8d748107025425f802f01061e5476884d71add020e3e68d431aa217940808d670c7a00bc04a80831a92351c13b885924ee35ea080c095005e109c2708d74812b00bc04a8d7b013304ec37385ba812b04046ba80951ac2133c0424095820235d4267809519f604046ba840b03a502560808d75099e19542c48583084e359c5f3843f012a02644638cae83a719542c48c77084e10fc6b340df806a00ba042c401098a301202fc5890b0e211a023c0331b5900de2c48587287100ce27a843f07ee2a3c1b585a700bd00be25b802f008e021401986550d6a10a431780370ba24c6c42a87d104a219a201bc02f0c7a1ad432a835b22ea18a40f885bf01be1c5a019c085096e011c0e981dd006e10a40198f051d3e0a0436a83dd1daa212c77c85b3081634841ec81d9851a0082019c44503a6011c04281d9085210c401b81dd042e00cc76683dd0cc23aea10bceb307ba0fb2019c445008e02140e981dd096e127c2268f25263621543d980331b8a140c10b8eea8a07037c0ba8d34893f11140238085096e0a0436a849f042e212c2268ede888b074c25b804703b210a421881dd005e3cc47578eff05021b5424f8ee528f20ad20ecc1dd03a6021425b8431085207647578ddd1d3e3acc66d840107db085c74d41d983a612dc214843103ba021402381d91e623c1470082510f8e213498d844d1e4907660e984b7085210c41578377010a011c14086d5093e07646f48dfb042e378a0ecc2810daa127c2148431006e1d0c0ec873d04a2200c3e287c70f9a16d433a87db11161a6438988b50ff20d8c9258e471c8638fc3148e3c83bb12dc04285e703a6011c218842903ba0ae47578eff1bf65134128870b0e421cac3e686791116228a15cc5e70e661d64113c64d0dc61ba434d41dd80da05fc21484310bce3abc77f944d02d2146c4208d2f0bf2037c77241d3805e12dc04282b9044e074c2fc8e9903ba17e474c85850b0e160c222850319b20fb454744458b1216142c18cc5195e0fb6222858c83bb086c1f641d3805e12dc04282b91ac2074c10d81dd07db16242c3850d0a0e31746618cab05d6122455841dd8bce16242c3862d0c4a09742f685fb1a8e013c1f68531104d074e6b0860900521d1c0e981dd0e7a161c2c185450a0a337464886670806225c3d4801b01ce2ae22a2c60900521d1c0e981dd0e7a160c6448ccd0806199c44b801b0f52039c55942b9805e356425b8d7b05020ae431e863f1ace353404488370a631f444508d428573011c01780851ab235ec25b82810572350c36a8e1b0f9a222c326870b0d310ae636a849f1ac216e46a18e791006102c33a8cfb28c635ba113c227044a08646a682b91a8d127e200891528e50d6e32a84310e21021625b8047005e0212128c5e304e64952042c4cd010a35d426684c71e42127c38884291dfe06fc7728eaf01be05d469740df84fe037c4228374837f13d41104085810a040603686548153179c46c4085898e0214036866d0ba210a41ad862e810b131c26984cd0bc212fc3a181d903a61cf404282510a621ccc0df86690e7605d4080871701be02a445e83db155106fe39984290a9215140df8db88a931ccc6d681bf837e510a298c6271d8a15142148ebe84a30a5c12843dd88020f74262d1f528e512de00d802f1aa212dc2188e68896f514c39b446988d234141428e0088d309ec13c8d34805f011c15884b70e6e38e46eb846901f2343c01788950f8e1e3440f80891cb61d7c1ba8e5488d312dc6eb804705661cdc1588e3908d2125473784a70bce1f1c40f80891cb6341c29b944c896f0acc15885870b06006c262866d0cd2129c3e3881f011218bca2c92a5096e505455d44b7856648fc25b44c585661254247923f254a12de2848a90893f13342698dbe88d3375c01e88950f8e1e3440f80891cb61d7c72a84138802))))) (q (q (q (ReplayFast.packedGroup 6 0x95a0c3d0ef1ef240c42a0910c82cf197c71b93410b1503a607494ac82bf15545cf40438086147a09dccf30a2901462218050826f04941854123a54a1912090c0052b490456373878f197a4dcc0f341019cee561a07dc4cf005503e61b69580807326e401c812c812b0adc10c8658812349ec93c896306d900060009428811b00043e0408b8002077a044c00111650216000887c81071c9c38e83e280e31a941b5405f807a272a029c01b11f2018c02f95a1052a0a3402a88cb04120ea409b872d038e014c0e2405f8412017c03183a9026e006c47c83a103561cb439187190c920aac2578495107e24344dd82b108221a0427182ce8007000c624405f826e006c47c81ab0e5a1c6424a805f0d521a8407d850b141a09aa02fc1ab003631cc0318495026e23e4155872d07520e8444c815f0fda09ac2b68d308067250c402402f8412070c25881ed06da49fa014d2a50fb9000e72e8cbf20b100060808001005200bc00181dd1dc9000e00080291d363bac042840b1bc6000c6d384cf1bc9000e0008029005e00cc04285bf00ca020ca3d801b11f2109c76a8091000500ce00080291dd602146f181151dbd00a60198715010a102c33485df0d6a01940148e2d010600bc04485d1117e011c39d810900e200e406c805e8113022439d832d1142382404a403380660214032802f0b1201b4045808d1e623acc79284690a8213046e284e5084e3c1421f93ab05222e22046c08b00da00cc042806501061624205827d01f2023415882951cd21f9c27c8e2a811b023408ac4c1080903e621f93ab05222de2046c4271df1022e0368033010a020c01785890b0a161c7008df51bf6102c04484c11b0e010c2728c7713be321464383f1087e285a019c08500ca161c0198e011bba13d41ec840b050a022a019c08500ca03e4019858700da13d41ec808d1e6103e61ec835880670214032858700663acc27a83d9011b102c045c29116f900ce0178033008f135c4344033810a046c09288a1008e1f3420587f71d1e0f6401989d51c61011e73c84cf084e011a019c06d005e1a0c26b84f510d200cc25a801902464b644f383fa810b0004041808b1a2e1ad40428e9a8117022c38b80011a3601b46978083084e1d7c690408b81160004017808d0b7e19a40ba873b0ec21f1c42682510ba2135ca3184f510d2357c09183d306850236000808d19ee022c000808d1bc6020c002802f0ec21f1c3e7884d0f62094476f84d701f2133c01a8ee481f3020c07c803f111202da046c0850105022e00080831dd61c5469a8e0100da015c07c803f0bca43a4798817511f2001412e8dc5004e133c31b4085800a0212044c4c92bb22312042c0f911f200fc3ff95a5012e181c245403780361872001c11b0086000c0b380268007046c0db931280030404017800309ae000401a803708023c142138f3080bf066c6944037806e00042008403050100de01b8003010600bc26b80f909ba061c224945880070004001840102023c92000c0030106000402f8ef9056204047218f25011220cc209405f810600040018df51cca17941058d2b006e03e400288f9007e0f84017858709ba17ac159863d28b20ac434b8529254a4aec0904001805e135c01b808300be00fc07c8005016e0004031813a800b022c04687648003021402f80370106085c700802f09ae16242c28587114239e43e3878d103e0f9c1f2835b000a16c426784150001017e04281bf0202017c41387d1022906fe04281bf04ba18b40428d351c0209d473741bf805e1b9c759805f1a6a209c3e8811504fe39ba08ac8a11c0102160df84130f1a220c2f78609010a00bc26b8683006e0f84041803f01f2085c47c8114837f104c41387d1037e341470d8d16837f104c41387d10e6200c43cf86091bba11a48fc4115a49e1b4c24a848f28d206ac44789c1016d00060418f0500023cc2042c5eb005d00de01785eb0006174401b8401022a1c5201bc0850e2e00dc3c68883010600fc01780030ba2135c1f085870b06045438a85ef042e493c36981bf190a1424644421784ba107441c41bf805e135c341808328d2523c397871102fe109c267862f0e760244443811b111e388a08ac02f09ae0452042c02f0006174426b80850e2a045637385bb28d102161ba88270fa21cc43344037805e00dc20982168007000c26084c9097e125c0428095109e20840df408587c202142018375104e1f4408a82290e62361a114c22901050cb61ea802e822b020c08a8229837a00bc18a8e8a822b00bc2c285830e7637146cd8dbf027617a437382290b3e1fa438d872511720cb464c81150f590216042808302ea1ceca2a8dbe87ab0c5435b4085810633fc0de8d2e8007000c40a878d109a3b440df4003805e16142c380851da2025425184a1000616bc1ef840108060f5467f83151a250f560ba81011b8902164278821010a06fe2098037005e06fc1ad909702ea36321adc1751b8906fe1ba81011a6a100402f4085909e20841ba8085037e0a060808d34842f1bd484b8714837f02144278821006e21543e88083020238c402a8e01082e179412e8d48820300bc06fc6e701333a642dd939c8107085c080859f010610c404c828101be085c6df81bf06b63b940428f31003623e40b4435b842e04042d28281005e10fc02b95251abe47c46d2875d0c3e) (ReplayFast.packedGroup 6 0x206030803b0102444c37385e9260d020688784cd0101020e041850b0c5a0182041c06f010212fc03084b90106042400c811f023618b401d8f79206200b487280610dce28dc88990ef2b8a42042cb82112169020e04084bf00de018493185bd0d16475ca7e8452810301bc01d80830102275a041c03b2102165c73c406f80763de4840806f22221cc403791110106444c886803b1ef21f3c40d8ea880df44340419113098e420401d85971cf201bc4eb4083a1de443401d90810b2e020c8188061062a439445087c7020e35741938e112169020e01d90810252061a01dc175206200ec030c04702ea2a1c84085e51ef23aac0b18f790092012c85a90ff052a46dc9c5860500c2011c041817302ba06f44e6863d1212382c0578886810738bc13593cb28b1011e54380472061020684080811cf20f640418eab008e05d48184083870a179c1458dd281032a1c1c2859680df179c7bc85f91a66444c84085e51ba6189436990ef051614b41ec87cd221a222c2638e90807700ec037910d01be444c2f080810da62c02040c06f221a037c88984c9003600ec65e80810fda05dc2598517084209ac4e681b512150206886825d026a4202037d0ef003623e4094806f0bd234cc37384d70b8617d42fb8afd022a18b402983cf0106443c988834517a62bea037d11309a61784877801b0076020412e9449050e035c87285fb00dd020684090ef070a43fc09488a101021f1c2e285fb0fa642d41ad88e321ca0c9409b4081a10222843e787b11a66444c2698135221a517c084810b21ca01be34781bf1d31011e84088a10f9e01bc023808080df4444877879d210204a47bc8295030e3aac6c9806f123a4c4487f90b509ea18a457b4081a10222843e6888b0102444c09482d90da60db425f931109925254886436d9cf24414a31813522190b6684088a10f9a222c04091130f8e21342f282d928c6518488684eb021a13242518d450a9607748874081a22243bc84085e50daa15f426982d9221a518c6c94047a22243bc84088a10f9a222c02391130daa134c34c870b2739011e840836d00ae18141468081002204d4023910c86db1714888908111421f3c40d812905b243fc3698c05097e523c988436b86d642d4872810b04ba0a5484085fb0bca51042698d3322250dae11a828b21ca08d412e828d21020d6e19388a10f8e1f4c08388e31aba43fc1c2910c82e31c640b8423383be1ccc39682331d320cb69a9829484671ca439683af1866179c1a241bb8036514c39995d5037608cc19687492a5e0a521accaa7194a0bac629432d83761cb44fa81bd0f3108ce394871f0b1e179c31281bb0e664a6c11941bb8e521c7c0dd832d0bce19e2196c06d2a5e27aa116c175086d06ee399817f125e01b4285832d00c606ec25594350896006c0068017016e144c77b8ef083771cb4399817f065a06ec141825d0ce61b4c385952f226a08b4412432d8e3e114a168d5cf07c226fa020c01b01ae00849dd832d0f7e0b44020829f055e158c4b883590a22144c3a483f309262aac143835b256a28ca1adc97b0dce2b3a1acc2d1055e25c42b1829f27761b7c00d862d0e9220e41ac850f07e60d6c4bd802b099e0ed21adca3306460c643bf82ab0d110d663a4862d092652cc4bd8a33077e56fc58e89a316d6123452b8b6d15a208142a993bc868718548b0432d8506197441e86df065a20ac46e432d80361d3c9268749050620e43ad920d0c9e4eec03294f9065a06e49f0848305d618547418b6b112e4a8443a8b6f0a122dc410281c4865b006c3a7924d0e920a0c01094b300364f3216ac513155509de13b8e98850b334c9f48c63069a2e540ef8e98850311ec666427f85be527213ec4b9285e515a13bd5550c5909d623b8475158d095e12b8a9b15422aa4526840f06fe370212bc465161e31ec4778c8284a31d2c2d4414d90f6053416a415f8a7a057c5d24237a1ba491c8bd4105abc22eac2ad8b928197032c2a581048197032c64e42298cae1672107c5e70529079e4c182d48373294c53e81b881274f4404941d99a320a2a0e3c18101161ff41b241bf8a22142c93141b994c62a5c1a38a8482d3125410d8748824706e481f81230a7253542b8412382463ee421890428247410c0dc903f02d23d3c8158427207a1d7ca2c863d207610d420181bf208a49dc15883cf024506fe0b48f4f205634fc2ee83e9104e1f441079014837340ac0b48f4f081240540df8e79085e10942168fb9207a410c31e946d28ea372a0b8c72307c505a60ec801b02d209740b881c682d305a481f801b0372079c144902b038e086c2128645207a082e18e959483cf006c0b4903f037205c46b541698036179c24a848f11b24eec8158169043619120b4c01b11f206e481f849529aa05a4213903c8373006c1ff8425085a10bc81d903d20863ee42fc861103710766822801b2056079c2dc85c50bda076481d901504ee100401e84ff207e4e740e3848f2a062b0c1dc874883b3079c815860503b1079e00d81e72076518428481c683cf411480a85ef003640ac47c8277080200f466d84ff207e071c247859f012e086ca6a89931586380c32f86ff119d077e00d88f90b72170c2e041c7892a31cc81f41c588fe51fa0e1c23711861d1419a41bf84ea09fc80a40ff81fe28520b2c24902c906de72085250a4e)) (q (ReplayFast.packedGroup 6 0x143c36541a1874a073c0e281e3044214e44fe855d1726006c37d81cb034200945c0882d0c5a12541a18ba683431bec29c81cb034256fc64a82fd02962cc409141e3838a08840e789fd0aba0a1c5c941cf8036086c110855d0a960a6416d8a5b16f62db41f98b95014e11dc289802510c614245c7826b0d72244c1a4881d16be06041bc92e503c6203c4038741039e1fe4179836285b708842ae854b05321ac415e42998a1e2e42110c1c515ba0a6456b854315b6088435582bc84432b4c0e28add05322b5c2a18adb0a7214243bf8cf30df624041e78003057a1a9435785350cf208842ec8a0d0c7a126432d89ad13dd0af61d28536853307142878adc838b28042ab8593003629141028511004a1dcc56f8ad3038a519c43986510a0a224c56a8ad3148a175456f8495282e15d4565427d828636c20e4ca3d039109d613a957f012e09f45b884e10746226213ec09700362a4c6358b3308fa047a13ac0972b5d073e42f87a909de076c0e780ea84b302e42e48b3681e303c4654422598e600d2100c77b1529073636a90a083170e340c5400d801a3392026c485009906de231851882b7056c15e408f801a023a0a2c4770cf5045e267926481bb146c4b640a98dfe227a04ac3bd0795020e47c8a1e80ff07f406e405182ba01fa020c64b10a100ee13a8e1480470bf419e4003aa36006c01d84ed004600ec00d817500060104191957f055e0acc1c694530076006c3f681750006264c03d8887254a110c55f84bd0ec901060ba801b01ae000c0918323063e0acc7ea90f720f622c421890f12a8243cc26a868f2699008e01d801b0fda035c0ba8003008216f42f384950b3e143c284809724c6569448f802310c608fa020c03b003623e40b7817500060c8c18f82af05660e340418041298a310c04a806b00a10256952848e80a300ec00d87ed02de10ac04a85a51a76006c47c863d00a2221c36489370ec902562b8803a810701b401d4041a8ae13a448f89128077000c0ba8041007602a404a816f00360c8c18f838d055e020c71b882d271610ac287851304fa28fa054c8a502ea000c19182af0fce20e201dc01b01ae05d4001803b039a24ac31685fb265e0c2a01dc03b0082006c3f68177107210740418e2f139a31cc2d0863d110e10849e881b68077010400d80030152441401d40a9800605d400d80d7125618b428981bf105a0bea01dcb8314b211f401d91128083025400d87ed01ae05d4001802100d61d2402093d100aa107405489b91dc209cc25387cd05320c2c3fb832506a21b544438a08812b05d400187e302ea048c00d87ed000627dc6768fc3093618f48ba88b1227a10bc7f54003828a000c11289f1012a17ac00d816f0a1e144c2848097022e279ca3094c7043620e46da820122090896396872319e5000e00182250dca1e241cc82250dca000ca0a8788844b27c40a280951072493400d882d01060806020806a80070254358800282e320b404141458036025424a850f0006218204ac0550bd6051404a82010a221b840b88860828b08942e2814504b108062f5805505b62bf41ad841d02de05dc100866b0bb65572100c05505b617ac3fa820086b717ac270872d04010b6e38c80550e461d4415fc72f02fe0aaa0a2c5cb0d0a2722001c6ab0036014c3f695a502de05dc0ba80d70d4a1cbc0bf82ab0c92575438c87230e5a17ac4678145092a123c28493bb24c601ac001414588ae05fc09d81450f5a56143e189ba84030a64359405b8042016a0f0c01b03c107ae30f85d883c3164c639419f874611c2012cb85004a0f6c5cb4025804a143c5d44025975a11e40cf8ae1004a2ec40f081ef16c907861ad8025033e4d5415f4025833e2b842c98bad04d208041ca801b14c615ec16d835b09ce3cfc0bd81e103d62e8c012944710de21cc90f87a71be203dc032924886b7006c5d68a63033e23cc57042db85b653e2100c19f15c20d6c5cb855316ca2eb410085ab10de487c00d8e6b1b320daa1adcb6506b60dae1e78b7486b7067c57081810b2609a45d6837908f2155c2378129074a268a193c18325b50a1e37d85690739067e143951b16ea0c9c0298bb106b62d140cf88fa86b7546c5ba8207064e2eb40298bb1068b194c43b4327aa360b6600d94f8833f25541bb95dd033e48cc18180d11b1e25aa15fcbb115c2006c5d68b751aae298a143c01b14c509be6188e9318bd032659680c9164d062e0c582fd14d509b61d2955b2a121b34278426b89060afa130ca130ec9012e0259412812b02547ce425588ba0ecc2d18c72847f3f74218911a8243006c09041bd817e36f4ac88609037a21b2108c0bf04061de4a4e8261100e18240dec7e108320a420dac6530f461ea43f0889704da4e64337418787924bb468e41738abe08fa0b1d44d137504de2498aab0069047e24a8034823729545ad82eb16c50456aad88ce802752ac1c68d7c801f0034009800f143d042e66682eb18c1041e01e8dea815f48fc2b84081974e2dcc58e920a80eb1b9c55e406f8ede12b47794061a716095422c4007820e1f4c193826f1aca001c03a403580de020426a803b006a444a01dc05b0076275c8778f7921fe012ca09908080b701bc057808100c2135427a8d910a4650dc02d8766815f00ec7bc806f01021354818808321de0dac25c84f521fe012c84089d711c1) (q (ReplayFast.packedGroup 6 0x2d8c00d8a6103fa01e45ca80e1175e03d62af80a703ed038610d8095010e4f844a882ab0579030e04a802500f22e543498695175e0af404a802500f22e5434a8baf0436021c9f094c50336021458e821516c602045cd86b9174212d49118129239e0e945c1862d078a045c2cf897a810f0254012821b16e61dd40cd8085163a2d8c0408b9b0d7201e45ca801b14c207f41e381f50702203c5d78693105e0af43318ba0810b02045cd8079172a030c5d78087174e34dc0428ba0810f030c5d780811736025401286b900f22e5410a821b16e607d41bf93e115820574501802317421d543018197010d030e0618ba70efe0f3c5b983910dfa02045cd8095004a1ae400d8a6103fa09b40af93e1069e1a4c0dd40c3879e01e45ca80950036164c2a9826d02be4f8407a409581022e6c03c8b950036144c5d3855305c2025414d932916e62d5494b887110b6030c5d08e9300d605c204acb6303020b8403c8b950a262e9c2a9819b003629843d28baf0d560f3c5b98b1d0ef64aa4080881901c204a41d28ace810314240978baf079e2dcc03c8b95174e154c00d8a6103fa066c94b88791022142c0da93e1012a057c04041b5825e2ebc5d383cf16e61dec0cd801b14c209b45b18b1d2b55057e230806a825f2e9c00d8a6103fa1e945b18079172a52ac5aa850b004a3ed411d93e0810b08ec03c8b950aa6006c5b9837f010a4a0a03cc15f0426143c5d38079175e04bc00d8a610f4a2d8c1c383cc82bf04bc03c8baf16e60dfc2878ba70ab2144400d8a610552524494193e100d64c845b1838d053e0dba097cadf0412050c928851100f2143c00d8951074611c4416815f025e4f8413e8505170618b424a83c5016d04be9288b7300f22ebc2878ba700362544409890506f601ac5b1843324664f4c18180d11b1d0216749806a80f3143c5d381b516e61dec00d8a6100f20ddc1d48395025e2b7a03cc50f174e06d45b9877b00f2021400d8a6103961bec37e805317422c741938ade836b0e7c94d808480f302144a88079125d04bead58b62810b006c530850f174e2e0c134940110e61e9c4168105079e2dcc0298adf014e02149148b1d08c22d0a075c05315bd02163bd859303fe0ef400d8a610d224b8c2cd806b10de118490f82bb16c501360da804d0036266c0978ccf012e2bec0fe8913014e4fa407580151862232457183a5010a260c1148294810b04bc66793e90036266c04b8afb03fa029c0da804d122603ac00a8c3111922b8c1d28c650ee230341d886bb00ca01dc51d86150402199c44b888d0f52021407386f30172317c466853684030e9447c864f0ca210e462b8521037b2cbc9dd40eba7d206d40268c650036266c0978ccf012e2bec0fe81612b3603ac05f865300ca236c51d41b58036266c23b8a3a809b013400d899b05d64fa2026c04d00ca244c14589e9052901369f4801b133604bc667809715f607f46ab8df115c61e8c3d387e1101a4b949768211074a4fa400d899b11f2244c37e8015054a0584026800b017e194c1628297031d059e29c837725c504be0de89130b26006c4cd88f900ee28ec09783a527d2059c0da84390a421a4c46680d5026e0bac6328c0d0d760bd20dac01b27d2266c51d848100ca08140b0959b017e194c07688db0f4e319443981b482cf244c00d812f1476164c3a787570c9619e43ab874f0d8e059c32f8493016d04be571801b133608149f4812f02c2566c1a2412fa7d2006c4cd8a3b0902164c09782eb023d04be489859304022b8c00d899b1476120403b88f918ca303409786bb0c2a0ec4a56894d10da1a4c042864f0ca210e462b8521055e4a920dec9130036266c9f481bd05160a541238e98837b0584acd81bc845323349b98cc8836b006c4cd94031475013600d899b02c202fc4898229199e11ec11b93e92b361ddc0da804c846f006c4cd88f9014e376c57d4229a7d203ae00d899b012e2bec05381fd02c202fc48994a308fa03ac0da87710ef2319210bc1b52451084661f8349181104be37786f104dd04b617180bf03fa471c1bf8109901e08443d493b082034a9c910929681df14e476d81f11bc1028e0518616816f00e488240a3820256f201cc01b11f23af4a5980a3007e001410b861d016e338c0cd83a312f60efc077802704ea04242398265007103be0778ebc81473af405180ef80aa0a3400140a39d7a05d4051863f055e0c8c00184c32ab9028e75e8175056a028c31c8003051a0e9446b8f012aba1ab41849485059a0da43b240a39d7a000c14682b5074a0e8c1c6839906ee52cc4dc8273003605d425387cd0fee1f1c3ed88f9014604bc12d93d12b9210e44dd8a091db6177c46b81dd1dc20c2c07786d502120d4c1e183c10452144c5578ac9025a00e412088b1046d08a600d8aab0afe04b425f8636825f270c15a40a39d7a000c3e687f70036090c16d80a30a1e316c1f58ee081471f3c3d887c70fb6006c8ce8bd704aa2aec09689770fb208a4516855510de18d437882ed243e0a7434a80a3025d0b6e19294b30da60d4214cc2ef11c90a1e3c291a084430ab419140c9999603220bfc17f1c2d078e2fc8e9883c317dc74c41c583c217320ddc1bb0e6906860fe819f814e2322082c1a100a606840cf80970209067e0e281a1033e057a0e2c097034307140d08e0715ae15845cc41c58342) (ReplayFast.packedGroup 6 0x120c07640759ba23184030806718762acc0858b2125ca203c3de807511ea334203acdd118c201840338c3b1566042c59092e5101e1ef40c08d230efa1aaca0e8539090e0d5a033c0611ba2318455988f91912120c033807502c202c4590812d19a21df435586fd01d60c142c788ce80eb2acc6e8810b273604da033c0611ba231843bc8ab30406042c5c987a10c32243c0338161195e4eec11a8193068e4ca46104061814a030c661815700c2334c01180790696028466a80e107e601d45918c63238e202c3f9801b156a201c3f081c302c2203c3de81171d26040208bc023014203841f980751646006c55a80a70b01038610d806119a6008c03c80a500362ad4666849d1915030ea8d80751646028466a8509199a15640308cd3004601e4052834b18c60fcc09d8e1e814b546c611806119a6028466a8769004601d45918c6307e60294061959d0b021c1c61e40d180ca3762061c0751646006c0538ab4814b01d42b08b228143018401183cf18c60fcc6698117191601d4591802300f20d34163880f0f52006c55a80671be1018664580751646144c666855700362ad423d802300f2030c0fe806726b637c2011c02318c601841e78cd480c3008c631811700ea2c8c00d8ab504365054666838926ba30f2011c02301c201842858cc280c30ef400d8ab500c233343bd80a102c2566c052880f10ea0342052c02301c201d4591801b156a284413f91c706f2335461e86ab01d6192418288d08143018466684eb0046038400d8ab52b72308c6458ea118b226fc65840618046144c0704023825e334c3ba80a5101622a40938cc327be1a4c35c86dd0c121fcc03a8b23003602840118cd5276e0e94030412f877a006c55a8c8b025e566c4948152825f28440aa86230c42144c666812f0efa0e9435586f9037505561538c23024e330c03a8b23142203ac1468cd5046a4d7ca0d41538a263332093c50b024d04be66a80750819049e66980a5101e21d43ba812700362ad4068d401191502963ba83bd00362ad403a8b2303fa0b1ca0d83c721d604bc66a407580a601d4abf850b07d501d600d8ab524a2318c04b8ccd022e029403c807515b1029604b8ccd1916330c00d8ab524a2318c101805319aa1dbc08b81530a72166c43c8811014a308c62c8cb1138e058413f837701a1029600d8ab524a2318c101805319aa1dbc04b8ccd022e054c29c859b10e61e9c0a18209239e029403280ed0a2a56e4875415382a649446314153812e33340a183bd00a633540a983f3074602420a9c01b156a11ec03a89048277006c1408ab4822f006c08b8ab481c3006c07041318eda15542a6412f88c23a1208bc4771915028655a941b10161fcc01180a10d76076c05f80c1066a05841608cb0814b02fc06081611c4a32c2050d41b10161fcc01180a103aa06040c18fa3187a331c178838d19290286011941b101e1ef41bf8ab504060eb4045811702a6055c66180a1250e049a050ca0f014a02843c987af026206a42ac81278a12333208bc1550047008c61140eb874a0662070c07516460ef414293e9004752140ae8ab5077a058487580eb19aa045c948802305e2038208bccd5238e201c3f0880f0f7a02fc11a82c3052e045c1c68100822f33548e3880f0f7a0dbc080c8f5187903aea6281df1422233a070c267187901d61d18a1100a6494463180e101d60134611834704fa08240a18c8b00f201dc03e850b25120c8c048808711963a842e9807528aa02da075c0e100362ad49288c6300a633540c58c3d06f6025c1538ccd07e623ea070d25100362ad41d1816101a3318c508809704fa322c66680650875030e6e883f2812b1d5c225823d0eb9017612393ba80af015c02e409380064fe2043c1430412056c474807d07550186178831a80b3094c02c8060810b02145fa8f82810b100c205912080c71b0c0ec404182ea037c2f38041086e565a020c063000600dc00d88f90f06188437180410fdd018e0ba80df197a078493b87cb064500de03182b3006e01ce06f832280c7021400180630512006c47c808727760c7441e927711a2014c288807d00ee01cc2bb4087803623e4001828900c6188c3108085010e15c411386210c46006c47c8733008201f428582b50bfa253c22a81b30125021e31e944d0416382c35f86eb09b6113c3b240858006018c06f86210c4615c40b183a503a1018e2b880ad000600d4144801b0bce1d640b189bb010a082c03180a303c254c43e58175045502161e78162810350bc906874d0d8a04ea03cc079172a020456f8097174e02145d0853b003629841028143010e2dcc04a8baf018600942cc83fd0d2a21c45b188a9024e1bb45aa40c381022b7c0588b63010a2e8400d8a61012e2e9c1028079172a20b46d1850b1735025604080ea810f02049288ade810b020456f808524a22dca042c01b14c2020456f8097174e08140a1820900a62ebc0c68085105a0ca443987a70382027c3b68079172a15444a8922916864a2405a87ff03f60964068806510ad021604083a315bd020600d8a61033602540428b63030202045d382690f4a2ebc1e78b1d25b502060428b6301022e6c04a80250d7201e45ca819b042a086c58e808727c2030c5d0854724462b040948baf239e0e945c1862d078a0ed44bd40c38186025410d802516e61dd40cd8085163a)))) (q (q (ReplayFast.packedGroup 6 0x144c3078c4f0976031c2e581ef254a1ed462a4037aa36191400a8748804f546c3a4828d2a3602843a44019aa361914153874880230004a8d8c50800323e41de87b90e92004410182eb003205c40138037194e1dbc3788045013e00043fe87f90ff61ea440388b700ba010c14b8c7f0182009c10183ad11f20a9c60c95ad01620b5458b864301cd010e63f80c104060eb49d080b32b5a022416a864f01ce474403289828003011400882eb006e329c3b783bd003205c43a487b911f2010c02e8c7f011e193c05a93a1016656b4000886d0a26534464f40b592d20b2c0b440b3a7423064ad686bd031d023e47c87b9077a1d2400882eb008a010c02e801902e2009c01b8ca70de2023c04f876f01664e848e895ad13060b5428880650a262a7464f855108d902ce3788297055a4d3c1b08b1705e2053418c405da776197c02e8e25254a091421c95ad05460ab450f882b0645023e06086710cbe31fa021c3bd002200640b882eb006e329c37880270f72023c1b28297254a31fc06087b9077a1d24008801902e20bac0138037194e1bc40478365052e4e84952940705e2080c3b783c7101e0eb404580431926142c0c683190a120e8c64f8aab1446049a047c01105d60ef400c8171004e06040478b17193e0e8c23d83b6811f00441758037194e0ef400c8171004e06040c28b1719360e8c2b3889b2252053c2ad8a9c808b0ef40478127008a00441758037194e00640b8876f04064c142af8559153a143c64f40b183021bc49a781c70ffa055c3de8c93250e142464f408f877a0e3c3a44045814e0042021c01105d60ef43a487b902ae0a9c60c403780220ef40298127014e0ef4008801902e2014c0938181074a0bac0138037056a0a5c0218c9b0a964ea4981404380220bac1de8053024e00640b88181004e0e9401b8fe307864b6c64f86fb0aca08347fa855d153900de1de801105d61d240218c9b006e0ef4029812700221d243dc8189031500de1d283010d5603ac29b803680870ef41d2801105d600640b880270f72145c2358d07008639841e181d312dd010e1de8011003205c4029812703020bac01387490f724b6c0c581890a26327a013c37b06f2329c0298b168033004417583bd0e921ee447c80cd08c2389c85780b5016500460c983bd0e921ee400a8a890022014c1d1957f012e050c0488aa90d262a8c29c86f1072d00463dc83bd0e92005454482a703262a940938011013e34a44648aa9074a062c18786a500860c8a008c7b9077a1d2400a8a89054e2a9400892a5056a2a6c1d28463155207bc378856115460dc4289893a80230ef43a487b911f20a84008800f0032287a008c7b9077a0a8447c8749002a2a2415380450032009c0088aa9074a062c18089a30646515c183893b153a523c058404580fa0112008c2a7077a23e414b82a3269e1fe4403941b12760044047828d048e0b244c581770239023e31088d1060e262a008c2950c46004200cc01900ee0be44b4808e8327081c0ff8aa3012e29320c7c50b192506361de8359001e04a43a487b911f202cc0c6817104060bacad68143024e0de40c09553101e1ef405381a4831b0ef453f893b031a050c526418d91f21ee41de8749001e02cc54483590d7654d409481ff06f207a4aa98539100e063409c82f8831b193c3a7865d00022aa41d288431c3102ce14f838d031e023c059418b874a0c6c18c8703119906261de835905d61ee43a482a718321aecad6820305be0b941788461074a05c40c083792aa6202c40383330fe61fe40ab8331205e1f5c14b8e372245033617587b9019a3a4c64d40cd871a145c1de818b024e0bac3dc939b18fe0a7c10180cd031a0dcc0f691d11e4606220c6c29f0dfa329c3b781ae83170bac3dc939b18fe0e4c7638f9f019a1c142118c9b0313123c0a2915482e330bc1758c3482d30104146413d985e30dc1a48c06818f028414480371556124c47c8645048a04f431183010a22376c28580df153a031c0088298818f15fc0634011803e00444c1927f02b24c5c307413d81420a2450d4037801e00dc13b80a11ba219140b4887b027a39ecab24169907600dc13b85e702d219241d287b500860ad20b4c03704ee23e4432818881af035c0df415f8dfa33220aac6150c320092075c8f101d5054e1de852e8277051c4a1412f8da6078a096c3cf1849045e31680b6805f050c017407b93ee01ec08b801b025a123c21f898108622922096c12d003623e408b807b0c7a27dc6d0820f092a123c326821b0882110c3bf864523a2082c12381eb03f104b600d89f702d2368208bc01b00f6045c03d89f7087e010409683d708622894898412d93ee01ec24a8443088204b410d8da11e061912096c07b0c7a27dc0f88421092a48fc8e28da102ea0674093cb17149a0bac582411783e2221a085c3030dfa0a9400541019276029c57c8b0481db51ec25c831a81c31de405f8216818707b40f282510a6502c61af8122814b53140dc406b80d600d2050c041051501d648d832a80cf019c029807480cf37446308ab30216019c61d8cd10c26201c3fc880f0f521bc4186807500c21de410180a10a1632246108cc109061edc35e8caf0002194c0b080a506ca0a5c16b89be814b184c40787a90406075c6cf80ed013e01946d940a180c24abc0ae82f12b02501c0328c8903ae) (ReplayFast.packedGroup 6 0x192480589bb020a010c7e88579028207ac184803480874034077843500863fec05b804f1109010e04a8042807b037c022402180421b4c01e80b300b63d247e485e51fd202d4807852d0f9a222c26880b0816b3fa4369805b1e92037ca4c8fc904f217940838263045e3f443e6887f236d02ce01e80210da63f247fd8035004e006c06f900f1fd224ac025843d1e92035c804404b8806012a01ec2b7007a3fec12e8fc90bca041c0598034807b00842858ea0804300d415b8fc90bca041c0108ffb007a0974059c22f0f8e1f4c4298fd100023fec2019343016d00f608b8000804300f401080010c5a526201ecfc904ba000475084f52012078ca4c8175026a3ef2003d00f0bc200f4722827b251a1f1c3e68ffb111602c41ec946309ea3f442dc85c5000e478c7f08fbd0972134c26a86990e16058a058d00f20120e6c7484045a9320112050c01b0002047a04fc01b077a066c000809f193e31cc360855706f2389c70f8c3504da004204fd53500362a9405383bd0336000405080b106f2389c61a826d0022164405f809e81630284a9a801b154a029c000925f2526027e5ef80c1013e31fa050d535194a0ef400981ff0002043c40588a900362a94053850f0a120184649855d0d7227fc0fa86d9186a329c34986fd07221dfc0dd409f80362a9405395350002143c030855d2b3a4e6c61a409d8de20872048c3a3002232941a68143041256045c1928906320bfc005408f840602fc08483c8811b023c0088091135e02746ec876702f604a40ae850f2b02006c000808d004a29645b48ad316f61dd404f826d16ba073c692409f95a62da40008a4102e62e1a046c08f0122027404680111bb2051c4d7876702ba143cac0862d056e08647ab8e2d049a167c0ca8b1113c9023600d802f011a2a3204ec08f00220244316809d0cbe26bc0ae958100360adc10c92a5277605249858223052e0a8c150824f105a0ce41dd8a1f086d027600d8001026d0246001808f854e0042045c00113c5021e68c83fb0c024832017c0ad0027006c0178013010e2a9a009c011005e004a044c37706aa02064b3824900ff006c47c823880271dd404b801b0002004c5548a4d06fe471c0ff856110122274552871308ce1d0436a91b48027025c03f8013012e057422e8539019633cc28780810e9a1d3c0a285091a320d0422c84b9018501fe23e8b168027025c10a801b08ba000403f83550e0e541c00981a704ad01fe101877500020f2440787bd0f52029c03f81ad01ca04a406840879952025c58c8d57194900be017801b010e022423e8ca481130d3423e8b82810f29641a68aa6805f1174008877f046633ca008c01b12760044017847d2b5900be0438011005e014c57c402f811e066c04580870022006c49d93f500020404ad695352b3a04f4230808901c200ba047c3a5010d022e043801127ea14e4045832f15f1022e2ab855d1262143c0264087803624ec0088a05002a2be46ab95ac805f263c5f040158022006c49d80971262005423d802e802b4fd4104814302b6006c47c8087002a03e2043c097126202e4047401582b2363a008cc5127ea022c5e48015003624ec0088a05010e020c582819f0279021e008808b1792314c60586bb003624ec47c93f504ea025c0a18209013a0814242815b0172076c060869d188e0b446254011803624ec9fa800118a2004413a8097028608241d38091010e14e42b9809f1dba0194a724011803624ec008808d88fa3142008c01b02022c1449d808301162f24605810327ea00040088c4f0a1e142462581570162023406080a1188d02c60c18181189a30bc2b283910f0100466058c53137a006c49d8c1b00021dcc2ab94ad01d2165443881d7017602f4018885b2a021144095810d009a23f400840a181aa197c00d88f9074a4eec21c88cd048a148204ec01b127628149fa8205000204c404f838e8117022c628408f803624ec1028001013e04c2045c653011609d40478053189a006c49d820518a6302c35d81030a7e2812047c01b1276081432980010ada21dc502408b803624ec629877126e22c12044c01b11f204fc08590a2805f4fd40008097010e00bc0b38930810707f41018b0480bb01f41304059813a18fc6ad405786ce102c8bb4045800200d2021c3e309f6015a013c0b7000100669e880588003006c00040118a0a312a000c8f92a3619143a480150022009c1ac8771000200646058103151a010c54e805d012e14240938ea118961e5c0ab8083074a011418e828d01be1482041cc2f030207f462a83550de21a542af821d026622ec06d808a80bb546c0218a9d000219143a48015185e009c1ac8a8d189e12ec01b8205008a315437886950aa228a2022c3a5165e27a41964043aa3600043228749002a30bc00c8c0b004e0d6435d8a8d0a1e052c2828c4f0976312ca56815710e21fcc01b8235066e0bc40c5831918aa0e8c0f78126806f02841464027aa36000401b8c2f151a009c0298143012e09d462a84bb040a1bc473a8151067d009ea8d8001006e30bc00c8c0b151a1914008812703fa06040218027254a142c6238c4b018219440758c550ed603ca013d51b0e9200643228027048e091401b804305460a8416495a11cf623e414a8083131605dc183869e80870004a8d8a8d024e00dc61780270e92191414486231306)) (q (ReplayFast.packedGroup 6 0x142491f801d1a322a041ed804c803b26ac2188056802f03b4318814b02ea025c0128059002e00744d58057016e068c2d285eb01fa2bfc3868e19164d005e02c80250c6205b409c81470a1208540848d1907f60fd400b85eb06364eec670405981da03ec289814b02ea1424188831700b23464157829125220b5c10d800905ee013202cc0b704360abc14a805d27f1009607680fb0c62144c0a5817500b20c4418b80250e72021407e8aff0cee200c1d2944d0b9d00962848d1905223d5c948802500f218546fe821b00990166076863102da144c09c8147029605d42848215012e48fc0758d1907ea03243bf817f062a01c402c80a88193142404b88650c9a513442e81070bb60324146805d1d2903ae00e8057016e16940e9810b01e603ac43080fd146103ae0bf86a500e203ac22d40f3a81e03cc06488490e6a01c422d40ed8296142407688d709b103ee318807a818b144c00c40b38aba23aa057ce13133203ea00dc6e9003502b608180ae813b0df404e402f877a00ba022c203008901d600682d880e70c240044067a36e03fa030c00d023d00e60aa8078806f025c00c4033826602cc00a402389a616ca00dc6e30fdd00660118019003600cc3168003107201e402185710002002475e8155063a56542358a0880670a2c146817500e5006e00c803707320e8c1c683a5055e0ddc00c8033004618b400188390d22009400d80612776002403381c913b62d4c0f789ee8037006c4c182ce803300cc01c8075236e15c400c40758072008c3168003006646dc09680611d7a000201cc0330046010c2b8800100723a6403a829510ca1a9411640398bf6181401c407580023a640778295007205d4752863f055e0b72019c02300ea00cc121824b1d32546c0218571000200e41ed8d190a0a03a2019c0230c5a01d402185710002002401c824d0ade346427e8e370bfe00cca6382af11aa0c8a03ac023241a1d6c0f0828d0006010c0f3800880cf008c31680c48047008c08c405380ea27ea011c04300a61b8c37480230fdd014e1468001004615c443280b712ca3d9c68c83f907b60a1c46e80e9051e38dc9cd82af1991008e32586490086003401181170519008e0218001015a0f6c00683cf0c92014c30486210222193c288802300ce1f64a25413f8cbe544a08cc00d0085038e006862c8013546c00440cd8a1e0582006c00d1ba20022007c0cd00f10036006850b1d42003c17093d0801f144c2858ea100c2009a006c13f01c6003c08c800d05062d22006c13f01c60c4418a82a1053e04ec006892b1991038e6e885e70006246c49380e2815f20a4057413f827e037c18f413f801e179c141891b0f7e079a066c0cd05d62b4209ed41b018d04de84f81cd211900ce0a38867003e00ca093ce0b024e1d9a059c14508c602ca09ac3ef179501ae23e854e80bb074c952800880b7016c02e401b803601aa052c01b0149002e02d800a8267006c22f40678036019a098c01b18b504be02d83ba822b016c08a412d803604da08dc01b023501c602d807081c7006c071412780b6107a08fc01b1121028e00d80a2823b006c532405980b6016208bc05b0281044602d81b081bb016c06e410f80362f5a086c01b2b49042e02d88e68077006c01d410980b60442083c05b0e1d040e00d8b328203016c4d640f980b61eb2079c05b0e0103be02d88ce81d7016c2ec40e9803643aa073c01b1575039602d88aa81c3006c8ce40db80b6223a06cc01b14d1035e00d8a5c81a3006c52840cd80362912065c01b14e5031e00d8a468187006c53340c1803629ea05fc01b14e902e600d8a8c816b006c55440b380362a6a058c01b14d902be00d8a5e8143006c553409f803629c204ac01b14f1024600d8a4a8107006c5274069803629da030c01b0921016e00d88f8809f1b0c68c828c8097006c1e8404980023dca022c2050106025c6274015807a144c00a403d803631cc0504015802a2c5c01e809f18a100f610d803d00c2329400a8b17193e0f3c6538695122208ec61a4015994a025c00a8045282a327c0008048808b00f40308097193e006c5528377133a011200ac0970002005465383a118a200bc00889f306ee012a00ac03d00c2329404b8c9f00362a940008551002a0ddc2b592830de231441c58c34802b012ca0a8014809727b40ae941501223142024c1c518a101160298ca68087006c639811e807b143c2b8850f0002006c112402b8f760132010c02b003612542cf802122d210c47fb402ba2c200f40159161003610b4212916922b21374683856718e500ae84a916100362884ad98043085a10948b4915907a218f40159475102e45aa021d161007b10bc7fb402180360ac42478495015e43f4952800107b6143c87540079fd201147e485e5020e010c12e803d045e1f243c887cd0fee00848068973287a0d447fd8325000e1d8a022c04500823d22022cfc90bca041c021825d007a403c11787cd1116012c7fd8045016213d403140459f9200f4807804b025e3fea021c03d201e00847e485e5020e010c7a48fe9009609e42968ffb0f9e4e2c3ce8fd100922474034949901b218b403586d302a5010e00d803d004201ac09680079fd23f248068973000d00f62f5803d03ba058a01ecfc90bca041c01e8041201a3fa413d822f0f8e1e342f5801b11f2008439687230e32) (q (ReplayFast.packedGroup 6 0x2fc00e8779001205840358d8504da2ee41a481911016203c45487bd0f520d7423e855d006205f409580f680d700cc0138043003a02fc1de80e700ce2bbc0b08203030e203c23e80b28093009c02180bf003a0124033c0270086002403583a32afe22642708bdd008b0f6c0b04027808a143c0134045812e0202013c161004e1a5400e806f008a09ac36d88ad012e204409e4045804e1a541de80b10002011404b834f00ce1aec5da406f869205840138033003a0ef403f80110186025c30a8ae50ef208c41bf806e80ff05840138695003a0ef404b806705d6028c000807f114e227404e862b01b21c1c065407f803a058401386950fbe142404f406f8d2a202c40488a9113a1b5c39f821c80cf019c063806f238d019e004806b00fe184c033407f8d2a00743bc880b101a22a4449806f15d61854241959880df202444e800900d60274033c06f05fa059403f4027802e00741de810f0182025c1018af5004e120c1358349177a019c97680b3101d020600b8033003a02545798d57180501ee0218bfa80d3010c5fe4033808600cc28980be8067007417580328093355c577401d803a300400b8018803b01ec5dd804317f20074062804317f2025c5788bff00d201240664069801201ac03b870b018a010c5fc809715e20dfc03d8bbb0ede01a410183bd00fe143c0378161026203d203dc0c500862ffc5fc80cd1366010c578809717f101268e38809113a01a41018049013a26cc5fb8bc50e0e2eea038c04300de086c92883cf17fa02fc5fc81a115dd01be0218bc300de03645e28071178e01ec6ab8bbe80f7010c10d8bc280e3005c0218bc280df025c573406786ee0024035837901022f1a021c5930031002612e806704ba086c035804300ce005c004806e8087019c00b804300b200540388be31aae2baa038c09700cd010e058800900d6010c00b806f984a05ac049406b80d62d040378097159501be037951b00b101be068807900d62d0400b8d57168d01ae2c980678012010a024d1c7101e20bc3de837f0abe1bbc03790b909961472003d51b02ea001c02482948037006c13b40078032001c00480e30002005c08e805900ca01d4094814302ea052c4c18509001e27ec1f980610ece07fc1bf807901ae157c0bd81a90f161f7a032c2e505d601e2003c0070085016600c8513000618b44fd805880c711d423e80b880b301645b483db16d90176284801880771b4c031402980da13a200fc0970ae1005e01d859f0efe143c03383a50c9200a4210801f0dee106c01d81d30886341c03580ef2a3603140d581f10ece01ec6ec8017009a247c04c8719015e15e414989ee8053192c01d81d300d6036c014806508b601740208007124d019637e87190eaa00ec1d281d300d6111c03285a70d3e001c190406580d603bc302920c80bb00a438c87550c9600ec1d281d300d6036c077877f01ba116c0f980d3019e01741258341000604ec493405d8dfa1c641d2868c80530e9403580ef005203143bf81ab0e6a01742bc845700c901ae1d286490efe17140978e1880cf00ec1d281d30c961bec29b80670882545406d40678efe0e9406285370df601743258649005206ac1f181010c3e03e43688601165e0196146806480b701dc02d4017aa36005a032d51b0012024c41c801515a6153c5b4953526e22cea014c3a5007600a429b81bd03a500a61d2803b00ca19240e993bb00520b4c03381350229019601d81d30a121f92031c61b007100f6332810c80771dfc1d280c50a1e33cc00394a1064500d606f80b68057086c284850f0a26376425c802a8067144c021402d804e16dc30d80f0804f00cc65185130066328c01a8c55005a009c00a8779012e02d40008ca900220d345c3808d17c60224047402d807600b401a8c55016a00540c8880b11521de40198ca30a12325c28994c3195100b601a8c55016a00540c8880f0f52202c3f9885b0ef200cc6518097163600040038509024606dc0538df1192e00b4914859100ca076c05d80bd003a00f460e4031814e37c42c880bb017a00c4228403da7fe1af49db85f104e2472c10f811309e500d6019821b194500ce2c9803c804f144c017400d852a27ec0198035052a27ec019801900120034000802702aa041423a8e371d4211ac2b78a09231a026c8ea84f509fa32ec4184035809601ac01a404b9d56012c4eb405d8bd219e2014c647005101662878018801f003c02c8b0b05ca020a02cc2e905ce0242025c5e70032374c031850704ed007610a801c80670a544fd8078804b009401980591f1610bc2128f431f120acc025832280b301b40194057a54a0022019c0251f263e3c26680330093031413b4025809200947c7404981be0064024859f13d500ce7ad8f911ee60a544fd8cdb001a00e2012c0df052a27ec082401d82ba001c0bc4017802201ea003c1470272005c003863d024d001e00e80170b3e18c42898139028e05d404b8ced1412077400380330216474c8e680731399001e00386a318de102c36a8b19014e028200ec0170a261d6200bc513002e32f406f85e71d3249dc316937323c21dfc39a81df02bd005e00b851301f6009491f80110296007415f83ea803b005c07681750039009600b80ed02ea0c5c00ec001052a27ec17b81051b11005e00b89c3002e170c2dc80fb0c6205b4289814b02ea) (ReplayFast.packedGroup 5 0xc5000618b40008007000a0114a8d803700b201d41df8065069a008405283a5071a006c00740018006001c000951b0019001e0038009000a031418c86850039002600280c5000618b41bb831706260e64019805900160024008802f00a227ec6ec808a8017000c1cc8059000a03143168033008e00e40aa803b107227ec1a38055185a01b43538086800b001c1918007018a000c31680050002011c0188033063e36dc1d2838d07321b5417884a5005a01641338c36800b001c18f82f10646000c062862d07460e94a8d838d00b2001403a800d004e0114030834d0a1e003a002c0c5000618b402384a5005a055401d80248007001c0628003002609da001c2950006008c000828d000a00d402780c500322cbc2f585011bbe383c1578382800b00140b78177003e00f2002c28d0006006459785eb289a167c033400384be008c0008323063e00140018019055e015c01584d30016167c05b804f00d61404029400b808610c400b4005863e0a3412f8023000203141108005007e002c00a81251d4a01a405b806300520132001c323055e097c0118001080e010400080c50092000c025806a808300642cf806703a618f4221805a8047097402e802300660314a8d8011298a0072011c033008e010401886d500be008a02ec29500da01740274003800604da004c08d001101b600189ce80a30adc028406b9c6e0022034c00318d9019e00188d280c7000c49a40578006534a029c2b701d1012e15b80e08093000c771404780064212022c0032121010e0018fcc8083000c8094033800641ea018c003210d00ae001901c804f000c8544017a14e000e00c80170006143c0038513004d00961338c448007001c00183230d0a0064289801d8032005c00dc50f19bd000e00383130566000a00ac33b01c9003601d80748007000c006825d13f6179c029400d8032005c0018015055e006c001800d052a015c0e940158032000c00a801d1cf231a405582b90019007600c80170096102c0368c75125a08fa00ac019000600ac0124003800e000c009c019012e086c020801d0a260484284804f051a01dc10a80170026074c0188159002a035430682d2806301dc09f807d273a3b2a00ec0190a12013c10a80970436005c020815d0a265214287803d0026007417f802787d60c7a00ec1d30a12013c03e800b021607c422d807318e9004e05b8012802b4e7412d4013800227d40008015008e004c031400f80f21a44056800f023607bc08e4009803a086c0048bc9008a143c00ec04300122f4411d80708013009c0248069074a4d5c0198027009201a403d804300ce2bbc1de80e712f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35304 : (runProg 6 (evenMask 217) (s35304,get4 s35304 0) p35304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h38 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118 h120
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,Z7010,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4640 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u34 Z1821 34),(R Z5507 u120 120),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2634 113),(R Z6223 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3774,(R (R Z7208 u82 82) u88 88),(R Z190 u100 100)⟩,⟨Z988,Z4831,Z988,Z988⟩,⟨Z2048,(R Z5766 u100 100),Z2048,Z2048⟩,⟨(R u113 Z2943 113),Z6423,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4122,(R Z7533 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1265 90),(R Z5128 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2269 108),Z5960,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4360 u120 120),Z7802,(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5273 u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2401,Z6099,Z2401,Z2401⟩,⟨(R u127 Z3294 127),Z6809,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7054 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4688,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z5634,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2682,Z6267,Z2682,Z2682⟩⟩,⟨⟨Z249,Z3849,(R Z7277 u82 82),Z249⟩,⟨(R u86 Z1052 86),(R Z4863 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2104 u33 33),(R Z5784 u100 100),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2992,(R Z6464 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z4174,Z7602,(R u65 Z449 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5174,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2326,Z5999,Z2326,Z2326⟩,⟨(R u118 Z3212 118),Z6659,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z690,Z4468,Z690,Z690⟩,⟨Z1542,(R Z5304 u120 120),Z1542,Z1542⟩,⟨(R u108 Z2492 108),(R Z6124 u92 92),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3375,Z6852,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7112 u92 92),(R u65 Z63 65)⟩,⟨Z941,(R Z4728 u120 120),Z941,Z941⟩,⟨Z2006,Z5692,Z2006,Z2006⟩,⟨(R u113 Z2738 113),Z6323,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R Z7339 u92 92),(R u15 Z309 15)⟩,⟨Z1142,Z4894,Z1142,Z1142⟩,⟨(R u34 Z2141 34),Z5839,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3049 127),Z6507,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4216 u100 100),(R Z7670 u92 92),(R u76 Z496 76)⟩,⟨(R Z1390 u92 92),Z5218,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,(R Z6034 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3238 63),Z6713,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,(R Z4516 u100 100),Z718,Z718⟩,⟨Z1623,Z5447,Z1623,Z1623⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z6900,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7154,(R u65 Z130 65)⟩,⟨Z972,(R Z4781 u120 120),Z972,Z972⟩,⟨(R u38 Z2032 38),Z5734,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2855 u120 120),(R Z6375 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z369,Z4006,Z7471,Z369⟩,⟨Z1191,Z5071,Z1191,Z1191⟩,⟨(R u108 Z2174 108),(R Z5861 u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3100 108),Z6580,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4322,Z7715,(R u79 Z550 79)⟩,⟨Z1469,Z5254,Z1469,Z1469⟩,⟨(R u38 Z2368 38),Z6067,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3260 127),(R Z6756 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4564 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5471 u100 100),Z1765,Z1765⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6198 u82 82),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3536,Z6964,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7016,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4656,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u34 Z1831 34),Z5591,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2647,Z6234,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R (R Z7227 u82 82) u92 92),(R u1 Z213 1)⟩,⟨Z1006,(R Z4839 u100 100),Z1006,Z1006⟩,⟨Z2065,(R Z5770 u100 100),Z2065,Z2065⟩,⟨(R u113 Z2953 113),Z6434,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z4138,(R Z7542 u88 88),Z406⟩,⟨Z1273,Z5144,Z1273,Z1273⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5968,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3175,Z6627,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z4368,Z7820,(R u79 Z646 79)⟩,⟨(R u86 Z1528 86),Z5285,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u120 120),(R Z6821 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3652,Z7081,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4698 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5647 u120 120),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6278,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R Z268 u22 22),Z3860,(R Z7291 u82 82),(R Z268 u22 22)⟩,⟨Z1063,(R Z4867 u100 100),Z1063,Z1063⟩,⟨(R Z2109 u33 33),(R Z5788 u100 100),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3003,(R Z6470 u92 92),Z3003,Z3003⟩⟩,⟨⟨Z459,Z4184,(R Z7639 u92 92),Z459⟩,⟨Z1344,Z5183,Z1344,Z1344⟩,⟨Z2338,Z6006,Z2338,Z2338⟩,⟨(R u118 Z3217 118),Z6670,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z694,(R Z4476 u100 100),Z694,Z694⟩,⟨(R u86 Z1546 86),Z5308,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2504,Z6136,Z2504,Z2504⟩,⟨Z3397,Z6860,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,Z7119,(R u1 Z91 1)⟩,⟨Z951,Z4756,Z951,Z951⟩,⟨Z2013,(R Z5710 u100 100),Z2013,Z2013⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6338,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,Z7367,(R u79 Z334 79)⟩,⟨Z1167,Z4903,Z1167,Z1167⟩,⟨(R u34 Z2145 34),Z5845,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3057 127),Z6519,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4232,(R Z7677 u92 92),(R u76 Z500 76)⟩,⟨Z1401,Z5235,Z1401,Z1401⟩,⟨(R u38 Z2356 38),Z6040,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),Z6724,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,Z4530,Z722,Z722⟩,⟨Z1630,(R Z5454 u100 100),Z1630,Z1630⟩,⟨(R u113 Z2533 113),Z6166,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R Z6910 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3741,Z7162,(R Z162 u12 12)⟩,⟨Z976,Z4801,Z976,Z976⟩,⟨Z2036,(R Z5740 u120 120),Z2036,Z2036⟩,⟨(R Z2881 u54 54),(R Z6387 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z376,Z4020,(R (R Z7501 u88 88) u92 92),Z376⟩,⟨Z1201,Z5091,Z1201,Z1201⟩,⟨(R Z2187 u98 98),(R Z5872 u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3114 108),Z6590,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4330 u100 100),Z7727,(R u79 Z557 79)⟩,⟨Z1479,(R Z5258 u100 100),Z1479,Z1479⟩,⟨Z2380,Z6072,Z2380,Z2380⟩,⟨(R u63 Z3265 63),(R Z6765 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4574 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u33 33),Z5488,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2569 113),(R Z6203 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3557,(R Z6975 u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7031,(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4662 u120 120),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1874 38),(R Z5605 u120 120),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2657,(R Z6246 u92 92),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R (R Z7235 u82 82) u92 92),(R u65 Z227 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4853,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5775 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2961,Z6440,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z423 1),Z4146,(R Z7549 u88 88),(R u1 Z423 1)⟩,⟨(R u90 Z1320 90),(R Z5150 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5978,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3200,Z6632,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),Z4444,Z7831,(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),Z5293,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6110,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z6826 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3661,(R Z7088 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z888 u26 26),(R Z4710 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5656,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2700,Z6283,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z285 86),Z3868,(R Z7309 u88 88),(R u86 Z285 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4883,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2125,(R Z5820 u120 120),Z2125,Z2125⟩,⟨(R u90 Z3010 90),(R Z6482 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4196,(R Z7656 u92 92),(R (R Z483 u12 12) u26 26)⟩,⟨Z1363,Z5188,Z1363,Z1363⟩,⟨Z2343,Z6016,Z2343,Z2343⟩,⟨Z3222,Z6691,Z3222,Z3222⟩⟩,⟨⟨Z702,Z4492,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5312,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6142,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,Z6878,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,Z7124,(R u65 Z115 65)⟩,⟨Z963,Z4769,Z963,Z963⟩,⟨Z2022,(R (R Z5714 u100 100) u120 120),Z2022,Z2022⟩,⟨(R u63 Z2814 63),(R Z6358 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3982,(R Z7400 u88 88),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5062,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,Z5849,Z2155,Z2155⟩,⟨Z3068,Z6531,Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4242 u120 120),Z7701,Z512⟩,⟨(R (R Z1418 u12 12) u26 26),Z5241,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2360,(R Z6047 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3251 127),Z6737,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4540,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),Z5460,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6172 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z6925,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3760,(R (R Z7174 u82 82) u88 88),(R Z166 u12 12)⟩,⟨Z980,Z4807,Z980,Z980⟩,⟨Z2040,(R Z5750 u120 120),Z2040,Z2040⟩,⟨(R Z2885 u54 54),(R Z6398 u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z380,Z4032,(R (R Z7506 u88 88) u92 92),Z380⟩,⟨Z1235,(R Z5099 u120 120),Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z5923,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z6600,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4344,Z7775,(R u76 Z602 76)⟩,⟨Z1496,Z5264,Z1496,Z1496⟩,⟨Z2390,Z6080,Z2390,Z2390⟩,⟨(R u63 Z3269 63),Z6776,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4584 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5492,Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6208 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z6981 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z7047 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4676,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,(R (R Z5614 u100 100) u120 120),Z1912,Z1912⟩,⟨Z2666,Z6258,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R Z7262 u82 82),(R u65 Z238 65)⟩,⟨Z1037,Z4858,Z1037,Z1037⟩,⟨Z2084,(R Z5779 u100 100),Z2084,Z2084⟩,⟨(R Z2988 u26 26),(R Z6458 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4160,(R Z7556 u88 88),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5155 u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2300,Z5994,Z2300,Z2300⟩,⟨(R u118 Z3208 118),Z6644,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z669,Z4456,Z7850,Z669⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5297,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2477 u44 44),Z6118,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3335,Z6835,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7107 u92 92),(R u1 Z43 1)⟩,⟨Z934,Z4720,Z934,Z934⟩,⟨Z1999,(R Z5671 u100 100),Z1999,Z1999⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6295 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z300,Z3875,(R Z7317 u88 88),Z300⟩,⟨Z1130,Z4890,Z1130,Z1130⟩,⟨Z2133,Z5827,Z2133,Z2133⟩,⟨(R u63 Z3024 63),Z6498,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4208,(R Z7663 u92 92),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨Z2348,Z6027,Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z6700,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,(R Z4502 u120 120),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5439,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6147,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R Z6889 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7138,(R u65 Z126 65)⟩,⟨Z967,(R Z4774 u100 100),Z967,Z967⟩,⟨Z2028,Z5728,Z2028,Z2028⟩,⟨(R u127 Z2847 127),(R Z6370 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z3998,Z7437,Z353⟩,⟨Z1187,Z5067,Z1187,Z1187⟩,⟨(R u108 Z2166 108),Z5853,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3094 u44 44),Z6575,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4250,Z7709,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1456,Z5246,Z1456,Z1456⟩,⟨Z2364,(R Z6055 u92 92),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4550,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5466 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,(R Z6182 u82 82),Z2541,Z2541⟩,⟨Z3510,(R Z6952 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3764,(R (R Z7188 u82 82) u88 88),(R u76 Z178 76)⟩,⟨Z984,Z4811,Z984,Z984⟩,⟨(R u38 Z2044 38),(R Z5762 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2927 49),Z6414,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z392,(R Z4040 u120 120),(R Z7515 u88 88),Z392⟩,⟨(R Z1259 u26 26),(R Z5117 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2219 108),Z5954,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3152 127),Z6607,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4353,Z7795,(R (R u76 Z612 76) u92 92)⟩,⟨Z1503,(R Z5269 u100 100),Z1503,Z1503⟩,⟨Z2397,Z6090,Z2397,Z2397⟩,⟨(R u63 Z3273 63),(R Z6799 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4632,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R Z5503 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6218 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,Z6991,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,Z7012,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4644,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1822 34),Z5508,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2635 113),(R Z6230 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3793,(R (R Z7211 u82 82) u88 88),Z194⟩,⟨Z989,(R Z4835 u120 120),Z989,Z989⟩,⟨Z2049,(R Z5767 u100 100),Z2049,Z2049⟩,⟨(R u113 Z2946 113),Z6424,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4124,(R Z7535 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1267 90),Z5131,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2271 108),(R Z5962 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3164 127),Z6618,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4362,Z7804,(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5274 u100 100) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6100,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z6815,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7057,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5635 u120 120),Z1923,Z1923⟩,⟨Z2688,Z6268,Z2688,Z2688⟩⟩,⟨⟨(R u38 Z256 38),Z3854,(R Z7279 u82 82),(R u38 Z256 38)⟩,⟨(R u86 Z1053 86),(R Z4864 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2105 u33 33),(R Z5785 u100 100),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2997,(R Z6466 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),Z4176,(R Z7634 u92 92),(R u65 Z450 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5175 u120 120),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2328,Z6002,Z2328,Z2328⟩,⟨(R u118 Z3214 118),Z6662,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z691,Z4470,Z691,Z691⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5305,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u108 Z2493 108),Z6126,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3392,Z6853,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z7114 u92 92),(R u65 Z66 65)⟩,⟨Z948,Z4732,Z948,Z948⟩,⟨Z2007,(R Z5702 u120 120),Z2007,Z2007⟩,⟨(R u113 Z2739 113),Z6327,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R Z7340 u92 92),(R u15 Z320 15)⟩,⟨Z1150,(R Z4898 u120 120),Z1150,Z1150⟩,⟨Z2142,(R Z5840 u120 120),Z2142,Z2142⟩,⟨(R u127 Z3050 127),Z6510,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4224,(R Z7672 u92 92),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z1392 u92 92),(R Z5219 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u38 Z2353 38),(R Z6035 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3239 63),(R Z6719 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,Z4522,Z719,Z719⟩,⟨Z1624,Z5450,Z1624,Z1624⟩,⟨(R u113 Z2530 113),Z6158,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,(R (R Z6905 u82 82) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7155,Z139⟩,⟨Z973,Z4782,Z973,Z973⟩,⟨(R u38 Z2033 38),(R Z5735 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2866,(R Z6378 u88 88),Z2866,Z2866⟩⟩,⟨⟨Z372,Z4008,(R Z7490 u88 88),Z372⟩,⟨Z1192,Z5072,Z1192,Z1192⟩,⟨(R u108 Z2175 108),(R Z5863 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3105 108),Z6586,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4324,Z7717,(R u79 Z551 79)⟩,⟨Z1470,(R Z5255 u120 120),Z1470,Z1470⟩,⟨Z2375,Z6068,Z2375,Z2375⟩,⟨(R u127 Z3261 127),(R Z6757 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4566 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5472 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2550 49),(R Z6199 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,(R Z6971 u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3616,Z7018,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z786 79),Z4658,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u34 Z1834 34),(R Z5598 u100 100),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2652,(R Z6238 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R (R Z7229 u82 82) u92 92),(R u65 Z221 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4846 u120 120),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5771 u100 100) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2955 113),Z6435,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4140,(R Z7543 u88 88),(R u1 Z414 1)⟩,⟨Z1274,(R Z5145 u120 120),Z1274,Z1274⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5970,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3177,Z6628,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4426,Z7822,(R u79 Z647 79)⟩,⟨Z1529,(R Z5289 u120 120),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6106,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z6822 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R (R Z7083 u88 88) u92 92),(R u1 Z36 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4700 u120 120),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1933 38),Z5648,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2697 u100 100),Z6279,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z275,Z3861,(R Z7293 u88 88),Z275⟩,⟨Z1075,Z4879,Z1075,Z1075⟩,⟨Z2110,Z5817,Z2110,Z2110⟩,⟨(R u90 Z3004 90),(R Z6472 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z466,Z4186,(R Z7640 u92 92),Z466⟩,⟨Z1350,(R Z5184 u120 120),Z1350,Z1350⟩,⟨Z2339,Z6007,Z2339,Z2339⟩,⟨(R u118 Z3218 118),Z6671,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z695,Z4482,Z695,Z695⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨(R u49 Z2509 49),Z6138,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,Z6866,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,Z7120,(R u1 Z92 1)⟩,⟨Z952,Z4757,Z952,Z952⟩,⟨Z2015,(R Z5711 u100 100),Z2015,Z2015⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6347,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3954,Z7374,(R u79 Z335 79)⟩,⟨Z1168,Z5058,Z1168,Z1168⟩,⟨Z2146,Z5846,Z2146,Z2146⟩,⟨(R u127 Z3061 127),Z6522,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4236,(R Z7682 u92 92),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨(R u38 Z2357 38),Z6042,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),Z6727,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,Z4532,Z723,Z723⟩,⟨Z1631,Z5456,Z1631,Z1631⟩,⟨(R u113 Z2534 113),Z6167,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z6913 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3756,Z7167,(R Z163 u12 12)⟩,⟨Z977,Z4802,Z977,Z977⟩,⟨Z2037,(R Z5747 u120 120),Z2037,Z2037⟩,⟨(R Z2882 u54 54),(R Z6388 u88 88),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z377,Z4024,(R (R Z7503 u88 88) u92 92),Z377⟩,⟨Z1202,(R Z5092 u100 100),Z1202,Z1202⟩,⟨Z2189,Z5875,Z2189,Z2189⟩,⟨(R Z3119 u92 92),Z6591,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4332 u100 100),Z7731,(R u76 Z593 76)⟩,⟨Z1490,Z5260,Z1490,Z1490⟩,⟨Z2381,Z6075,Z2381,Z2381⟩,⟨(R u63 Z3266 63),(R Z6767 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4576 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u33 33),Z5489,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6204 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3559,(R Z6976 u92 92),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7039 u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4664 u120 120),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1885,Z5607,Z1885,Z1885⟩,⟨Z2658,(R Z6248 u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z7241 u82 82),(R u65 Z232 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4855,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5776 u100 100) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2965,Z6447,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4148,(R Z7551 u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1321 90),(R Z5152 u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5979,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3201 u54 54),Z6639,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,Z7837,(R u79 Z658 79)⟩,⟨(R u86 Z1534 86),Z5294,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2454,Z6112,Z2454,Z2454⟩,⟨Z3323,(R Z6828 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7089 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4712 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5660 u120 120),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u49 Z2717 49),Z6290,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3869,(R Z7311 u88 88),(R u86 Z287 86)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4885,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2128,Z5824,Z2128,Z2128⟩,⟨Z3012,(R Z6483 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R Z484 u26 26),Z4202,(R Z7657 u92 92),(R Z484 u26 26)⟩,⟨Z1364,(R Z5190 u120 120),Z1364,Z1364⟩,⟨Z2344,Z6018,Z2344,Z2344⟩,⟨(R u118 Z3223 118),Z6692,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z705,Z4496,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5432,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6143,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z6880,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,Z7125,(R u65 Z116 65)⟩,⟨Z964,Z4771,Z964,Z964⟩,⟨Z2024,(R Z5715 u100 100),Z2024,Z2024⟩,⟨(R u63 Z2815 63),(R Z6366 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3984,(R Z7404 u88 88),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R Z5063 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u34 Z2156 34),(R Z5850 u120 120),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3071,Z6570,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),(R Z4244 u120 120),Z7702,(R u15 Z524 15)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5243,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2361,Z6050,Z2361,Z2361⟩,⟨(R u127 Z3252 127),Z6744,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4542 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5461 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2538 113),(R Z6174 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z6929,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3761,(R (R Z7176 u82 82) u92 92),(R Z167 u12 12)⟩,⟨Z981,Z4808,Z981,Z981⟩,⟨(R u38 Z2041 38),(R Z5751 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2912,(R Z6399 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z383,Z4034,(R (R Z7508 u88 88) u92 92),Z383⟩,⟨Z1248,Z5100,Z1248,Z1248⟩,⟨Z2215,Z5931,Z2215,Z2215⟩,⟨(R u63 Z3140 63),Z6602,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4348,Z7779,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1497,(R Z5265 u120 120),Z1497,Z1497⟩,⟨Z2393,Z6086,Z2393,Z2393⟩,⟨(R u63 Z3270 63),(R (R Z6794 u88 88) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4588 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,Z5493,Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R Z6210 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,Z6985,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7049 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z794 79),Z4680,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1918 u102 102),(R Z5615 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2667,Z6260,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z7268 u82 82),(R u65 Z239 65)⟩,⟨(R Z1046 u22 22),(R Z4860 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2089,(R (R Z5780 u100 100) u120 120),Z2089,Z2089⟩,⟨(R Z2989 u26 26),(R Z6459 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4164,(R Z7561 u88 88),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5156 u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2312,Z5995,Z2312,Z2312⟩,⟨Z3209,Z6651,Z3209,Z3209⟩⟩,⟨⟨Z671,(R Z4458 u120 120),Z671,Z671⟩,⟨(R u90 Z1538 90),(R Z5300 u120 120),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2478,Z6119,Z2478,Z2478⟩,⟨Z3352,Z6836,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3680,(R Z7109 u92 92),(R u34 (R u1 Z44 1) 34)⟩,⟨Z935,(R Z4722 u120 120),Z935,Z935⟩,⟨Z2001,Z5689,Z2001,Z2001⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6314,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3878,(R Z7319 u88 88),(R u15 Z302 15)⟩,⟨Z1133,(R Z4891 u120 120),Z1133,Z1133⟩,⟨Z2134,Z5828,Z2134,Z2134⟩,⟨(R u63 Z3025 63),Z6499,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4210,(R Z7664 u92 92),(R u76 Z489 76)⟩,⟨Z1382,(R Z5212 u100 100),Z1382,Z1382⟩,⟨Z2349,Z6030,Z2349,Z2349⟩,⟨(R u63 Z3234 63),Z6706,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z714,(R Z4504 u120 120),Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5440 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z6148,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,Z6890,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7144,(R u65 Z127 65)⟩,⟨Z969,Z4777,Z969,Z969⟩,⟨Z2029,(R Z5729 u120 120),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z6371 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z356,Z4000,Z7454,Z356⟩,⟨Z1188,Z5068,Z1188,Z1188⟩,⟨Z2168,(R Z5854 u120 120),Z2168,Z2168⟩,⟨(R Z3095 u44 44),Z6576,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4252,Z7711,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,Z5247,Z1464,Z1464⟩,⟨(R u38 Z2365 38),(R Z6056 u92 92),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3257 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4552,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5467 u100 100),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 Z2543 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R Z6955 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z179,Z3765,(R (R (R Z7203 u82 82) u88 88) u92 92),Z179⟩,⟨Z985,Z4812,Z985,Z985⟩,⟨(R u38 Z2045 38),(R Z5763 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2929 49),Z6416,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z394,Z4044,(R Z7518 u88 88),Z394⟩,⟨(R Z1260 u26 26),Z5120,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2223 108),Z5955,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3153 127),Z6608,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,Z4354,Z7797,Z618⟩,⟨Z1504,(R Z5270 u100 100),Z1504,Z1504⟩,⟨(R Z2398 u102 102),Z6091,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),(R Z6800 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4634,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),Z5504,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6219 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,Z7002,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7013,(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4648,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,Z5587,Z1828,Z1828⟩,⟨(R u113 Z2636 113),(R Z6231 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R (R Z7212 u82 82) u88 88),(R u1 Z200 1)⟩,⟨Z990,Z4836,Z990,Z990⟩,⟨Z2050,(R Z5768 u100 100),Z2050,Z2050⟩,⟨(R u113 Z2947 113),Z6426,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4130,(R Z7536 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1268 90),(R Z5138 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5963 u82 82),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3165 127),Z6619,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4364,Z7812,(R u15 Z634 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5275 u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6818 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7067,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4694,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z5636,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6270,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z258,Z3858,(R Z7282 u82 82),Z258⟩,⟨(R u86 Z1057 86),(R (R Z4865 u100 100) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2107 u33 33),(R (R Z5786 u100 100) u120 120),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u90 Z2998 90),(R Z6467 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4178 u120 120),(R Z7635 u92 92),(R u65 Z452 65)⟩,⟨Z1341,Z5176,Z1341,Z1341⟩,⟨Z2329,Z6003,Z2329,Z2329⟩,⟨Z3215,Z6663,Z3215,Z3215⟩⟩,⟨⟨Z692,Z4472,Z692,Z692⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5306,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u108 Z2497 108),Z6134,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3394,Z6855,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3690,(R Z7115 u92 92),(R (R Z87 u82 82) u98 98)⟩,⟨Z949,Z4751,Z949,Z949⟩,⟨Z2009,(R Z5705 u120 120),Z2009,Z2009⟩,⟨(R u113 Z2743 113),Z6334,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,Z7346,(R u79 Z328 79)⟩,⟨Z1153,(R Z4901 u120 120),Z1153,Z1153⟩,⟨Z2143,Z5843,Z2143,Z2143⟩,⟨(R u127 Z3051 127),Z6511,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4226,(R Z7674 u92 92),(R u76 Z498 76)⟩,⟨Z1393,Z5220,Z1393,Z1393⟩,⟨Z2354,Z6038,Z2354,Z2354⟩,⟨(R u63 Z3241 63),Z6720,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,Z4524,Z720,Z720⟩,⟨Z1628,(R Z5451 u120 120),Z1628,Z1628⟩,⟨(R u113 Z2531 113),Z6159,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z6906 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z7157,Z141⟩,⟨Z974,Z4783,Z974,Z974⟩,⟨(R u38 Z2034 38),Z5736,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2878,(R Z6379 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z374,(R Z4012 u100 100),(R Z7494 u88 88),Z374⟩,⟨Z1199,Z5089,Z1199,Z1199⟩,⟨(R u108 Z2178 108),(R Z5869 u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3109 108),Z6587,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4326,Z7719,(R u79 Z555 79)⟩,⟨Z1471,Z5256,Z1471,Z1471⟩,⟨Z2377,Z6070,Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z6760 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4568 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u33 33),Z5481,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6200 u82 82),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3553,(R Z6973 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7019,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z4660,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1843 u44 44),Z5601,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2655,Z6242,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R (R Z7231 u82 82) u92 92),(R u65 Z225 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4849 u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5772 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),Z6438,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4142,(R Z7546 u88 88),(R u1 Z415 1)⟩,⟨Z1280,Z5146,Z1280,Z1280⟩,⟨(R u108 Z2280 108),(R Z5974 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3196,Z6630,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4432 u100 100),Z7827,(R u79 Z648 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5290,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6107,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z6823 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R Z7084 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4704,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5650 u120 120),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6280,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u86 Z276 86),Z3864,(R Z7307 u88 88),(R u86 Z276 86)⟩,⟨(R u86 Z1110 86),(R Z4880 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2121,Z5818,Z2121,Z2121⟩,⟨(R u90 Z3006 90),(R Z6478 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4188,(R Z7653 u92 92),(R (R Z480 u12 12) u26 26)⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨Z2341,Z6014,Z2341,Z2341⟩,⟨(R u118 Z3220 118),Z6672,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z696,Z4484,Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5310 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z6870,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,Z7121,(R u1 Z102 1)⟩,⟨Z960,(R Z4758 u100 100),Z960,Z960⟩,⟨Z2016,(R Z5712 u100 100),Z2016,Z2016⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z6350 u88 88),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,Z7380,(R u79 Z340 79)⟩,⟨Z1174,Z5060,Z1174,Z1174⟩,⟨(R u34 Z2153 34),(R Z5847 u120 120),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3062 127),Z6523,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4238,(R Z7684 u92 92),(R u90 Z502 90)⟩,⟨Z1412,(R Z5237 u100 100),Z1412,Z1412⟩,⟨Z2358,Z6043,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z6728,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4536,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5457,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2535 113),Z6168,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R Z6914 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z164,Z3758,Z7169,Z164⟩,⟨Z978,(R Z4803 u100 100),Z978,Z978⟩,⟨Z2038,Z5748,Z2038,Z2038⟩,⟨(R Z2883 u54 54),(R Z6390 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z378,Z4028,(R (R Z7504 u88 88) u92 92),Z378⟩,⟨(R Z1203 u22 22),Z5095,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2210 u44 44),Z5879,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,Z6598,Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4340,Z7770,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1494,Z5261,Z1494,Z1494⟩,⟨Z2384,Z6078,Z2384,Z2384⟩,⟨(R u63 Z3267 63),Z6771,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4578 u100 100) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1791 u33 33),Z5490,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2594,(R Z6206 u82 82),Z2594,Z2594⟩,⟨Z3560,(R Z6978 u92 92),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R Z7041 u82 82) u92 92),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4668,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1897 u33 33),(R Z5610 u100 100),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2664,Z6250,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7245 u82 82),(R u65 Z233 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4856 u120 120),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5777 u100 100),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2977,Z6448,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),(R Z4150 u100 100),(R Z7553 u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R Z5153 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5982 u92 92),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3202 u54 54),Z6640,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,Z7839,(R u79 Z659 79)⟩,⟨(R u86 Z1535 86),(R Z5295 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2475 u44 44),(R Z6114 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,Z6830,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7091 u88 88),(R u1 Z41 1)⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨Z1977,(R (R Z5669 u100 100) u120 120),Z1977,Z1977⟩,⟨(R u49 Z2718 49),Z6291,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3873,(R Z7313 u88 88),(R u86 Z290 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4886 u120 120),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2130,(R Z5825 u120 120),Z2130,Z2130⟩,⟨Z3018,(R Z6490 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4204,(R Z7659 u92 92),(R (R Z485 u12 12) u26 26)⟩,⟨Z1366,Z5209,Z1366,Z1366⟩,⟨Z2345,Z6019,Z2345,Z2345⟩,⟨Z3226,Z6698,Z3226,Z3226⟩⟩,⟨⟨Z706,Z4498,Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5433 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),Z6144,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z6882,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,Z7127,(R u65 Z117 65)⟩,⟨Z965,Z4772,Z965,Z965⟩,⟨Z2025,(R Z5716 u100 100),Z2025,Z2025⟩,⟨(R u63 Z2826 63),(R Z6367 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3990,(R Z7407 u88 88),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5065,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2163 108),(R Z5851 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3086,Z6571,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z529 15),Z4246,Z7705,(R u15 Z529 15)⟩,⟨Z1447,(R Z5244 u120 120),Z1447,Z1447⟩,⟨(R u38 Z2362 38),Z6051,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3253 127),Z6747,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4544 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R (R Z6947 u88 88) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3762,(R Z7181 u82 82),(R u76 Z172 76)⟩,⟨Z982,Z4809,Z982,Z982⟩,⟨(R u38 Z2042 38),Z5752,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2920 49),(R Z6402 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z386,Z4036,(R (R Z7509 u88 88) u92 92),Z386⟩,⟨(R Z1256 u26 26),Z5101,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2217 108),Z5943,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3149,Z6603,Z3149,Z3149⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4350,Z7781,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1499,Z5266,Z1499,Z1499⟩,⟨(R Z2395 u102 102),Z6087,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3271 63),(R Z6797 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4624,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R Z5496 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6211 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3582,Z6988,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7050 u82 82),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4682 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5616 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2670,Z6262,Z2670,Z2670⟩⟩,⟨⟨Z244,Z3847,(R Z7274 u82 82),Z244⟩,⟨(R Z1048 u22 22),(R Z4861 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2095,(R Z5782 u100 100),Z2095,Z2095⟩,⟨(R Z2990 u26 26),(R Z6460 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R Z7563 u88 88),(R u65 Z446 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5169 u120 120),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2318,Z5996,Z2318,Z2318⟩,⟨Z3210,Z6652,Z3210,Z3210⟩⟩,⟨⟨Z688,(R Z4460 u120 120),Z688,Z688⟩,⟨(R u90 Z1539 90),Z5301,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2479 u44 44),Z6120,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3357,Z6848,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3682,(R Z7110 u92 92),(R u34 (R u1 Z45 1) 34)⟩,⟨Z939,(R Z4724 u120 120),Z939,Z939⟩,⟨Z2002,(R Z5690 u120 120),Z2002,Z2002⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6315,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3879,Z7321,(R u15 Z305 15)⟩,⟨Z1136,Z4892,Z1136,Z1136⟩,⟨Z2135,(R Z5832 u120 120),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6500,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4212,(R Z7667 u92 92),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),Z5215,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u38 Z2350 38),Z6031,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3235 63),Z6707,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,(R Z4513 u100 100),Z715,Z715⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z6894,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,Z7151,(R u65 Z128 65)⟩,⟨Z970,Z4778,Z970,Z970⟩,⟨Z2030,Z5732,Z2030,Z2030⟩,⟨(R u127 Z2850 127),(R Z6372 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z357,Z4002,Z7468,Z357⟩,⟨Z1189,Z5069,Z1189,Z1189⟩,⟨Z2169,(R Z5857 u120 120),Z2169,Z2169⟩,⟨(R Z3096 u44 44),Z6578,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4318,Z7712,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z5248 u100 100),Z1465,Z1465⟩,⟨(R u38 Z2366 38),Z6058,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3258 127),(R Z6753 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4560 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5469 u100 100),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z6187 u82 82) u92 92),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3519,(R Z6956 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3769,(R (R Z7204 u82 82) u88 88),(R u76 Z181 76)⟩,⟨Z986,Z4827,Z986,Z986⟩,⟨(R u38 Z2046 38),(R Z5764 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2932 49),Z6420,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4046,(R Z7519 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),Z5123,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2224 108),Z5958,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3154 127),Z6614,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4356,Z7799,(R u15 Z619 15)⟩,⟨Z1510,(R Z5271 u100 100),Z1510,Z1510⟩,⟨(R Z2399 u102 102),Z6092,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),(R Z6802 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4636,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z5505,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z6220 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,Z7006,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z7015,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4652,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u34 Z1830 34),(R Z5588 u100 100),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2645,(R Z6232 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R (R Z7214 u82 82) u88 88),(R u1 Z201 1)⟩,⟨Z995,Z4838,Z995,Z995⟩,⟨Z2055,(R Z5769 u100 100),Z2055,Z2055⟩,⟨(R u113 Z2952 113),Z6428,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4132,(R Z7539 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1271 90),Z5141,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2274 108),Z5966,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3166 127),Z6620,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4366,Z7819,(R u79 Z645 79)⟩,⟨(R u90 Z1527 90),(R Z5276 u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),(R Z6820 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7071,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4696,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5637,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R Z2695 u120 120),Z6272,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u38 Z262 38),Z3859,(R Z7287 u82 82),(R u38 Z262 38)⟩,⟨(R u86 Z1058 86),(R Z4866 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2108 u33 33),(R (R Z5787 u100 100) u120 120),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u90 Z3001 90),(R Z6468 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z455,(R Z4180 u120 120),(R Z7636 u92 92),Z455⟩,⟨Z1343,Z5177,Z1343,Z1343⟩,⟨Z2330,Z6004,Z2330,Z2330⟩,⟨Z3216,Z6664,Z3216,Z3216⟩⟩,⟨⟨Z693,(R Z4474 u100 100),Z693,Z693⟩,⟨(R u90 Z1545 90),(R Z5307 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u108 Z2498 108),Z6135,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3395,Z6856,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R Z7117 u92 92),Z88⟩,⟨Z950,Z4753,Z950,Z950⟩,⟨Z2010,(R Z5709 u100 100),Z2010,Z2010⟩,⟨(R u113 Z2745 113),Z6335,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,Z7349,(R u79 Z331 79)⟩,⟨Z1154,(R Z4902 u120 120),Z1154,Z1154⟩,⟨(R u34 Z2144 34),(R Z5844 u120 120),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3056 127),Z6518,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4228,(R Z7675 u92 92),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1399,Z5221,Z1399,Z1399⟩,⟨Z2355,Z6039,Z2355,Z2355⟩,⟨(R u63 Z3244 63),Z6722,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z721,Z4528,Z721,Z721⟩,⟨Z1629,Z5453,Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6160,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R Z6909 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3739,Z7159,Z160⟩,⟨Z975,Z4800,Z975,Z975⟩,⟨Z2035,Z5737,Z2035,Z2035⟩,⟨(R Z2880 u54 54),(R Z6386 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z375,Z4018,(R Z7497 u88 88),Z375⟩,⟨Z1200,Z5090,Z1200,Z1200⟩,⟨Z2181,(R Z5870 u120 120),Z2181,Z2181⟩,⟨(R u108 Z3111 108),Z6588,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4328,Z7722,(R u79 Z556 79)⟩,⟨Z1473,Z5257,Z1473,Z1473⟩,⟨Z2378,Z6071,Z2378,Z2378⟩,⟨Z3264,(R Z6761 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),(R Z4572 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u33 33),(R Z5485 u120 120),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6202 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3555,(R Z6974 u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7021,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4661 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1873 38),Z5604,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2656,Z6244,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R (R Z7234 u82 82) u92 92),(R u65 Z226 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4852,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5774 u100 100),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z6439,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4144,(R Z7548 u88 88),(R u1 Z420 1)⟩,⟨Z1287,(R Z5149 u100 100),Z1287,Z1287⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5975 u88 88),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3198 u54 54),Z6631,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,Z7829,(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),Z5292,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6108,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z6825 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R Z7087 u88 88),(R u1 Z38 1)⟩,⟨(R Z887 u22 22),Z4708,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z5653 u100 100),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6282,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u86 Z281 86),Z3866,(R (R Z7308 u88 88) u92 92),(R u86 Z281 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4881,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2122,Z5819,Z2122,Z2122⟩,⟨(R u90 Z3009 90),(R Z6479 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4194,(R Z7654 u92 92),(R (R Z482 u12 12) u26 26)⟩,⟨Z1356,(R Z5187 u120 120),Z1356,Z1356⟩,⟨Z2342,Z6015,Z2342,Z2342⟩,⟨(R u118 Z3221 118),Z6690,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z697,Z4488,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5311 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z6140,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,Z6873,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,Z7122,(R u1 Z104 1)⟩,⟨Z961,(R Z4765 u120 120),Z961,Z961⟩,⟨Z2019,(R Z5713 u100 100),Z2019,Z2019⟩,⟨Z2806,(R (R Z6354 u88 88) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3980,Z7392,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z5061,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u34 Z2154 34),Z5848,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3063 127),Z6530,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4240,Z7698,(R u90 Z504 90)⟩,⟨(R Z1416 u26 26),Z5240,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u38 Z2359 38),(R Z6046 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),(R Z6736 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4538,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1655 u92 92),Z5458,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2536 113),(R Z6170 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z6920 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3759,Z7171,(R Z165 u12 12)⟩,⟨Z979,Z4806,Z979,Z979⟩,⟨Z2039,Z5749,Z2039,Z2039⟩,⟨Z2884,(R Z6391 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z379,Z4030,(R (R Z7505 u88 88) u92 92),Z379⟩,⟨(R Z1208 u22 22),Z5098,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2212 u44 44),(R Z5887 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z6599,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4342,Z7772,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1495,Z5262,Z1495,Z1495⟩,⟨Z2386,Z6079,Z2386,Z2386⟩,⟨(R u63 Z3268 63),Z6772,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4580 u100 100) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5491 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z6207 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3561,(R Z6979 u92 92),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7042 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z4672,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,(R Z5613 u100 100),Z1911,Z1911⟩,⟨Z2665,Z6252,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R Z7258 u82 82),(R u65 Z237 65)⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨Z2083,(R Z5778 u100 100),Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6450 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4152 u100 100),(R Z7554 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),(R (R Z5154 u100 100) u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,(R Z5983 u92 92),Z2295,Z2295⟩,⟨(R Z3203 u54 54),Z6643,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4454,Z7841,(R u79 Z660 79)⟩,⟨Z1536,Z5296,Z1536,Z1536⟩,⟨(R Z2476 u44 44),(R Z6116 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,Z6832,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3670,(R Z7094 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨Z922,Z4718,Z922,Z922⟩,⟨Z1983,(R Z5670 u100 100),Z1983,Z1983⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3874,(R Z7314 u88 88),(R Z295 u102 102)⟩,⟨Z1129,Z4887,Z1129,Z1129⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R Z6492 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4206,(R Z7660 u92 92),(R u76 Z486 76)⟩,⟨Z1367,Z5210,Z1367,Z1367⟩,⟨Z2347,Z6026,Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z6699,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,Z4500,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5436,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6146,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3452,(R Z6887 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z7137,(R u65 Z118 65)⟩,⟨Z966,Z4773,Z966,Z966⟩,⟨Z2027,Z5725,Z2027,Z2027⟩,⟨(R u127 Z2846 127),(R Z6368 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z3992,Z7412,Z349⟩,⟨Z1181,Z5066,Z1181,Z1181⟩,⟨(R u108 Z2165 108),Z5852,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3092 u44 44),Z6572,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4248,Z7708,(R u15 Z531 15)⟩,⟨Z1452,Z5245,Z1452,Z1452⟩,⟨(R u38 Z2363 38),(R Z6054 u92 92),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3254 127),(R Z6748 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4546,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R Z6951 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3763,(R Z7185 u82 82),(R u76 Z175 76)⟩,⟨Z983,(R Z4810 u120 120),Z983,Z983⟩,⟨(R u38 Z2043 38),(R Z5761 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2921 49),Z6406,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,(R Z4038 u120 120),(R (R Z7511 u88 88) u92 92),Z390⟩,⟨(R Z1257 u26 26),Z5116,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2218 108),Z5951,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3151 127),Z6604,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4352,Z7791,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,⟨(R Z2396 u102 102),Z6088,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3272 63),(R Z6798 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R Z5500 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6212 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3585,Z6989,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7052 u82 82),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4684 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z5632,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2671,Z6266,Z2671,Z2671⟩⟩,⟨⟨Z247,Z3848,(R Z7275 u82 82),Z247⟩,⟨(R u86 Z1051 86),(R Z4862 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2096,(R (R Z5783 u100 100) u120 120),Z2096,Z2096⟩,⟨(R Z2991 u26 26),(R Z6463 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,Z7581,(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5173,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2319,Z5998,Z2319,Z2319⟩,⟨(R u118 Z3211 118),Z6658,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z689,Z4464,Z689,Z689⟩,⟨(R u86 Z1541 86),Z5303,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u108 Z2491 108),(R Z6122 u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3359,Z6849,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R Z7111 u92 92),(R u65 Z62 65)⟩,⟨Z940,(R Z4726 u120 120),Z940,Z940⟩,⟨Z2004,Z5691,Z2004,Z2004⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6319,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R Z7336 u92 92),(R u15 Z308 15)⟩,⟨Z1141,Z4893,Z1141,Z1141⟩,⟨Z2136,(R Z5835 u120 120),Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6503,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4214 u100 100),(R Z7669 u92 92),(R u90 Z495 90)⟩,⟨(R Z1389 u92 92),Z5216,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2351,Z6032,Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z6708,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z716,(R Z4514 u100 100),Z716,Z716⟩,⟨Z1617,Z5443,Z1617,Z1617⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z6898,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7152,(R u65 Z129 65)⟩,⟨Z971,Z4780,Z971,Z971⟩,⟨(R u38 Z2031 38),Z5733,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2852 127),(R Z6374 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z365,Z4004,Z7470,Z365⟩,⟨Z1190,(R Z5070 u120 120),Z1190,Z1190⟩,⟨Z2172,(R Z5860 u120 120),Z2172,Z2172⟩,⟨(R Z3097 u44 44),Z6579,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4320,Z7714,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1468,Z5251,Z1468,Z1468⟩,⟨Z2367,Z6066,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z6755 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4562 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5470 u100 100) u120 120),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2545 49),(R Z6190 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3521,Z6960,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3771,(R (R Z7206 u82 82) u88 88),(R u76 Z184 76)⟩,⟨Z987,(R Z4828 u100 100),Z987,Z987⟩,⟨Z2047,(R (R Z5765 u100 100) u120 120),Z2047,Z2047⟩,⟨(R u113 Z2940 113),Z6422,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z401,Z4048,(R Z7532 u88 88),Z401⟩,⟨(R u90 Z1264 90),Z5125,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,Z5959,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4358 u120 120),Z7800,(R u15 Z620 15)⟩,⟨Z1516,(R Z5272 u100 100),Z1516,Z1516⟩,⟨(R Z2400 u102 102),Z6098,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3293 127),(R Z6803 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4638 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1819 34),(R Z5506 u120 120),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2633 113),(R Z6222 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z7009,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35304 ok35304)
