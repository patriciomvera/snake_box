import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s28479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 1324114369164140550) (lf 963856087936303132) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99740291233317385788735498) (lf 860285396771553322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 9002956965054864048184) (lf 16040911023) (lf 16040911023))) (node (node (lf 9814001136677396004875) (lf 981874339434151964) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 3825639475) (lf 13825114190) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610195) (lf 1098983325056270396) (lf 64327403610195) (lf 64327403610195)) (lf 66528306077785)) (node (node (lf 14161436819) (lf 981891933365026870) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 7896134304032744914996) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 7231871349203642138632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105535)) (node (node (lf 8043618171440365453450) (lf 113259361976336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 122604673957896) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 1098959680724140052) (lf 1876165) (lf 1876165)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318601226) (lf 16107044908) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 13758980293) (lf 860290894866645042) (lf 13758980293) (lf 13758980293)) (node (lf 7852679251) (lf 9003002003250161090620) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758603397) (lf 13691543628) (lf 13758603397) (lf 13758603397)) (node (lf 101716973740181) (lf 109963242799148) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045589) (lf 1044957722250641476) (lf 64327672045589) (lf 64327672045589)) (lf 141303956283577)) (node (node (lf 810733704834072708) (lf 1116999922454822970) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150620029082) (lf 109964048367680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839352759550854397980) (lf 9002893888271801679880) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 1056881)) (node (node (lf 14832345237) (lf 7600977371862391160848) (lf 14832345237) (lf 14832345237)) (node (lf 1026930679425286276) (lf 1004400583371014164) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 9002893904764476096550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211577))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 11745419407) (lf 131953475846196) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 1099000916571226162) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724918087124272316468) (lf 9003002007648207601732) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956871) (lf 13422321708) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 131954818023468) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1004421477716131914) (lf 118211661586583) (lf 118211661586583)) (lf 2056435)) (node (node (lf 12416376969) (lf 13423108180) (lf 12416376969) (lf 12416376969)) (node (lf 106115557187741) (lf 1117010368754810966) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 7231925398996240449556) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 1826971) (lf 105563585773596) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 1004421474092253204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621465800) (lf 828760193340211250) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 107212048072720) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 113262583201856) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1098983324787834936) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 1099005860212703312) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715081) (lf 107214061338670) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 900822192135553076) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 1098993770618060882) (lf 16711885015) (lf 16711885015)) (lf 2105565)) (node (node (lf 972878684649324680) (lf 1080977173353726030) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564859) (lf 860268901815189512) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 7231970434992514236436) (lf 1925315) (lf 1925315)) (lf 3473693)) (node (node (lf 1319057) (lf 819740899725983772) (lf 1319057) (lf 1319057)) (node (lf 972888033719779464) (lf 1004410480183771174) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974477) (lf 9003001997752602951730) (lf 1974477) (lf 1974477)) (lf 3359055)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 8855419025868775440412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1004410480452206634) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 70926084153425) (lf 9003002001051137835064) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1663115) (lf 1335340) (lf 1663115) (lf 1663115)) (node (lf 3557187605) (lf 14362001492) (lf 3557187605) (lf 3557187605)) (node (lf 51132995624981) (lf 909834889686761540) (lf 51132995624981) (lf 51132995624981)) (lf 66527500640313)) (node (node (lf 46732801187861) (lf 109964250529850) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232299) (lf 981883680853753908) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956382669815962) (lf 8560090965708674318344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056383)) (node (node (lf 51131384569877) (lf 136349106503696) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 1004421473286946824) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 9002956945263654748180) (lf 7047274567) (lf 7047274567)) (lf 3457325))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 113261375242286) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679563) (lf 891817741525762098) (lf 1679563) (lf 1679563)) (node (lf 16846332147) (lf 8560199085085080240196) (lf 16846332147) (lf 16846332147))) (node (node (lf 112160656195722) (lf 1335380) (lf 112160656195722) (lf 112160656195722)) (node (lf 134702322573461) (lf 981883680853491756) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 122608834707526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303956185305)) (node (node (lf 1237139) (lf 918841539252813888) (lf 1237139) (lf 1237139)) (node (lf 35738222026805) (lf 112163608494156) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666272924) (lf 8560280116893024223240) (lf 121510666272924) (lf 121510666272924)) (lf 2105585)) (node (node (lf 270351) (lf 7896134284241535614992) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 1004406080929234964) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361843598311524) (lf 6936777505910978658346) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506491))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 13423263798) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 1004410481391730744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087123332661300) (lf 945866977925791818) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 13892706443) (lf 113262784528428) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 6715425586424339398702) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1098989372571549770) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846315739)) (node (node (lf 12416458901) (lf 136352864952440) (lf 12416458901) (lf 12416458901)) (node (lf 12685107357) (lf 981896874993287244) (lf 12685107357) (lf 12685107357)) (node (lf 942147) (lf 8560090972305744085012) (lf 942147) (lf 942147)) (lf 3457291)) (node (node (lf 1564815) (lf 131951865233436) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 1044957719029415956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 846774591849726002) (lf 7181262891) (lf 7181262891)) (lf 3342661))) (node (node (node (lf 1188959098322862084) (lf 1116999919636250640) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11289920813158069854226) (lf 136352327729216) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 63228026216531) (lf 891817742196850748) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 9003056058540317540434) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1116999921649516590) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 7896071253637961613364) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 1098997069152944216) (lf 51133398278219) (lf 51133398278219)) (lf 2007229)) (node (node (lf 3959660571) (lf 131954482479188) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 1004396184519131144) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 9002857866071852417044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 1400995) (lf 8043618171436002656284) (lf 1400995) (lf 1400995)) (node (lf 1044953874296242312) (lf 105014501179430) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584211051) (lf 9002857885863061717048) (lf 7584211051) (lf 7584211051)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 12482723884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1004418177033715754) (lf 1679437) (lf 1679437)) (node (lf 1657395039200673872) (lf 8117450201319434911804) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 13624369291) (lf 13087703092) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 131955757547606) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 122608700489796) (lf 51133264076869) (lf 51133264076869)) (lf 136905775554793)) (node (node (lf 10182981059645083369476) (lf 927848738104918074) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399648923) (lf 8043699250522946633782) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 8560117987306438590472) (lf 6241869853) (lf 6241869853)) (lf 1958111)) (node (node (lf 10537361557) (lf 7527082309176361648144) (lf 10537361557) (lf 10537361557)) (node (lf 11953940565911115702338) (lf 1044957718224109576) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577798375) (lf 9003056024455457079316) (lf 16577798375) (lf 16577798375)) (lf 3162419))) (node (node (node (lf 172037) (lf 3277173) (lf 172037) (lf 172037)) (node (lf 4094009387) (lf 102266661453876) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 945860937054306354) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 1044942872669454404) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 14631329882) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 102260219002924) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419557713788998) (lf 990900782491205702) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9445854497302812360920)) (node (node (lf 12282159251) (lf 963877535526600768) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 963883583377424462) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241853521) (lf 7748380189865518874644) (lf 6241853521) (lf 6241853521)) (lf 17248952513)) (node (node (lf 1319067) (lf 981863889644453904) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 1004411578487455764) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 9002839863767970807850) (lf 136904835915977) (lf 136904835915977)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (node (lf 16174669969) (lf 136351656640566) (lf 16174669969) (lf 16174669969)) (node (lf 7583965263) (lf 105015709139000) (lf 7583965263) (lf 7583965263)) (node (lf 16712114357) (lf 8117513259410799607882) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842263877932630150) (lf 131954482479148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 837765193840148526) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 122610311200848) (lf 1777753) (lf 1777753)) (lf 16846119099)) (node (node (lf 14564139157) (lf 963882483530252364) (lf 14564139157) (lf 14564139157)) (node (lf 12685058205) (lf 1117005965339295822) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 7305739396888977145876) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 4362346525) (lf 109961632120860) (lf 4362346525) (lf 4362346525)) (node (lf 128107668906183) (lf 1004396186532397094) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925291) (lf 882803388868755506) (lf 1925291) (lf 1925291)) (lf 3293511))) (node (node (node (lf 9731907719) (lf 878307490923020316) (lf 9731907719) (lf 9731907719)) (node (lf 133603213615283) (lf 14631370842) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361377491) (lf 945860937725395004) (lf 133605361377491) (lf 133605361377491)) (lf 16577650871)) (node (node (lf 10134659219) (lf 927848737702264884) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 963880283500363828) (lf 12416639157) (lf 12416639157)) (node (lf 12765561280206010400794) (lf 1099000919389798492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1056891)) (node (node (lf 10537361547) (lf 1080983770423492698) (lf 10537361547) (lf 10537361547)) (node (lf 12953559225) (lf 1004406080123928584) (lf 12953559225) (lf 12953559225)) (node (lf 860261) (lf 8117450179329202356244) (lf 860261) (lf 860261)) (lf 3178789)) (node (node (lf 160535408902148) (lf 927851484870721564) (lf 160535408902148) (lf 160535408902148)) (node (lf 58829979623499) (lf 972882534013272102) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449731119) (lf 8117450199120411656248) (lf 7449731119) (lf 7449731119)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 13825065004) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132727140421) (lf 1098983323848310826) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248952553) (lf 1098981670956695612) (lf 17248952553) (lf 17248952553))) (node (node (lf 13758603403) (lf 12886237248) (lf 13758603403) (lf 13758603403)) (node (lf 7852236853) (lf 136355548954736) (lf 7852236853) (lf 7852236853)) (node (lf 48933972254741) (lf 1004421477313478724) (lf 48933972254741) (lf 48933972254741)) (lf 136905775456441)) (node (node (lf 99516339626131) (lf 981886984287633466) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260109979) (lf 927851486883987514) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820749) (lf 882780299124572168) (lf 6241820749) (lf 6241820749)) (lf 2105473)) (node (node (lf 10805813397) (lf 837748701165731856) (lf 10805813397) (lf 10805813397)) (node (lf 97926681115943859833552900) (lf 1004393986301149204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 846767994779959334) (lf 16040911015) (lf 16040911015)) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 113261777895476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 43435743043599) (lf 1004423675128807474) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 8560235113882099269700) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 16644595832) (lf 5301723147) (lf 5301723147)) (node (lf 1098979476296319124) (lf 981890277923356716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415315) (lf 1098987173548294214) (lf 135804250415315) (lf 135804250415315)) (lf 9445854497302006923448)) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 119860189937748) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337443753263136) (lf 6936741465019331723284) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3285391)) (node (node (lf 1826977) (lf 10469343260) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 122605479264276) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 882798990822244394) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 11208351879) (lf 11208351879)) (node (lf 16107552912) (lf 131953878499386) (lf 16107552912) (lf 16107552912)) (node (lf 5436448785) (lf 1004421476508172344) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 990910671452045392) (lf 2023543) (lf 2023543))) (node (node (lf 1225023081257508872) (lf 878307492130979886) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 9076653869361651925158) (lf 6863008549512073887796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 972892981051457618) (lf 8120901717) (lf 8120901717)) (lf 2056381)) (node (node (lf 14564139145) (lf 113262784577614) (lf 14564139145) (lf 14564139145)) (node (lf 516155) (lf 9150566962934502342742) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 7969822183543728963604) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 532513) (lf 6862999529118679597084) (lf 532513) (lf 532513)) (node (lf 119310502109321) (lf 1004403883113906214) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974507) (lf 990889780731052082) (lf 1974507) (lf 1974507)) (lf 3244363))) (node (node (node (lf 13490069641) (lf 927831143905607708) (lf 13490069641) (lf 13490069641)) (node (lf 8929043885775664726162) (lf 13690896460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 990896933999181884) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 66528440393785)) (node (node (lf 12013723795) (lf 878307492667850806) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 918833285667848244) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 7231790284410349322248) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 14698111123) (lf 8855139796094808195088) (lf 14698111123) (lf 14698111123)) (node (lf 17248559289) (lf 1004411577682149384) (lf 17248559289) (lf 17248559289)) (node (lf 1908965) (lf 9002920916466635718676) (lf 1908965) (lf 1908965)) (lf 3326245)) (node (node (lf 30239724199943) (lf 8043699236229295472668) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829174300683) (lf 1044940128051331110) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194287) (lf 972878680488017976) (lf 16175194287) (lf 16175194287)) (lf 3473755))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 981870486714220572) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 860288695306485802) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 8117540271112959230008) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171595) (lf 981891931620196380) (lf 1171595) (lf 1171595)) (node (lf 31339638579221) (lf 119860592590926) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 1099000917242314812) (lf 48933972369429) (lf 48933972369429)) (lf 66528306077753)) (node (node (lf 7748434236364146507923) (lf 1080971125167358006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 8043708256622689763380) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8191345281055680184474) (lf 8560036922513145774088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056439)) (node (node (lf 1286173) (lf 9664364560) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 945860934235734024) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 7969939277134040809492) (lf 16443547845) (lf 16443547845)) (lf 3244331))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 16643981356) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758980293) (lf 1004406082942500914) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 891820483728162884) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571773572) (lf 13691805772) (lf 85771571773572) (lf 85771571773572)) (node (lf 134702591025331) (lf 918833285130780716) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 1098986074036666436) (lf 64327135043605) (lf 64327135043605)) (lf 136905641238745)) (node (node (lf 1237015) (lf 109964049014848) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1080973874617516096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 945830694042075144) (lf 14832853197) (lf 14832853197)) (lf 8657969217)) (node (node (lf 14832607389) (lf 7896125277042280857616) (lf 14832607389) (lf 14832607389)) (node (lf 1026932878448541828) (lf 860288693830090772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1098969576328790054) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 860290895269298232) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724918087124272185396) (lf 9003056050843736145988) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 11745239183) (lf 13423370284) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 136352864600108) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 1004423676739420234) (lf 135804116164759) (lf 135804116164759)) (lf 2056427)) (node (node (lf 14563860617) (lf 13423370324) (lf 14563860617) (lf 14563860617)) (node (lf 12953559227) (lf 1080983770759037018) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 801722102901522452) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 1237135) (lf 13423050780) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 990896931314827284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621449416) (lf 7969822200036403380274) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 963877532305375248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 12885590080) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1099000916973879352) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 8117540285406610391122) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 963877534318641198) (lf 1187977) (lf 1187977)) (node (lf 35737953558581) (lf 837768492375031860) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885001) (lf 1099000918718709842) (lf 16711885001) (lf 16711885001)) (lf 2105533)) (node (node (lf 972878685320429704) (lf 1117005970372755534) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1564855) (lf 1004384089891045384) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 846758099175309332) (lf 1925283) (lf 1925283)) (lf 3490077)) (node (node (lf 1581217) (lf 7084387479601361141788) (lf 1581217) (lf 1581217)) (node (lf 1044945627757707400) (lf 1004411579695415334) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1876173) (lf 9003056040948131495986) (lf 1876173) (lf 1876173)) (lf 3408207)))) (node (node (node (node (lf 9518817189505810874372) (lf 3514795) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1035927981531652258) (lf 11677319212) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 891817740988891178) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792662138960) (lf 7453367414664683094076) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11476787339) (lf 1597484) (lf 11476787339) (lf 11476787339)) (node (lf 7852171315) (lf 14630469716) (lf 7852171315) (lf 7852171315)) (node (lf 64327135158341) (lf 1004413780731969604) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950943320)) (node (node (lf 10182836931262867980292) (lf 918836589504331834) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 1080962874132299828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 9002812823478508863496) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 10478164982626875818004) (lf 927820693310373904) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 990896930509520904) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 9002983966861419020308) (lf 7047274535) (lf 7047274535)) (lf 3359023))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 11677630510) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832738501) (lf 1004411580500721714) (lf 14832738501) (lf 14832738501)) (node (lf 16443662547) (lf 945863679390908484) (lf 16443662547) (lf 16443662547))) (node (node (lf 112160656146564) (lf 1597524) (lf 112160656146564) (lf 112160656146564)) (node (lf 103916265447573) (lf 100061195714604) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1004418178912763974) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 1237127) (lf 927847087293972544) (lf 1237127) (lf 1237127)) (node (lf 35738222026797) (lf 981896882375311436) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 9003056017858387312648) (lf 1827035) (lf 1827035)) (lf 2105537)) (node (node (lf 221207) (lf 8855364976076177129488) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 882810540257738772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098150) (lf 9002812842170206535722) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3522875))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 112162400469046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 891817741928415288) (lf 5436465229) (lf 5436465229)) (node (lf 16712114419) (lf 972888576092667978) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 119857706909740) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 810743596075876398) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1099000918181838922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846315707)) (node (node (lf 14563942549) (lf 136352865214584) (lf 14563942549) (lf 14563942549)) (node (lf 106115557138589) (lf 963883575726997582) (lf 106115557138589) (lf 106115557138589)) (node (lf 13060808272824844976194) (lf 9002812830075578630164) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3375377)) (node (node (lf 1826959) (lf 136349911810076) (lf 1826959) (lf 1826959)) (node (lf 119310502125765) (lf 1098983322371915796) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958123) (lf 7969840214434912895026) (lf 1958123) (lf 1958123)) (lf 3162439))) (node (node (node (lf 1188959098322862084) (lf 10940022812) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11289920815357093109778) (lf 13691846732) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 63228026183699) (lf 1004411581171810364) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 9003002018643323879512) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 878304193998700596) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262908980) (lf 8043645206227906461748) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 67626206978123) (lf 1099000919121363032) (lf 67626206978123) (lf 67626206978123)) (lf 16443482301)) (node (node (lf 6107144219) (lf 136352529055828) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 860288693024784392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 882786896194338836) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 1466531) (lf 900825489059872796) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 122606687223846) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 882806687403638840) (lf 7584211047) (lf 7584211047)) (lf 3162451)))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 12885426220) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1004421475568648234) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194345) (lf 909830484191166524) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (node (lf 3825639445) (lf 136353804124246) (lf 3825639445) (lf 3825639445)) (node (lf 64327672078421) (lf 945863686705791044) (lf 64327672078421) (lf 64327672078421)) (lf 136905775554777)) (node (node (lf 83418980840616371454885892) (lf 102265520816186) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399583387) (lf 900825491073138746) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 9002839845076273135624) (lf 51133398294605) (lf 51133398294605)) (lf 1958079)) (node (node (lf 103914386186389) (lf 7600869285471334072336) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953868503918561476612) (lf 1098983321566609416) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257863) (lf 6936741474914936373286) (lf 15638257863) (lf 15638257863)) (lf 3195187))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 164930771066922) (lf 105565196386356) (lf 164930771066922) (lf 164930771066922)) (node (lf 44535523139655) (lf 1004418177570586674) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 1098986069003206724) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 16107462768) (lf 3154255887) (lf 3154255887)) (node (lf 846777897163571348) (lf 981886979388424236) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104419557713788950) (lf 1004423676470984774) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445854497302812360888)) (node (node (lf 14429642899) (lf 981890282822516800) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 981897981886939214) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337443753328720) (lf 9002758786880050085908) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3162371)) (node (node (lf 1319063) (lf 1080943082922999824) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 909832138022010900) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803301) (lf 7231970447087142141994) (lf 136905372803301) (lf 136905372803301)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 878297594512916496) (lf 10134560903) (lf 10134560903)) (node (lf 16174817425) (lf 13423296570) (lf 16174817425) (lf 16174817425)) (node (lf 5436465169) (lf 945860937456959544) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205941) (lf 972892974139195472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 136350381572140) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 864786791604420654) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 127556167467088) (lf 5973401685) (lf 5973401685)) (lf 2056437)) (node (node (lf 12416458889) (lf 981896882039767116) (lf 12416458889) (lf 12416458889)) (node (lf 864795044787683484) (lf 9150666037728258162766) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876163) (lf 7453313349478921994260) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 270365) (lf 85767544471580) (lf 270365) (lf 270365)) (node (lf 119310502125705) (lf 860285396503117862) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 9002893911361545863218) (lf 16040943787) (lf 16040943787)) (lf 3342663))) (node (node (node (lf 13490004103) (lf 109962102800412) (lf 13490004103) (lf 13490004103)) (node (lf 133603213631667) (lf 16107765872) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 1004418178241675324) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9150697582724241866934)) (node (node (lf 10403094675) (lf 963877534721294388) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 981894682009878580) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191374874) (lf 1099005865245966440) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1056879)) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 12550643867) (lf 12550643867)) (node (lf 12953559201) (lf 882810539452432392) (lf 12953559201) (lf 12953559201)) (node (lf 7852564549) (lf 8560172037099036901396) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 160535408967684) (lf 981894680399265820) (lf 160535408967684) (lf 160535408967684)) (node (lf 50032947060747) (lf 1004421475300212774) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194347) (lf 9002893914660080746552) (lf 16175194347) (lf 16175194347)) (lf 3277145)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 688172) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249052440094493458500) (lf 1099000916034355242) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1974505) (lf 9002956967253887303740) (lf 1974505) (lf 1974505))) (node (node (lf 10537279621) (lf 13087801408) (lf 10537279621) (lf 10537279621)) (node (lf 64325524299797) (lf 819754091852234796) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610133) (lf 990899682979577924) (lf 64327403610133) (lf 64327403610133)) (lf 136905775325369)) (node (node (lf 10537312389) (lf 981891933633462330) (lf 10537312389) (lf 10537312389)) (node (lf 138001260044443) (lf 927843783457488954) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 7748515291257270468616) (lf 6241820701) (lf 6241820701)) (lf 8658034801)) (node (node (lf 12684894365) (lf 918844284810657808) (lf 12684894365) (lf 12684894365)) (node (lf 1026932878649893058) (lf 860280997248581652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 7969840207837843128358) (lf 16577781959) (lf 16577781959)) (lf 3326259))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 12080283700) (lf 11745452199) (lf 11745452199)) (node (lf 12322920481182758551566) (lf 1044940128856637490) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66528306159701) (lf 9002956971651933814852) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723143) (lf 102265520603180) (lf 5301723143) (lf 5301723143)) (node (lf 1098981675319574676) (lf 112163608428588) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748119) (lf 1099000917913403462) (lf 119311441748119) (lf 119311441748119)) (lf 9445854496202495295672)) (node (node (lf 10134659209) (lf 1116999922857476160) (lf 10134659209) (lf 10134659209)) (node (lf 33538661785629) (lf 131954818023508) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337443484827680) (lf 9002776801278559600660) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3318163)) (node (node (lf 1269911) (lf 95667980976156) (lf 1269911) (lf 1269911)) (node (lf 127007083520135) (lf 945860935041040404) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117024664621465828) (lf 8560172049193664806954) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 109964250185744) (lf 13355835527) (lf 13355835527)) (node (lf 131954281660560) (lf 136351925076026) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843418129) (lf 990896933730746424) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147479) (lf 1044953867785797712) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 109964250431534) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 7084369478396991160372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486510676) (lf 1004421478253002834) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 16846135485)) (node (node (lf 828750302433935496) (lf 963883583041880142) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516151) (lf 122606687084582) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 8117396136133673811988) (lf 1892547) (lf 1892547)) (lf 3326229)) (node (node (lf 1319069) (lf 7084360458003596869660) (lf 1319069) (lf 1319069)) (node (lf 128106595131529) (lf 860290894061338662) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925325) (lf 1098976173398556722) (lf 1925325) (lf 1925325)) (lf 3375437))) (node (node (node (lf 900799099506311300) (lf 927848736091652124) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061900174174208146) (lf 119860458373196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 1004423675799896124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528440295513)) (node (node (lf 14161207443) (lf 918841538581725238) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 8043699249423435006004) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 7748299118475156291592) (lf 120410684874907) (lf 120410684874907)) (lf 2105591)) (node (node (lf 12550627467) (lf 98965710602256) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 909832137216704520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443580645) (lf 972858889278717972) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 56628540203047) (lf 927827290783072284) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979607051) (lf 1044957720237375526) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943823) (lf 1044936275599687736) (lf 16040943823) (lf 16040943823)) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1080949679992766492) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455051) (lf 860290894329774122) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 8560262128882793775160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269899) (lf 1080971123422527516) (lf 1269899) (lf 1269899)) (node (lf 64325255864371) (lf 131955220676686) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 891820491177246788) (lf 51132995625029) (lf 51132995625029)) (lf 66528305946681)) (node (node (lf 1220629) (lf 864793393975787578) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8855364995867386429492) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 9002758780282980319240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431)) (node (node (lf 33537051025429) (lf 119856431841296) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 1004418174752014344) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8117513229723985657876) (lf 1892455) (lf 1892455)) (lf 3260715))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 13423198254) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738507) (lf 882810542271004722) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 909834882237677636) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555354756) (lf 13825761358) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 103915996995733) (lf 98961684070444) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632900) (lf 1099000917779185732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641238713)) (node (node (lf 5838659591) (lf 109964250579008) (lf 5838659591) (lf 5838659591)) (node (lf 9224227823600260169882) (lf 981890277923520576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 8117513223126915891208) (lf 14832853149) (lf 14832853149)) (lf 1056833)) (node (node (lf 8117414157133615939732) (lf 8855355968876922372112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 1004403881905946644) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 9002956955159259398182) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 16040452239) (lf 102266795671606) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998050958) (lf 1004406083345154104) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434528969722038816768052) (lf 1098987168514834502) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892722831) (lf 112161125400620) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 1080977167783411756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1044946177043005514) (lf 135804116066455) (lf 135804116066455)) (lf 2056411)) (node (node (lf 14564139159) (lf 117661167542358) (lf 14564139159) (lf 14564139159)) (node (lf 103916399665309) (lf 7896134317226884448332) (lf 103916399665309) (lf 103916399665309)) (node (lf 843843) (lf 7748434233061047418900) (lf 843843) (lf 843843)) (lf 3293449)) (node (node (lf 1564823) (lf 112160655638556) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 1004423673115541524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 9002839868166017318962) (lf 1925227) (lf 1925227)) (lf 3260741))) (node (node (node (lf 1122313) (lf 981891930814890000) (lf 1122313) (lf 1122313)) (node (lf 63225878470707) (lf 119859653066816) (lf 63225878470707) (lf 63225878470707)) (node (lf 63227757764691) (lf 882810542942093372) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 9002984000946279481426) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319057) (lf 981891932828155950) (lf 1319057) (lf 1319057)) (node (lf 66524279136309) (lf 900825490670485556) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354006221000) (lf 1004423677678944344) (lf 136354006221000) (lf 136354006221000)) (lf 17248788669)) (node (node (lf 972878685320413320) (lf 119857706909780) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564847) (lf 860278797419986952) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 7969840197942238478356) (lf 1990851) (lf 1990851)) (lf 3522845)) (node (node (lf 12953329809) (lf 900822190524940316) (lf 12953329809) (lf 12953329809)) (node (lf 8560262138234951729288) (lf 909832139229970470) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957100675276) (lf 846777890384609336) (lf 131957100675276) (lf 131957100675276)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 12080021548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1004411579963850794) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723024) (lf 882808886426894396) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 16107044948) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 107757508788287) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445950812216)) (node (node (lf 10182981046450943836164) (lf 918841538850160698) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 837769591886659638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 7231952413996934955016) (lf 6241869909) (lf 6241869909)) (lf 2023647)) (node (node (lf 85837127663781805736280084) (lf 1080943082922672144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 1004423672310235144) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8560280123490093989908) (lf 6912794663) (lf 6912794663)) (lf 3506479))) (node (node (node (lf 73733) (lf 3178869) (lf 73733) (lf 73733)) (node (lf 1053944578863022218) (lf 136351119769646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679557) (lf 1004413779524010034) (lf 1679557) (lf 1679557)) (node (lf 16443662515) (lf 972885277557784644) (lf 16443662515) (lf 16443662515))) (node (node (lf 112160656195716) (lf 14362894422) (lf 112160656195716) (lf 112160656195716)) (node (lf 134702859493557) (lf 109963645501484) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 972886383981690950) (lf 48934106587207) (lf 48934106587207)) (lf 141303956054201)) (node (node (lf 1499287) (lf 927848738507571264) (lf 1499287) (lf 1499287)) (node (lf 35738222026781) (lf 1080976074177642572) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 6789149498030877360148) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 221199) (lf 9150512881256066826256) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 1004410478975811604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 6936804527508742930474) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3277117))) (node (node (node (lf 4764917767) (lf 878287698908119056) (lf 4764917767) (lf 4764917767)) (node (lf 12953444497) (lf 12214501430) (lf 12953444497) (lf 12953444497)) (node (lf 62127843434573) (lf 1004411580903374904) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662517) (lf 990902974870585418) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706439) (lf 119859854393388) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 819750795330633774) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 122609640030288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846250203)) (node (node (lf 12416360585) (lf 927853686511222860) (lf 12416360585) (lf 12416360585)) (node (lf 12953559221) (lf 981897974504915022) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 6936804515414115024916) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 8191210140627507527822) (lf 810733698323677212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595147973) (lf 1099000914557960212) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056427) (lf 8117414167024857743410) (lf 2056427) (lf 2056427)) (lf 3211591))) (node (node (node (lf 145136138895364) (lf 878300893853155356) (lf 145136138895364) (lf 145136138895364)) (node (lf 102816619602099) (lf 13826064462) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 909832140706365500) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781975)) (node (node (lf 3422740499) (lf 878307492533633076) (lf 3422740499) (lf 3422740499)) (node (lf 1405189058732695604) (lf 927851486481334324) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 51133398212635) (lf 1044957723861254236) (lf 51133398212635) (lf 51133398212635)) (lf 1810621)) (node (node (lf 6107389979) (lf 981902379597906006) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 1004403881100640264) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 7748515297854340235284) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 160532187676676) (lf 864776895999770652) (lf 160532187676676) (lf 160532187676676)) (node (lf 50033081294923) (lf 945860936248999974) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 7748515317645549535288) (lf 7584211023) (lf 7584211023)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1638444) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132727140427) (lf 990896932791222314) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974511) (lf 8117477222917199183932) (lf 1974511) (lf 1974511))) (node (node (lf 10537279627) (lf 13087719478) (lf 10537279627) (lf 10537279627)) (node (lf 7852204085) (lf 131956025983066) (lf 7852204085) (lf 7852204085)) (node (lf 51133264076821) (lf 1004418178778546244) (lf 51133264076821) (lf 51133264076821)) (lf 136905775554745)) (node (node (lf 10182981059645553156100) (lf 107214866645050) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393259) (lf 864793388674187322) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 846751502105542664) (lf 51133398294557) (lf 51133398294557)) (lf 1827007)) (node (node (lf 12684861595) (lf 810727103401459728) (lf 12684861595) (lf 12684861595)) (node (lf 11953940561512599404548) (lf 1099000913752653832) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 9002812839971183280166) (lf 15638257831) (lf 15638257831)) (lf 3227955))) (node (node (node (lf 565253) (lf 3342709) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 13423247412) (lf 1433647) (lf 1433647)) (node (lf 61028331806795) (lf 1004421476105519154) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315699) (lf 7969939303522319876164) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 16644333688) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675520925874) (lf 109964048203820) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12618104419557713690646) (lf 1044943978019749958) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9445854497302812229816)) (node (node (lf 12282159239) (lf 981891934036115520) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977645) (lf 1080977173689270350) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585317652275527712) (lf 6567806583544469602324) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3187075)) (node (node (lf 1319055) (lf 1116971880478834704) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 1004413777510744084) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 846770193803214890) (lf 136904835899593) (lf 136904835899593)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 12886327440) (lf 112162668904506) (lf 12886327440) (lf 12886327440)) (node (lf 62127843434513) (lf 1004418177973239864) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443547829) (lf 990907372917112912) (lf 16443547829) (lf 16443547829))) (node (node (lf 1225023081257508878) (lf 136352529055788) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 135801968418967) (lf 927851486078681134) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882133) (lf 127558314950736) (lf 66526426882133) (lf 66526426882133)) (lf 16846332093)) (node (node (lf 14563942537) (lf 1080976073842098252) (lf 14563942537) (lf 14563942537)) (node (lf 1564735) (lf 981902372551442516) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 828743700665794580) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 4362346513) (lf 981870486713892892) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 1004400584578973734) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 9002902918560800620594) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 9731907717) (lf 109964250284060) (lf 9731907717) (lf 9731907717)) (node (lf 6863008549520194945170) (lf 16644636792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 972882535489667132) (lf 981902380672499858) (lf 981902380672499858)) (lf 2039929)) (node (node (lf 12013707411) (lf 981891933230809140) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 1080973873812209716) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388745191309338) (lf 1099005867393450088) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1007727)) (node (node (lf 14698127515) (lf 1117024662070427760) (lf 14698127515) (lf 14698127515)) (node (lf 17248559293) (lf 1004410478170505224) (lf 17248559293) (lf 17248559293)) (node (lf 958565) (lf 9002893894868871446548) (lf 958565) (lf 958565)) (lf 3260709)) (node (node (lf 1315106070263595012) (lf 1080973872201596956) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 58829040082955) (lf 990896932522786854) (lf 58829040082955) (lf 58829040082955)) (node (lf 16175194343) (lf 7969885253729721565240) (lf 16175194343) (lf 16175194343)) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 10994736874783114616842) (lf 14362001452) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1495245659191222346) (lf 860288695843356722) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 2105585) (lf 8560262131081817030716) (lf 2105585) (lf 2105585))) (node (node (lf 13758505093) (lf 1638563) (lf 13758505093) (lf 13758505093)) (node (lf 7852171285) (lf 837768490630152236) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045637) (lf 1004423676336767044) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283625)) (node (node (lf 12147990677) (lf 1080966176089964602) (lf 12147990677) (lf 12147990677)) (node (lf 7010609527555859234970) (lf 981886979388637242) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241755165) (lf 8117450172732132589576) (lf 6241755165) (lf 6241755165)) (lf 1056889)) (node (node (lf 14832378013) (lf 927851484065415184) (lf 14832378013) (lf 14832378013)) (node (lf 918844288368394372) (lf 1004396185324437524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 882796791798988838) (lf 16577781927) (lf 16577781927)) (lf 3424567))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (node (lf 11745452175) (lf 117659824472116) (lf 11745452175) (lf 11745452175)) (node (lf 12322920481182758518798) (lf 1044957721042681906) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528306045013) (lf 8117540277710028996676) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301985295) (lf 107215269134380) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675520925844) (lf 113263120072748) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804250415303) (lf 122609103142986) (lf 135804250415303) (lf 135804250415303)) (lf 8255332443)) (node (node (lf 12416376981) (lf 112163609403468) (lf 12416376981) (lf 12416376981)) (node (lf 11658617006051033448476) (lf 136352864600148) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 843877) (lf 6789203541226405904404) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 1269903) (lf 98966515908636) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 1004418175557320724) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 8117513241818613563434) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 918841536031588368) (lf 11208417415) (lf 11208417415)) (node (lf 131954281660560) (lf 13423345728) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583965201) (lf 1004423675531460664) (lf 7583965201) (lf 7583965201)) (node (lf 8121147447) (lf 1098997064119550032) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 918841538044854318) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651826838) (lf 819754093865517108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 1004423677276291154) (lf 136903762043081) (lf 136903762043081)) (lf 2105589)) (node (node (lf 972865490509791368) (lf 981897979403911246) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 516143) (lf 122607492390962) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 8560117993903508357140) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 10805813393) (lf 900818891990007836) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906121) (lf 1004406082137194534) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974501) (lf 9002956961756329164850) (lf 1974501) (lf 1974501)) (lf 3391821))) (node (node (node (lf 1138699) (lf 89620667334684) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 131955086458956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076883) (lf 1044940129527726140) (lf 51133264076883) (lf 51133264076883)) (lf 70926621122665)) (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184565) (lf 8855355988668131672116) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003407855771) (lf 8559955857719852957704) (lf 138003407855771) (lf 138003407855771)) (lf 2105583)) (node (node (lf 14698111115) (lf 13422952464) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1004413776705437704) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 990873288056635412) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 1324114369164197927) (lf 8043708243428550230044) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 99740291179273090748661770) (lf 1098983323579875366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 1098979471933440056) (lf 16040943791) (lf 16040943791)) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 548869) (lf 548869)) (node (lf 127005338427527) (lf 1116978477548601372) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478226456770) (lf 882810541734133802) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 9002983986652628320312) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 1116999920441557020) (lf 1400971) (lf 1400971)) (node (lf 4094074931) (lf 136353267253326) (lf 4094074931) (lf 4094074931)) (node (lf 64327672045651) (lf 1004411581708681284) (lf 64327672045651) (lf 64327672045651)) (lf 70926621024345)) (node (node (lf 29139004465171) (lf 878307492936286266) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487979) (lf 963869282075836468) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 6936741458422261956616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056415)) (node (node (lf 33537319477269) (lf 131951059927056) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 972882532000006152) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 8560235087493820203028) (lf 7986815079) (lf 7986815079)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 112161863598126) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832738507) (lf 1004410480989077554) (lf 14832738507) (lf 14832738507)) (node (lf 16577896691) (lf 8117477227315245695044) (lf 16577896691) (lf 16577896691))) (node (node (lf 112159850840196) (lf 13826023502) (lf 112159850840196) (lf 112159850840196)) (node (lf 134702859460787) (lf 963869282075574316) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762089264516544363790356) (lf 1004413780866187334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641107641)) (node (node (lf 5838921751) (lf 918839888039215168) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 927853686846767180) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 9002956938666584981512) (lf 14832738461) (lf 14832738461)) (lf 2105593)) (node (node (lf 270359) (lf 927820693713305616) (lf 270359) (lf 270359)) (node (lf 56630687948871) (lf 860290892853379092) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621357445551800420) (lf 6789203553321033809962) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 105565330604086) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998018190) (lf 882810542673657912) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724904574675183108148) (lf 8117513257211776352326) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745222795) (lf 113260637044780) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 981902372551442476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1044957722653294666) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056379)) (node (node (lf 10805747849) (lf 119860190797914) (lf 10805747849) (lf 10805747849)) (node (lf 12685107381) (lf 9150512914241415659596) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 7969795161945964691476) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 1826967) (lf 10469670940) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 1044940126843371540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266859) (lf 7231970451485188653106) (lf 8255266859) (lf 8255266859)) (lf 3293509))) (node (node (node (lf 1188959098322862084) (lf 1080971122617221136) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11289920815357227335731) (lf 131954281152576) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 63228026200147) (lf 1004410481660166204) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130743) (lf 9003002015344788996178) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080971124630487086) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 864790090139303988) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 1044953873624399960) (lf 1794139) (lf 1794139)) (lf 2007261)) (node (node (lf 1269787) (lf 119859854393428) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1004393985495842824) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 8117414150532183326740) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 1368227) (lf 837755298235498524) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258696) (lf 1004413778718703654) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 7969840217733447778360) (lf 1957999) (lf 1957999)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 12214255660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1004413778987139114) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 7748515319844572790844) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476885643) (lf 12080930868) (lf 11476885643) (lf 11476885643)) (node (lf 4094107701) (lf 16643981396) (lf 4094107701) (lf 4094107701)) (node (lf 64327135158293) (lf 107764957970500) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445145505848)) (node (node (lf 10182981059645553156114) (lf 927843788759089210) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 103916399648939) (lf 864791189650931766) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 7969822176946659196936) (lf 6241869901) (lf 6241869901)) (lf 2023615)) (node (node (lf 10478164998020239958042) (lf 900818891184701456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 1044940126038065160) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 9003001981259928535060) (lf 16040927463) (lf 16040927463)) (lf 3522863))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 100067638165556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810637) (lf 122607492530226) (lf 1810637) (lf 1810637)) (node (lf 16577880275) (lf 990899676335702084) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 14631067738) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 918836583665713196) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1004421477447696454) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 1761431) (lf 107215269298240) (lf 1761431) (lf 1761431)) (node (lf 33539064504365) (lf 113263120121934) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 7231871355800711905300) (lf 1827023) (lf 1827023)) (lf 17249018049)) (node (node (lf 10551816850932691550222) (lf 963849490866536464) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12027736550504384708614) (lf 891817739512496148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803303) (lf 7969822195638356869162) (lf 136905372803303) (lf 136905372803303)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (node (lf 16174817455) (lf 131953610063926) (lf 16174817455) (lf 16174817455)) (node (lf 44535523155985) (lf 1004413779926663224) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114405) (lf 1098989367538090058) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 131952334995500) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 8043600166933097791534) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 122610042732624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250171)) (node (node (lf 14563844233) (lf 112163272949836) (lf 14563844233) (lf 14563844233)) (node (lf 12953559197) (lf 1080977167783460942) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 7231952420594004721684) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 2214830097) (lf 837755296490553372) (lf 2214830097) (lf 2214830097)) (node (lf 110514274869385) (lf 860280998456541222) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925323) (lf 9002857882564526833714) (lf 1925323) (lf 1925323)) (lf 3227975))) (node (node (node (lf 145136608681988) (lf 878304192388087836) (lf 145136608681988) (lf 145136608681988)) (node (lf 133602945179827) (lf 1638484) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020455122562727954) (lf 1004413780195098684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781943)) (node (node (lf 5570453523) (lf 918841538447507508) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719541) (lf 109963243061300) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765696388745191374922) (lf 1098999268176199772) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1153058959936684220)) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 860290892048072712) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 7969876226739257507860) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 160535408967724) (lf 8043645193033766928412) (lf 160535408967724) (lf 160535408967724)) (node (lf 58829174317131) (lf 1004418176765280294) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584210991) (lf 7969876246530466807864) (lf 7584210991) (lf 7584210991)) (lf 3408215)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 13690830892) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132458688581) (lf 1004423674591936554) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194345) (lf 990895278289190972) (lf 16175194345) (lf 16175194345))) (node (node (lf 13758505099) (lf 12483584058) (lf 13758505099) (lf 13758505099)) (node (lf 4094074901) (lf 136354072559706) (lf 4094074901) (lf 4094074901)) (node (lf 64327403610181) (lf 972885284470063172) (lf 64327403610181) (lf 64327403610181)) (lf 136905775456473)) (node (node (lf 10537312403) (lf 963877535123947578) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 8043645209526441345082) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 7969840191345168711688) (lf 51133398229021) (lf 51133398229021)) (lf 9445859000902036996286)) (node (node (lf 14832345243) (lf 8855247882485865283600) (lf 14832345243) (lf 14832345243)) (node (lf 11953940565910645915652) (lf 860278798225293332) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 7969822193439333613606) (lf 16040911047) (lf 16040911047)) (lf 3277107))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594852366) (lf 112162266251316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028331806791) (lf 990896933328093234) (lf 61028331806791) (lf 61028331806791)) (node (lf 16309182643) (lf 8117513256112264724548) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 16643981379) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759956) (lf 105558753935404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1044957722384859206) (lf 119311441748167) (lf 119311441748167)) (lf 9187586568371679461560)) (node (node (lf 14429642887) (lf 1080969474624847936) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 117661166649428) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753328672) (lf 6789167512429386874900) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3219847)) (node (node (lf 1564833) (lf 9150666003643397701648) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 105013293219860) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 7453367404769078444074) (lf 136905372803273) (lf 136905372803273)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 878304191582781456) (lf 13355786375) (lf 13355786375)) (node (lf 16107700398) (lf 12482936890) (lf 16107700398) (lf 16107700398)) (node (lf 7583965261) (lf 972882535221231672) (lf 7583965261) (lf 7583965261)) (node (lf 1117027414004498612) (lf 1098993765584617552) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035389081661512728584) (lf 878301994572759086) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7010591510958326464662) (lf 981880382318870574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 134155384815696) (lf 8120901719) (lf 8120901719)) (lf 2056413)) (node (node (lf 14564139169) (lf 1117004870861127756) (lf 14564139169) (lf 14564139169)) (node (lf 532543) (lf 1080983764853276756) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 7748461254658811691028) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 270353) (lf 6715398554930970476572) (lf 270353) (lf 270353)) (node (lf 128107668906181) (lf 860288695038050342) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 9002920932959310135346) (lf 15772246187) (lf 15772246187)) (lf 3195211))) (node (node (node (lf 13490004101) (lf 918841536836894748) (lf 13490004101) (lf 13490004101)) (node (lf 8929061901273753084066) (lf 113263388508236) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 1004421476776607804) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528440393833)) (node (node (lf 14161191059) (lf 1080971125033140276) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 7600977391653600460852) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 6789068426640514777096) (lf 121510733439179) (lf 121510733439179)) (lf 14093889000144529899582)) (node (node (lf 12550627475) (lf 7600761199080276983824) (lf 12550627475) (lf 12550627475)) (node (lf 12953526433) (lf 891817738707189768) (lf 12953526433) (lf 12953526433)) (node (lf 827461) (lf 9002902902068126203924) (lf 827461) (lf 827461)) (lf 3309861)) (node (node (lf 1368103) (lf 918820091528314908) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1004423674323501094) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 7969903268128231079992) (lf 16175194319) (lf 16175194319)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 10994736881380184383498) (lf 14630469676) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1495245659191222340) (lf 1004403883919212594) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1990771) (lf 9002983988851651575868) (lf 1990771) (lf 1990771))) (node (node (lf 13758603409) (lf 1638595) (lf 13758603409) (lf 13758603409)) (node (lf 103916265447603) (lf 864790088797028396) (lf 103916265447603) (lf 103916265447603)) (node (lf 51132995510293) (lf 1044942878508122180) (lf 51132995510293) (lf 51132995510293)) (lf 141303956283609)) (node (node (lf 12147925125) (lf 1080971125435793466) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150620029098) (lf 927851487286640704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51132995575837) (lf 8560172030501967134728) (lf 51132995575837) (lf 51132995575837)) (lf 8658034753)) (node (node (lf 12684861589) (lf 1080973871396290576) (lf 12684861589) (lf 12684861589)) (node (lf 8412634141899923931268) (lf 860285395295158292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 7748515307749944885286) (lf 15503777959) (lf 15503777959)) (lf 3522871))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 1098983324385181746) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 9002983993249698086980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956875) (lf 13423108140) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 117661166649388) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1004418179181199434) (lf 119311441649815) (lf 119311441649815)) (lf 8255135803)) (node (node (lf 14563860629) (lf 113263121031246) (lf 14563860629) (lf 14563860629)) (node (lf 106115557187765) (lf 981902379933450326) (lf 106115557187765) (lf 106115557187765)) (node (lf 942181) (lf 6936777493816350752788) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 972882532805312532) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 6936804531906789441586) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 13355901063) (lf 13355901063)) (node (lf 16107700368) (lf 112163071557696) (lf 16107700368) (lf 16107700368)) (node (lf 12396716465226540220432) (lf 1044940129259290680) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986667575) (lf 1044956066809086032) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956873) (lf 927848737299611694) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 7084387492795500675124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 1044957723190165586) (lf 14564384969) (lf 14564384969)) (lf 17248985277)) (node (node (lf 972878685320429716) (lf 981897981551394894) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581247) (lf 122608834625599) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 9002839851673342902292) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 12953329821) (lf 810733700471226396) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874296258756) (lf 882810541465698342) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175112397) (lf 9002983983354093436978) (lf 16175112397) (lf 16175112397)) (lf 3457357))) (node (node (node (lf 5033517067) (lf 963877533110681628) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1044957721713770556) (lf 48933972369477) (lf 48933972369477)) (lf 70926621122617)) (node (node (lf 14161240211) (lf 963877534855512118) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 927840484922605620) (lf 16711622837) (lf 16711622837)) (node (lf 138003407790235) (lf 9002677715489687502856) (lf 138003407790235) (lf 138003407790235)) (lf 2105567)) (node (node (lf 14698373275) (lf 112159850332176) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 105012487913480) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 1044916484390387732) (lf 2007269) (lf 2007269)) (lf 3309863)) (node (node (lf 1324114368627269638) (lf 8855364982673246896156) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99740291233316286277107722) (lf 1099000915765919782) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 7969939296925250109496) (lf 16040911055) (lf 16040911055)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p28479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f02768c3571da13bfe01783949dfb0e2402d80cf079108360f380610486083277dc2c91d01102604484089d0f14b4743802902de07324d0c45d08a226823c5c8470f153be629c818b1def200c3afc8430ebd3bd60f18ef3825e058a751cea30fc102b636186c10ad102a6054800f01593bc60f3820c9ddf02242054e8183ce3a02776c57b0d4a16ea775c1ad01a93ba60b584f4888b14bc06784449dcb02242064ee38af2173c2f24ed983b23b4476bc5391da71ee4404c80b10113b460ec836e9d9b00f407880289d8f04b40f182f502c53afe35f816d06153ae61b086cf1c0717cc38b4dff8a560d843688716965318dc080827894a3189c2b486630cad206e14684a301d2044a3eac57103e51dee0f8874380d61cee3b9873790821d0a03ec07d1d991cd607a856b807a067c090407d8ad615542a8857f1c0e01f4687802d0faa37dc1c1873b1b2e162c02485811bde3afc39a877b04020afc39b81f304fe0a741458d5914a2370a39bc7730e6e1d0c40d8b288f97012c036473b8b0201f4687802d0afe381c2b585550aa23ae439d81f304fe0a7414c828b1ab2379c6e180f504f204e401e819f02c607842f180ac8e773ae403e8d0f1bde15fc01687d51bee0e0c703856b0eee1cec3e38395072e104420b84a309161f2c7018d591bfe00f40d084c102c607840564eb980fa168c2a9854d1d721f2e03e8d0f1bde00b43ea8df7070615fc703856b1bea162475f87350f953afe3b887bf103207cc1cb863f0b511f2e03e8d0f1bea012c01687d51bee0e0c3e58e99086637e275cc06107d20f1a594c58b009207fc0358ed70b4d1aee36387168d6f1aec37d86b68fab1f541bf8ed28fab3b4c21487d51c0615fc7038ebf00fa0e3c2d18df907d2106459447d58afe381c75f808900fa343c3ea87c10e6e1d0c3df87350fd63b1c27384f71d7237fc6ac862108de0024212803d03420294765c0d300d53b1e04485530a9e10942064ebf894612742458d591c0637fc07b8eca8fab15ac2a9854f072a0e5c208849d09163b4420641478f8e1cec3bb81f080fb3b4c0a3807d011237da3c0ce9f0f7d01f603e8549882637e203ec1470afe381c3c086211bfe15242a3807d003e15ac2a985511d7e1efc39a87d507fe139c23c4781828e1e040438dae8f033b8c20885811bde3b640a3807d003e003c2bf8e070ad615542a88ee51bce08c476e87710e6a1e0404480e31bee02b420b85c91c06087c0d08305060e0af47634ecb8aa615442458eca9dcb1044007808901c637dc05684170346380a771c5811bde0dfc0a3807d003e005c2bf8e070ad6154c2a68c591d7e1efc39a87d5101e02240438df71b5e17242a583ff07fa162c27384311b2e16246fa83c90aaa154c2a8854d041e11e475d4ebf810a3afa0a3c57f1c0e051c7728ee31da53b9e25086469dcb15542a9829d051635646e1803901ea00a2771c0371dc61ddc39d87c7006a0dfc0a3857f1c0e15ac2aa855300523b946ac84a3072d3b963bb873b0f8e0dfc2bf8e070ad603dc6ff848b072d3b8e01a856b03e53b8601b80e3014d3b7e3e3873b0eee07ca76ec299046207d276dc1db02bd051e0a38ed9806a3b4a255c0a3032206640e641478956051a76bc23501a6181c12c4ed583360384051414780a6014400c857f1c0e15ac2aa855118ae31640f9827f053a0a641458d591bce370c13d8311028d12ae00c804300ae37d42558ed38b0237ba255c7770e761f1c3b887350f9616241c0857f1c0e15ac2a98551075e0e5c255848b08ee37fa768ce0309ee37fa39cc7391062191a0a3c14703993b3e338813905b53b362bc8e049d9737fc27b84789d931f5441f87be9d8f09ec6e14ec5802e003c03d4ec38aee07c275fc37f1d7e356462b8c59072a00bc68780831d83051c09d81cc9d7f15cc01984a30731186630c86130e2d3af62ba829d03e93aee338813909953ae627384f71bfe0e1431080eb08dd3ade3ba875790421d5a75ac6910d3a1c5a759c6c50a093ac604380a29d5f1a5c35487169d5b052409e81cc9d570e1c1eb83a081e7021c11d822a81e303cc07881cc888b180c222439d870e0e7273fc1eb055239fa754c62304d13a9e09682f102b53a9629784448fa31ffc3e8460f8dee183c4228ea3908e208a750c83f0fa90e8e1c383a29d3f1cd43e547df904e1f7a747c3871d1d3a7641f87808faf1f343eb4e9b825e0732003c00700023a662c483ac9d2f10ac1d14e958b523a4e39b881a8f2f1ce43cb47cd8e6e1f32748c38707411df6420877c9d1f160c1d14e8d86e20d4a3cac83f0ef51e0e3ca88370f053a2e2c585a881b30364744c8070e9f209c3a74e87826604dc0144131826a04c40144e85825604a40144e838d8a05d42824e8180c2083a58bc52b080611121b6c35706d92c562f7845715731c840eb8ab78a721cfe403873f104a1832559c2a114a303d413c4a47948e0ba41718a50948f29a41728a4695632adc19a8329156614345584ab7956e2c54197850d15712c562868b16956f2adc1978b14935f26d426b89ae9cff03d431682789cfb076c09681629cf305c40ba840c9cef39e473b82950502373a73cc28f1cf139ee23189509cef39dc73cc299050e371273bcdbf051637a273ac45d133539ce22c899e9ce3016402e81cc9cdb00fc7364e6f807a0482736c4230745) (q (ReplayFast.packedGroup 6 0x13647b6484986c63cca423c1d31df121161bf8f048ef700b43bd484389b23dba420cd831ec520fe38e8f0e86af0d5c76c483b8a563df241bc02f1e4920c63618e02904f079c7b2482583ce3c42410c37f1dfd08762e4821c90370e0474c480b80623af23f3c5751db91ef601b8ed4880300cc40d40f383d203ca1b7c35706dd08de1ae8236875f0e0c20043ab87020eaa1adc381075d0b1e1ad82c684730d7411c43fd87060ff21b5c35706d50da61ab8368872b0dfc1ca439186fe0e421ccc37f073111b61c2846c875b0e041d647678f7a1d9a3ddc7bd0f751eae3de87aa8f3f1ef43cf478f8f7a1e3a3a9c7bd0ea506be40581ae8ec7202c3b147af90161f9a3a8c80b0ea1002e3d7800a8ef31ebc3bc47478f5e1d1a3cdc7af0f3502064138080902f209c41247e5904e1f923c4c8270f111fb641d87ec8fe320ec3f847f790861fda3eec8430fb91e9e42187a69023211c408473d908e1cf23fac8470fe91f8642387e08f4b211c3d24815904220c23fec8210ff91fce41087f28f5b20843d647a390421e8a3fdc8370ff51f6641b87d88fd321043f447a190821e823b7c83f0edd1cce41f87328fd720fc3f546f790961bda409c8490ded204642286f68a97204c2a5480f9022152a3b7c80f0a951db640b854a8ed720542a541af8eda06ba3b4c76b035d1d9e3b781ae8e931da40d7473d8ece06ba040c7490101002e39e800a8e671ccc0054f9d80820e8a185c35906150c361ac830c87ff0e0c1ff446f870a11ba7c9c1e91f253a5e1c38e969f1b14ac7c64f8583b23e127bac3611ee90e861c383a09d6714ac7594f3b86be3cea7a3c1e71e8d3d5e1c38f569e4314b47904f3d86c23cf27a5c38d1e953cbe17d8f2e9df7167c77d4f0b83ae3c2a768c7251da13c762e48f1c88130e2c2044f078c6e3c1a772c38b1dc93afe1ac8ebe9ddf0e2c7774f9b8afa3aaa741c5251d05092e1b2824a889314bc224422783d2089a115c1e9045508a60f482289cdb0e2c736439f870e0e7a280c52b0a010e6e1c3839a881f0e2c20744078716101a559c1eb1565110e2978442888314bc22044478a5e111a16cc36305b10b761b182dc85bf0d8c16f4473871a11ca192c36106490c7e1b0831e863b0d8418e420f83ce083a105c1e7041508460f38210845b07a4116427583d609d213cc1eb04f111ee1c6847a88eb0e3423a420983ce08221e3c389078d133e29684ce899b14b426644cb8a5a132a16bc36305ad0b6e1b182da84fb07ac13e427783d609da13dc1eb04f508be0f4822e87930e241e443c587120f121e0c38907810f0e1c483c288170e2c205440d8716103223cc38d08f1131e29684c6899314b4264437b86be0dea58bc5f7162d142629585088a0b14ac28245038a56140a283c52b0a0d39e61c58e789f170e247c54f8785f23e1a7a2c38d1e893cae0f48f2a9d7714b475d4b2983d62ca2767c3631d9d3a3e0208e8e841b167c10647ff81d636923acc7ff0eb204423cec83b0f393e660a6815107d13e5e3228f95872e1f1c4194da181d23692697cd2f1b413e4e11e808b04553e4678b88329d2f160474b4f8f8bb217742b44f8d82fa3aca7c5c0610b3e0f227c4c1eb0d8e1b0413e40c78196031c014439786fe0e5a7c3c3630cce04b416d4f858e4a14da4d0c4571341360e6c184810936125c6b64d9f865a3e026c1cd83091e122c6b74d839b06128c71a4d318d8a14943774477871a11da697cd2f1a62128c6cf4d2f891e122c6974f8386723e0628d8f5e9eff123c71b4e398946123c71c4f7d82fa02fc0e641a78e3a3dec23187f50fee211c42188010fde3c3c0d384b28b7f15e42df47658e3a136428d8f6903a620340c687bd0ec93d7e0ec8f5e9ef705b435f846309e53de603c8f7783c2056a7bac6c7063d0e8601d83a09ee714b427245f38bea17cc2b44f7186c604b416b4f6f83a6146c7b6c71d1e1e1a2c7b5c805107320ec41c4f6983a6146c29b4f678b2a16ea7b2c23b04513d8e6ba8e3f090638ea78acd8f1c8212347334da586fe00cc0888f15072d11de31b84769b4334cc6d2848d1b413d865e68ce3091a329223bc10108ed3d7e39285371da60db27aec16b08c613c27adc93b065a24827acc03d1d613d5e01f8e9686430d841904f55836206ec0ad4f5388f211cc09984df09993d460dc81c702b53d3e7a08f4d83b606ec0d24f4b81ee11e27a4c27d0052088c0bd83229e8f01541074f458a5614b42394f438b3a166438b4f4183b6056a79fc38d01ee11da79ec6c70641380e3948e029e771cac1bd4f39871a11da79bc589009616a4036881d0e8b1ffc3a24f3583c2058a799c12d05b93cc60f3859504153cbe1af81e3069a0dea191c36106453cb61b086c706453cae2eb809304593ca62b785a89e4f18042fe856889b712b426d439386fe0e4a792c56f072d3c8e38186f90d713c8609784ca9e3f06c40dd815c9e3b01fc10f47c78ffe1f1a78dc1b10376058a78cceb702213c5e3ff87589e2b1f243adc7af0eb53a062cf8e809e2704240c64f118af216540564f0f89b214da786c5ef0e7d3c2e390845d0a711d56311849b01d2044413481650ea93c2605687270e2d1e461c4852f0a5a0f22355c6990d561c5a10ec07f0439059641f879082c305840d981649e0f040423d42c586b60b12782c02f072a3c0e0348f018e6e) (ReplayFast.packedGroup 6 0x42cc564827f0aee00d45ebc1f517a71ddc3e3839490172f4c4058bfd09462f7c2c08bd697db13dc7724bd797a6202c5fe84a117ea128c7ab8bde90172f4c5f68031020a2b2413f81c5036e202c5fa849f092a2f7c5f8858320f62f5c3bb8f17021606245ed82ad02b5202e5f68031159209fc40587771e2e426c08550bb896e42e602b83c6a16f01fc2e483fe901742cc4058bd717f942ce5e786ed17b52f4e0188ac904fe42cc5fe857503e642cc5fe8bd30aea2b2413f90b58e721dd2859cbed00622b2413f8f1917af2b2413f81ed179e2f5a858c68109361912857c5831ead42b63ba88150c8142ae21683a2a15307140db815aa1371ba45ed81890dce2fd25e9c62321362f4a5f6c0eb01d22fb48518bd2a14f00c408850a58afa0e6a851c36106c64286080863704f9427e1ed803b073d427601f83a2a1370d841b1861f0c4209f40808bec9f3701047cd50998006001410f878304d52f3e1188bce8f1f1e3c37b4bcf979e425e1b083651fd542563168276a127068473750918d02290a75bc1111d6e1f52847c031211b044475b81f2a11716247945089896e3cfa843c58320f70f641d04ac9a10e2f4c83d8ac8a10f0d841af8ac905120a1c5cb8bdb16cb067c1a94ac986c60d945b28ac906c22b6454d82151fd62f3a840d08106054216268815ca0ff0f6c8444b6596ca2fe61b2835f01c609525ebc6e917b52d968428bf106be421c5eb907f06ca2d948458bf90d4a2ff484682570b6e2bba846c49709262f7c5fa857d1ead422e016835f17ae19d483f83650ae21f543bb87730e8a3a4c03785ad2023034c80850898afa0e82843cbd7038a1c040db870f210a1ae40b18bf120fe07143878a3b09a628d451e83d50999421683f8bd709c628d25ebd07f06c60d7c521830317ae420e1738a32a1031c04387907d0d6541fe83d8bd306c60d7c140828b050e2f5c5fe8bdb06061a9c5f886eb17ea14c45f4507d82a21ac283dc36106c609dc821862d172e0a745fe507986c60d9483bc0550411267e4cf899d88ba11444ce499f933e114c59a4ff98c6a3fe283acd55053a37f20f6c03103d93fee05e8ffaa0e704bc0ae5071805a15d414a906f80da41b639d81f287270124017806d1e020e4a835c17f0da21412834c0bf018200a2833c17102de419603a80710051418e33782dea0c3143c1f6844b1c99404e0eb84532025417e2bb8396a0bb03ec0144ecd810e07a476649f588a227d27d6cfad0a6d416e09c84cea0b3196c34640fb81fe03ec0e650579fa604b4152815e935b116422589aca0ab0d840b981cca05f05cc19149b596a2114c4da4b53845617ec81749b7a0aa26dc2298b52a0ab117422889aca07f180c06784469f67049c81f47b384fe410c73b47a783b20c3610a832b0d7e05b47d9830d0f4e1eca800c0870f6f17441154789869240023c3c1d91f65100e29184028467085419582330f0e1e243c587b7046e1bcc1b65053889611644ce505182e63cf2827c62d0cad3bae0b585151e25170e40890028b8317042a685c28ec7073c3a887631dd5403e39081d7201d413601b80a2a097012410050498baa08b2823c7e5100d4116414860ca08703d413a5041825e1332281c38d0716140a81fc65f058940f60bc81cca07700f4051503984c20b6a81bce93101d40d674987c0a06700fc74b503180723d24014439d80760e72817c5d71d4940b62cd83c6a05710bc0545029825a057a813c54f0abe195a812c1db0349408e2f0825ea04315ec32b501f8bc202a280ec4250889406e7448feea0331fdc401501786da40560c787630f71404e05a80d4a023181c12e4fe39fc60e5a807c5ed016a1d4a806c3eb0889402e31886729d0f026c743500982de05c401450078c563cfa802c7f70fc5400e411860ca00305cc7964fff8cd21c5a7fec3ed1ff717c421d4ff98c621c5a7fbc5f1046d3fd62d48ff39d261dca7f8c7b9101214ea7f7c0b301a93fb6385824a9fd717441144fe98b063a4274dc52d1d353f9e0ea8fb49f9f046c7e74fe5842a0c32201c6c502ea100a7d4c1d91f513e8e7d1860c9fc71de43e44fe19d1214ea7efc78b0e953f760e1815a9fb71afc1f684f49fb304c416e4fd7817a10f27eac6d10a113ebe0e9845d1e163ebc40381ad0e9e03527e9c12d05b53f4601e80a49f6b0db47da80d48ebb1fd43ae4761831e1d8406a4fcf822e00a27e6c1b5038605727e5c5951f9301547784eeb9dd6063a7e3c58107353f160ba85069f87167c1e344038806141a7e0c4031f613ebe0e98fae9f7f100c2224fbd82fe1b4428346118e161332305c6110de6182a7ddc1d11f731c8c1b64fb7842a08da7dac7510f713ece392836c9f63111412c4faf9e163eb677b818e9f5704140ae4fa98e4a3b5c1b64b17818a2c5a7d3c169031d3e9604480aa90571eec4154fa39f3e14ea7d0cf4900f53e7e40488289efb17c411c4f6f8b2a3d1a3b0c74f0ec13db60e181629ecb3c2c74480d68ed70e543e3876a9ec720444004f538e7a200206cc1d708b2036429c4f4980a2014c0e64f338af216ea792c45d01b23c2a3a9c0d50c1a1d4c4154f118bee111a787c5731f2d3c1640a854a9dff15e47b34ef98762133276ec0b501ad3b66080863704f53b56006801902413af60f58f48895700f42554e99871a3d4a701c50f1629069e32d81a69097))) (q (q (ReplayFast.packedGroup 6 0x3a4c3bb874501da162c1b2835f009200b4808430d80962b52076c0ed085a0c32405ce9f07590cf634485a8861b2e3c19e830d0ae203b420883950f921de44058b8f061a15c48618c1d0fa90cf6405833d061a15c486180ed08222fd46428c07085230746448c8f0faa01fc2e4843318521dc25c7c80b006a00b4868842d01d92c661f38e9095ab10cc1d6430d901641e4861880b17ea32d4076870906c21c4c0e481bf06ca0d7c5c7802d18d210b42178429183a327c2838449198a334c1f18c5108662b545998b1f16321f240ec8779061a07d2634d0c301da10b41634c51805a03b42088394989716242d34c299d420ff23ebc7d707f9302e0068e9097fb18ac79c4bdf8af63aaa5ebc0eb02212e1e5e981f281db202c5ef80ec96ef157c1174ae181d60d841b190a304fa18b467047ad852a07ca33bc02f1e060e5a31dc7c90b8f1d1c036433d86c20d8c1b2822917ae089a076cbfd01da0b1e2b88577193d03b65fe880b01da41e45fa8cb5193e07241b1836506be082410580170aae095c788840b19a60f8c662843308262c9a133c6510d6503b64058bfd15c2307419e87ad06fe00d40f987710eee1dcc74f81650e8a1f1c7498b77104220dc2518b8718963ca42d386770cfa18ec3b785e90f960b844058bf506aa425c5d78c0b05420aac2e38c2918d21bdc183879f04d6099c07682c698970d8c1b2858504152e1e5fa836306ca2e1c2c285890422312c0219070970f3ca42d386831896012c1d6844d18a12dde60e9079006a07cc3bb87c70c722fd45bb90d9072e2e1c5bd47ad90162ff465c87ad03e532e65fe87770e8a202c5fa8c8520f22dcc658c02d0f950cf64058bfd15c2307419e881f0ef207cc0f780350062328c5d5909705622dfe603823118c90cf64058bfd17ea0cf464285890b4e202c5fe8c1d194615fc3038ae10c9a1b9c3748c650bca2fd464283810e120d840df836306ca155c2e785d1042232242838c070086006402a807f046211e413e8b7303de324c612802d0ee203bc39947ad805a434219ec80b17fa2b8460e8bf5006a07cc3bb87750f8e1eb41cb839516fe32e484b8c0b21962ebc15482b10dce30a46348cb1060e08c428f833c995b15342ab85e496ff202c5fe8c1d006a07cc3bb87c7072a1d143e5907916fd31f61b0836318bf03d413e4b7f97261b9c5c5841916fd30ee2e78eee95c330745fa87010e1e2b8461d8cb5190a32e41bf803518be1ac4359907916ee07cc3bb87c7106e128c0a88bae98bf2fd486a8c2914861a043418cad1896054486d8bae98770d8c1b2835f21a631f46798c3b041241e41818043171e41c462f4c3b98fa435461d87010e1e1acc6799081178e436e2518da098fb31f486d867521b300d486c81f2a1b70d8c1af8302970f1a042518b8702a22d8263ec0350e021c3c3598a4320f243245bdcb930d062daa570cc1d17ea436c5708031183a2fd41bf8b7b196a31f40f987770f8e20dc865c49f0dce32c263ecbf521952dee63e8b7b21c14336018906e95c3307486e90df15c231f60258c31806a41ba570c0650c7230c460e8bf506c22ebc84b8c0b15c20b840a88c7d07ca4332570cbf518962b843748c6895c30d841b1835f060e2b7c56c8ae105ce0f942718a42a1bf2fd487090df2195438683c8b8ea1bf2dec86e50cd860e2b825bdd0cd006a0dfc2bf8709037e0d8c1b281f30ee21ddc3b98e9f0f8e3a4c1ca908b0cea195c37385590c3e157c31582110ede1414021801700aa0eb420683ef16f543765fa90db990a434e868802d2193012c8374c1d84fe435460e8c2521b60a1c65186e918c9307613f8c1d18620a1c144828121a631f601a8bf50dd21b9c63e8c6918862e9c63c815118ea12441cb90c920f22dba869cbcb21023182618d0d517ea30fc8698c3b21ba00d461881f0a1bb425c60082310dd23082618c57f0eee1dcc3e38e93072e422c33a86570c561b9c6188485186d307613f90d50c720a2c14e8295183a2e7c840c36306be420286dc28b184943663b98e932115435e7f181f2a1ab0d841b1836504ee09d42ac8019042142561b083631946425461250d386c20d8c61490951971434683c8b72a19f3a4c2d350cd97ea0d8c1b285850b12084402a8b76a19741e45bb50c7805e431a864c02d0b12012c1b2835f0f921f043a38e93202301ac80885a6a18f012c8594bfd90160d8c1b28bfd0a9a082a862c02d05161f5281bd0370b513fce7f985a6a1872f7c40550c18b920ff285fc77103e542f600683a297fb2ff44054ce78ada0a346734ff58ae23fd43ea50b38e7601b2798c73b03e13ade07482891d6d339e31190b097fb0d8c1b283a3001a08225fac36306ca2fa62cf806104212f965f28be919d21a0c6734be98d121a146794be598ae317c3408c6097bf0d8c1b28f3097b716dc3584bd78aae005c1084b97833e1bba564c5cf1dc9202e4058b9715922f7c5eb804107462b242c08bde97af2b242168bde979f0d941af825495932f945fa8ac908322fa2564c0350aee2f945fa880b172e2b2413f90b3093a2ff41588bdb179e2f5a859c0350aee2b2413f8edf07312fc63bc81f297cb2b2413f90b3217a2f7c2bb803503ea1ddc3e38395217a2f7c5f88be910162e5c2098be5007a06847d250bd9016426c5cb4bf190162e5c5f88bdf2137010474b4bf18822) (ReplayFast.packedGroup 6 0x7ca0c2d097030a301a1aacbab093612541aa8ca283f72eac3118ca303f612541aac6eb193507ee3118ca306c20d8c0fc82ad15ba099457141f989a207140db815e839302040f681fb03922e7c24f84a3186e1bac61f41c983f6072424f8768839307ec1aa83f503f2128c0e486e919dd07262518499091a03a414483550aee00d41bf80ed0e2607240d181f30ee21bac6708ce9075e05645c980490e6601fc664842709ee2dcc204855f08e612dc22343af86c20d7c15c835283f32f1c5e186eb03f22f2c24b8bbf09162eec2bb803501da07cc4e987710a8216142c68ea1175e0f4425b83c1078e10c400c847509ce13dc5d9807f075d0fd6076858b07ea1da45e189d30dd62f2a4e9c577006a0dfc311828b091607cc5dd87710ede17142e48b7317651da624e86e917950fd624f84a30dd20fd23acc1d1202d0fd63768cee86ab425c5cd849f094630543758c1885870b0452641fb8aee00d437481fb173e30a461f41fb8dd207ec0fc85771b4107ee0fc821b178e07ec5d984290c363b8a10dc577159107ee2bb803503f60e6420b86ed178507ee2bb80351dbd07e614582891795061e10a8aa4830b0d841b18365161a2b3410a8aaa816f03bc312846e810307b40408c65006a15dc6108ba7051207cc3b8837f212e301405b8185093e128c63c86e719010616076836106c60d9456e8ae31596099410d40b7974e00d42bb8c2101d20a240f987710eee1f1c0c28b6f056602dc0ac8c74830b425c602837f01da0124399807f18da173c1cb848d093e31c45b98c78816f12643ac408183da020405b81ed184a0a1c1b090971706301a05bcc2505762eac1b081b7037e425c3738c071936069411883070312273a040cba3057602045cf80b717f21b9c5cf81b7037e30dc0d2818913a502de1188bf4810300d42bb827f03e61dc474e8081016e06141188bd6830b2f5c1838f1d17660d842148bb7155e1b9c20c8bc2816f02dc118830706c2284205bd097093e2fb2040c27f0aee00d46298c0103e603a413f837f01da0d541b1836506be1dc43bb8f170f8e044c1cc8187030a316c1968b0f15a60b0c13281fb03f21dbc39983f5016e02043b44c5b86c2295a600c3611801314e1b09097173630061838a5697470d845d18c01173e0a1c571830717ad30061b0835f052e2b8c573832b15492e8e5d18c0098631a9c1814c01973e128c61f8bf9893e1b9c61b4bf5a12e30025d1cba317ae128c24f909718322fb63738c1497af425c5cd4ba3850e0d845c1c30714612dae5b5826a96e7109c5f6479b84d61e6c3b6483d907a1eec1b74b6b82ca20b432347398e721f12570c61b0bc90866416864083db428c13082190aee15d46499095194609fc15382a9212e31945d58c0700622b8411881ed0eee3c5c08884890dce326a10cc219179d2d86008801f014d2b5600b80a684332b5410c90a316d62eec61890a317762d8424286e717852dae0768b6b01a62b5401a90a3052607cc3bb8f170e8a2fd45b98ba3091a038c5c14ba395c200d4149908c95c3039c5704b73a146128c0718bd717052dae56a821901a600d48518ba316e62dac5fc84a318530a7486b4bf997f2034c85180ed19c230a45c94b6b81da314c5b58c29891a30a25b9cba3006a428c1b0836318d2314c075848d16e63184316827704fe0a9c0f98c430eee3c5c08981890dce316a634d0a317f200d40ac8c6919d233645b9c29d16e531a624c8c5180f229ba5d1d0a317762e8c5fc8c319796122c5b0c0d301da038c5b08c29809219da5fcc36106c618b4151827695ab08645d58ad5179d2dce0f9848f01d63c6256ac0d304c22b5401880ed03e61ddc3a28bf501c62dca5fac04900cd2b5613f829d2129086610c836106c631f4821855f04fe0a9456a8c9f18ca30a4603823103de1ddc3a28bf916e600b45fa836506be186c12d4bf581da0124765421b83f6086c3b74bf197e220d256ac36306c2410c13f8e7f21462b545fa8b7a98530d841b2822897eb2fd4670847f029e33a25fac4970916053c66c4ad586c60d84821827f1cfe428c0768b7b15aa01246184b7b806a435a56acb8309162e4a10cd0a301da0d841b18ad5006a086473f8c7d2086187c13f82a10faa1ddc3ba87730e8a20547498bf516f63076024806c97eb03b42c585a31e52053c5f24b7b97062e4c5bd848b0c892e3e341864484332b5401a90a306c20d8c10c8bbb171e122c5e5862d04ee09fc15187d50ee63a4c60e8bf516c130760e281b700ca056a5c7c03506fe03b45c78b61009218ec41b4b8f806a03b42c583970f823a4c5c74ac9806a3f8c3ea421995aa086401a80ed0faa428c5648c1d170601248664c1d8ee63a4c5fac0ed0b162e3e5c785a695931ddc3e3822f891a0e5a10ccad5006a0dfc076858b21460d841b1836504fe0a7413a827701ce007c30f855f0c5a08bc60c8ce1091a2b240f883970f7e1dbc10b821915a12b261bf87710eee1fac3b787c708de17241cc84e7199210445644ad584c20d841b18ad504fe410c84a829d17552b568518c93070a03b42c5826106c20d8c1b28ad504ea410c13b909501ce007c5d5861f0abe00c4247822f0faa301c3b887eb0ede11bc2e484e719122dfe2148ac895ab2b543ea81ef00622eac84b82a516fd2b5656a8bf916e52e3e303836506be038c12d4ad58ee6)) (q (ReplayFast.packedGroup 6 0x19d414d852b16fe1e4a5acc485082e2e8a3c9c0350ae207cc3bb87730f8e3a4c1ca85a919de1b9c20b8cb880030a6c2b880b7186e14ac000803503e62dfc3bb87c7072a0e5c3738fe1090a1df6661841319a100065ac80b70536327c2b88c37038e1c346708c9517c23fdc16e8c491cfe309c31280ef058209a43c987970efa1dd4100800103e53fde0a68b75194300b4024906e96b302dc61b852d0a5e3e2c7fb8b59193e32525acc52f0a5a3e2c7fb8ca1016e327c6248c9f190e14ac5bf8c8b053614b43738c9d09d22d6464c84e5029e0f8a5acc52d0a561a242568b589fef0a6c2b880b7186e14ac01a81f316fe1ddc3a287c7072a0e5c3738fe1090a11fc6598ce5029e1f2c5c64fe199ba105c65f4ca1853615c405b8c370afe14ac1578b8316fe32841bf803503e61dc43bb87c7072a0e5c37386570c3e3f8420b8485197d3f862b88cb919860fbc3b74ca18a562dfc1578c8b0a5e14b47c58c87192210cc51c4b83993e02de14d85711fc22f245d680351fee1f243bc8b83016e07ca5c1c29b19ea15c47f08bc9175a00d47fb87c11d2619d42d440b78a562dfc5da8bc9175a15c401a8ff70f7e1fac5c1842f178a3284315862d177a02dc5d04ca184fe15fc32b4b838ae22f245d680351fee1f0474987c90ef215fc5c18b9d03e208c46504ff78a562dfc5da8395082e1b9c5e243f18b02405a1f7c52b0a5e0fc41f78b029fc32f3414d8bb91fc22f245d64b838ae233d45c14fe19fc214ac5bf8bb5070615c467a803508260e543df87c90ede1de42e285c9173a021c11681f305160a647fb8ba0a06b14ac2978089081d405e01f8e90a02314ac297842308113fde1878ba89fc314b429586210c462ef46188ba09f8714ac0d0842f0a513c960eb8f248f3703bc312879a816f13a424280b68ef701243bd4fb588660eb27cec58b009207fa7c8c56f07293c6632e88109e071f243bc87d49dbf17441164ecb8b921dba755c1d90e4a0dbc7698f8488d71ccc235876e9d1f1a0481b4cf58a5a14bc2c5858917323e2c5d84cf38a5614bc2198b32998b1bfc3868cc51ee533be296852f0b1616245f38f8b194d33b60a78b84975f151c2a08bae97f714b42978bfa99d3114c05a81d71fc2035a670c52d0a5e162c2c48cdf97c23e2c6434cd9986e325266ac52d0a5e2fcc7c58cae99a70a2c5ea4cc98a5a14bc5ff8f8b1975316e296852b18b5331e07a827a998b05443594cb98a5a14bc2c5858917ee3e2c6594cb78dd231ea651c6e918e532863748ba8992f0c1c78e4c938c5a03d4154827a98ff31bc1438be7189e30b41648e7e855b15dc1564c3d88d21dba1d6c04f0b1a0eb25e4c03f0b0242aa5cdc52d0a5611d47a280190ab21e423a4c7f10e9126a602b87908b8f171c3b644018a5a14bc64b429b8a5a14ac14d8cdf071a3c1c61b84751e8a314c61e8bc90022039c30f855119ea0a342008ced09422e6c21689a8973712841d189a9994215cc6d24401851a14ac2179033192614a465081830ae6191c7c88400853714ac6518cf50c4226a4676842f206614a43768ca10306068463f857309162f2414d8033173604524d4cca319ea322466384e9090e26a265ac45116ad328e3738ced1912331c27489a9091212145e48ca1193f10b474749a99912331c295852f169a335420a8453169226a44d84c9780ae0f3c1e14c938a5a14ac251848f1942337c74b801108e9323e00f8474991314ac5bf4c858a5614bc04985d7081d31f6316827a81771bcc29c40b9817202ec3994c798a5a14ac6184c7588a6075c05a8fb498e302f47fb4bfb87a630525c8c5811f392d162128c189353034c208852d0a5e038c2168b91194215dc422804900962fec7c58cb6934714b42978b451346112c4d44b458a5a14bc2298459168931b6024884498d31f24630c7470f95316e07b847a986f14b42958c3698a718ac7a24c3781ee11d239cc739072d30c61c68f0698530a740f94c198a5614bc2044c1580ae0f0a600c07904bd2fe6368817f06452fd60308fc297db3dac34649f5868e3cf24f8c9f513e12f5e39686b88d771ca435d4bc7a06a169a5e1c0fb1e712efe182822c9777013c0ff4bab8ba22eaa5dbc59307892ece2af822c975f11b4004835a970717445c14bab861e08b25d3c6c50a012e8e2748b48973f17442f24b9b9e2e20cc3234b9384761eda5c1c5a716df181c2f24b0f8ae207c2586c5cf0815169634085a495a7155c7784ad18bae1032566c23b1de12b260ab814503992abe004806c95570d2413d4a4d8516350a4e9c58900960eb2186c58906191e16164820e8ed3162c82543f5825e13221d7c67120b50d561e083c900ae0fa2156c03503e90996018830701d2087c3c28e9d0f2e1dc4135853f03e907ee154904e83f3007c05541c98efa1dca0c3c577030b00d40f9408183da02040e48c25175600c414480e903f206140c386e91945061e2ba862303e609a40b28770830b061464b81ed184a03b41608c47030e328c25086ed1935061e1b1835f055a30c20c2c1ed184a0a240768361030a0b0462381fb030e188c1328ca3055a2b8a0fdc1ed184a03b40c282c1188e0a241b0836515962b441568265075d07e60f68c2517560a241b281fb06aa07e40c38acb055a0ebe1d78ca2830f425c6038361075e328c156818715c50ebe0188575216a) (ReplayFast.packedGroup 6 0x3c5c3a2806d0eda002485380b700822c62609c7570b12162c2a185850b4610045f18f4700aa1e1415f8c2b01de09a43cc8f17214e303e0a680b6971f31ac7c58bdc96f333843c987570a7a168c26887ff016e0abc577814d07d11e4e2c4858b16f23324629879316d211fc6704b798b12162c2d1848109362e3c5b447938b12162c6298b6908fa2de23abc5890b161d5c66a879316d2303c23e847f090232e467090af1991303e2c585890542168c3ab8cd50d121c3437f86b9151d2e8e0d085288f27168c3c98b8f986e02da5c4cc2b1f162f523c9c1c703721d5c082815e8eaf1d5c3cd8792970712245bcd0af19712da6296852f17de3e2c65547938f262cce2d180008f27162c2c482a10eae171c3c98c790a7a1614664802d03e61ddc3ba8745102a2f243b68b3319c2122c655479b820a3d423abc79318f216245fd8cab029e33d43cd803101d614f42d181110eae1f14588839719c12cce29e8543171d2c461ec86ff0e1a421c3598f728f3716242c5848d091e33848438cc88f271e4c0e3870d05b616242c585851ea22fec7a38be28f27071c38682db0b16162429e8585029e171c01681f30eee1d143b68be300da010c107476d8f22010c03645c78a5a14bc5bc8f8b16cd151605b80f50c721bfc386827f052a0a842a28be318d60b241b887928a8b14b42978f8b0ad62f72150c52d0a5e31347c58bd8842f14ac5bf80b7007a087c10b800105361c1c0e3852d03821c342978cc90ada0a842e88087045a0c84155819f015610bc21685451f160b7c5ea8cd317ee2f843118371006a127418186751f2d15160798be285430a6c66480b70a8a0a6c66482a10ada02dc37f870d17ce2f8c5ea8bd107061e44311828b0b9215643b68c5b0ef22fbc862879b16ce0c1c5fd8bdd0d62335415590908a8b15b4296852f1f16329c6158c0d0706188c2e4876d0ef243140a68b78854315b4296852f0a8a3e2c02a8ca7185630345bc83830c46172415045458ada2f9c5f18bd517a20e0c02b86230b922d9c150c76d0ef2431210fc217000202dc14d852b0b0a15142c5858919922dfc677821f17c62f543c88043002e015c5b3802d218a1dc43bb874500d6034c1508bd100fe1ccc0778541986e2fba150c03d0e0e07042e8822d1d62067c190421f853614b42978f8b07261624615828b0a562dfc67785430a821c1c0e08325181a01fc1508c6b060e08c410f90991d3a1dc43f342a18556067c74642178536085c2c580010b1233242c280b7054203d42e3856b0ae20a8438381c10646410c1648be317a22f743c882310532010c02b8b6703de00b485945c78536162c2c48cc90b0a15c42e885c7010e2f8c1168791061e010c02b8bdd16ce0a64016906e842f0a6c05b8001042e2c445ff852b16fe332c63c8ce3070a15c40a68b95005a012403687410f2a07fc3b48235057e2acc800861f1d96306a588c52b16fe332c63c8ce3070a0a6c2b881f70592171c6648ab31836156430f85c91e8e1dbc5ca87411961085e10b80b705920a8482180f50e0e07045c180b70b8f0b24559855f01e5085e05b82a100020a6c37f870d02a2053435882170ba240040438235045a0c3c59985c7005a012403681ff116f1e543a045c797122c445b842178a562dfc0a8829b0ae231e410b8bef17ce2f445f983850c42172474742178a562dfc0a68151053615c463c82170d02304c6608cdb17120e0c2e48621005a01242e34217829a31e414d852d0a5616a440c879517460afc3b481fd14462a4c54b88b716d22e1410b8c3c97470a8407a87070382410c5c1c56b06452cce5ee8bf316230a648484793a0fa0c0a33bc08704550e4e2e880f2800302dc14d800104fe0e4c373867718ba0a041478c390e6a31ea33bcc9f0dce327401a8c3719ba15c40a88ce508fe0e5c3df87950dd21b9c65c8707038231ec1438c39192639fc19182bf05921744043822b0cee2fda1c9c001053615c405b852b17062dfc3c9839319de322c01a8485072e1efc3e487950ef22c443748c7f18de0a1c0f88c2d046239fc60782bf0ba2021c33b822a96230a3c3748c6e8f2714ac5bf850b053615c461b8c951fc200d41ca87bf0f2a1e4c62a828f19451e4e14d86e9186e1c1c0e08c73050e30cc6498e7f06460afc16485d1010e2fbc115858b0cef08d40fe454784fe30dc0a88c5505020a3c619873518e50e4e2748b8300020a6c2b880b70a5a14ac29787931622151c59f8b3317463e2c1e18b4300860e4c64c8ccf1712114c33b43938a6232445f58b81082e0e4a5d1c4e9174612b42988ca89747333c6798cae968714b42978c148a8f14b429783df07d23e2c59586e9029a151a595c1c70e1a39fc0a682dc962312147fb479397060004295852f0f262ce459984850a32324459584510bc22d0a3c9c4e30f25151e2a38281051e308a3c9c0b70afe071c37f81b90e1a07ec0a882db0dd20dec5238547988a0a1c60f40038e8e1f4a000c0b7053600043c98675186e14ac5bf8c9f0dce322c64a8c9d09d22e8c0018c91186e325427481c70a5a1c34295852f082a10cc57d8c8705520abc7c58c2705be31245f082c11621000e2958b7f191613a46708571082232442198c870b52206440f8ea10fd61de40f98003000a00b41ff8b750a8e2fec2378ff788fa32625d1c52b0a5e194458147938002)))) (q (q (q (ReplayFast.packedGroup 6 0x12542448cda842f33742418ce483eb2e3401587ca8227071c0dc815c8223168c08980b7022230dc5b441118b46044c08885c7005a15c4023838506fe332431081f517c6085c3b7877103e6431414c854508dd085e2e290350fce329a0fac37f199218841c28113045e168c05b803d0ae204442e380470e0e1bfc296852b0a5e3e2c5bf8be7042e1dbc2e285c917a2021c11681f50eee1f1c41b8265213610b405583490ddd07d608885c7005a15c40f990c5053211bc18781f4842f168c08885c7005a15c43b881f3052a085c150437f82262cca132c52d0a5e337a117c5a3016e14b42978c3716d208bc7c580011992121c2458cb32066321a117c5a3016e30dc5b48be316663324240848b19aa2f841e58cc4822714b4297811319aa08bc1328b69091e12342448cc906fe3e2c5f083cb0b06302c1e1437f990e42bc65942658a5a14ac62984751e8a332400880190ab21284251879119663a5c643422f84ca04442e3802d0ae208bc846426581d603a41bf8b690c6e11ba117c29d052e332437481f4843f0b2418141f58a5a14bc5c74113822204140dc81c721090446089822f02221ba46354111822608bc10f85590aae011c2d18571206a329c1c18be30a5a14ac00080f300620dfc14b8c0d0462172403f81f504ca1dc43bb846f0ede3c5c63c811116d211942338ac687ff1ddc78b810a86ff14b429580e701d611ec5b44113845e314c5a180790b4626d405b8b690a5e14b47c5840117c22fec66a84990ade00cc1cb8beb0f921d6c3df8057043e15742ad85570b4602dc0758ea1006615bc1bf8047206a2f9c209811317a2172403f876f07fe11a427489a3085e2fda089c037038e07040438029045a41340818183061e044c14b8bdc936b08bc2d1810500011db60cf903a845f087c2ad86ff0a5a1c3429785a319921db41178f8b17f610045a18cd50d622f84340849717d620d6297807913691db6296852b0c42188c5b48f0708dd08be5f18cc90ada087c2ac8557008e168c117876d016e316c81a8b69194e0e143b787e78b9203cc606476d999215b437f870d0b460414018829d0eda0a843598683148607cc15c877518f2205458c8b688edb2f8c02a8cc9045e059414e8c1f041200c42b6821f0aae011c37f870d0b4608ec606876d190e056466a86b10d0242c452188350ef21f9c63580e3085a0d44054476d86fe1dbc2e49035194d08be2b68771045e1d260188c28845f20642b680470b4602dc0a682a10d0616a210fc21f08de1db415089a917c6168c117827f0e920a3c60a80b6845f087c237876d054215c463c8b69070a26a402386ff0e1a168c1178c0d16be321c8088ca70b922d6c05b8b1119921acc341862114861dbc152877118d608c40f74b118dfe1c3458885830d7207ea5afc571006a07cc3bb87c7006a26a4295852f1f2210442048b5e845f087c237857113522f8c02a81e70b4608bc05b803901ea021c0148387190e00d40f987770f8e3e446428b5f994e104c654422f9352087c237857118f22da401881f30eee1f1c5ad822f190d2d6e10f846f18f22da43b680310ae207cc3bb8f1716b633542d18b1096b703ac24181109633123c322421f93522f8c02a81c70e1a098410f82db041d1e6e0b2876f04d617145df421f93522f8c7a3821f17c61e4e02a8757806e1d56071807a843f087c0188289057e168c654815919aa0f7c3aa8cc9215e14c4659421f8b46303a023c5a30b0a162c2c480470b8e26a43ab80b70f2611bc10f814d05411e4e2c2858b0b12011c2e389a90eae1db461582a08edb26a460947578b16162402385c70eae16145f1874985120a4c2378b790541087e1408756808f011c2688065038e06e40b1804709a201940e381b91f56168c10f40478b12162c2d18cd50f361e4c2c4858b008e1db4664446f8a5a14bc5c440478b12162c66a879b02a233d458c8ce1005e2d6c2c3853d0a86314c5b4848d01d60e5c3df87c90fd61d6c3a3846d08de04340b5806f00da073c02380450e9212d23cdc5890b161d5c0e3852d0e1a14bc2d182a116be33243cd80b7050230ac7c582dd170739fc5ea479b80ca1e6a58cc7570b12162c2c28b8316320a841498c2b8eae09fc2c485a3016e0a041478c2b182b1cd46354b5f852a1d5a58cc5a30f2616145c1875704fe16242c5876d19921a9c2c186570c5a0a24615476d853a1d5e2c4858b0b461d5c3b68cd502b2171c3c985890b162d7c66485850eda335458c8ce117062f8c3ab853d0a8614b4295802b03e61dc43bb81651e2e307c60a8b69185a11d260ac0eb091e04425c1c52d0a5e0f2c1e04b5f963233842c4858b0eda335429e8c53210e2da42e380eb005642342c48b1919c2162c6298b8316d12c662c4858b182a2d7c251848d163233225afcc150b12162c29e852d0a5e2d7c7c58da117aa31e43ff8b6896bf3054019853d0eae16242c58b5f19920e5c3df81650a8616145f18c1f1b4230ac31682a304f230b600c820e983f0afc1648c2b01d209a25afcc150a7a150c019873896b714b42978b5f1f162d6a60ac5890b161db466a87570b461e4e0a880b68edb16242c5876d19921a04268870d0b461bfc3588793151d304e5f18b7980aa1e123b6c5890b161db458ccc5316d11db65bc87931826162c2c485c70b061e4c268853d0b0a168c01681f30eee) (ReplayFast.packedGroup 6 0xe5a3f5c4f708191f9e0788120830b15bc0c247d18b1e164438b42a38c5a0a8c32b47cd8b2a2b323ccc57d213d0b1632e82c4887b14e4823843c8f2f017c1e147918b9615e42b447858b2e0f123adc7130e1614b409b84cd00b7016c0e64733852e0a1c6a346eb83ba03040e64687893a128c6c6467b8b1607fa2e3c5c705120a746ed45c7949a36022a5c54b1bc60a746a4454b85160a246c84547838206fc7fc827a8a8b079c1c4859f015915062888536821b135c08644db8bae024c2938525081912b62fd856886af1c941ab446d816a11542f6843c88d3021c11644678e4e1ac221bc1e110764194295903c8757077c1bd437f9d0a056a132c483093612641328ca4842f05ac0c741f589a63dec80c8534831f074c0c7410d8e3a4162083c80d0f763b42005cbc90b46002c00040b988123302026c0350729002e10b856f00160dfc0fa8033072e1f243ad877908ce013405c80eb021a041c3ea435b854609e205cc1f50ade00cc1cb87c11d2604141bf81111b4a09fc05c908a845f114455e40b9838e06e42a3404d82220e942d1800b045e0f7c10b81f50ade00cc1cb87c50fe61f243ad87bf0172369405c81f502220a240268c2e8173039c2348544809b2d743f58e9f0702011c296852b18a630cc25684db07560d6c59f846d0cf602e402685310d7a10da117c1f5042e15bc005822f0a8230d2117c37f08ce085c0fa800b022215bc01983970f823a4c63c8cdb01d6369413f829318b208bc33a908a8a8f19d4117815e8a8b03ac0748c328a8303a41448da4821b0454086827f01ce03a42348c330c5a09e414982c918a911ee17a815e88df135c54444698a5a14ac315847a88cf04140058112842f085c132cc531929085e10b81110016326425681f50a5a2cdc08883a50b460f7a10bc00b193204442d180b7186e32542568571193204441d2852d0b46085c5ba83e5005a2cdc26c8f36842f326437f852d0e1a168c0a686b918921a24549400b8b4600041328bc90062314c64a80eb03ea15c4088852b16fe322c0058b75042e4232005cc9118a6002c64a440f833e3d62200c4e30cad0996088856f0802103c0fa8033072e1f243bc826508cb0a4c0f942658222100420780330ade07d41cb87c90ef20dfc6298c550d4e07cc13f828904ca30ca207c56f0b4602dc61b80350a8e07cc8638cec8803168c000840f006604442b781f5072e1f0474987c90ef20dfc02385a90cea07cc374840105260a5c6348c45045e2dc2207c5a3000209fc2b781f50ffd100614482971845099638381c10c5a0b2410f827904ee0dc400c826487f72d3c22989b287f308ec113437f8b460fec05b8c3717de0dfc0008bff0916121c1fc8be086ff0dfc5f985a307f602dc200857117922dec5f0440188022ffc14a815117b110060e3870d02a22f6416e828117050fee1bf8bf3022207d42328bc917c215bc01a83970f921d1c6d2829317b205643e58b668017012c1c080470a5a14ac297843316962d344e984690fa61f3400583fb101d0fbe296852b1e8a11d42a880111d210dfe08881c70372168c2688401081e2f841f7810506fe05721f7c52d0a5e02dc61b901117de2f9c25683ef1661103e08880470b4615bc01a840f016e15041c084ad08fe0e5c3df8e9f0fd62ebc1ad876f009618843128b6717fe2cac5ea440f806a15bc20081110a5a07d41cb87c5102a103c5f784ad166d10de08684db0d0e05ac0e981af0e7a204c40084370a71103e296852b081d1196296852b01d603a45f78c3117a9103e1c68f0718a62f546738bfe88032f2408883a50b4613441ef43f9a0662fda1f7c43317d50dfe01d81f509a21bfc38685a31fd21ac459e8bff0d022fca117c707038201541648785060608242ac827706e208ba10bc6ff0e1a168c13f829d052e0a4c144821717fe320c6318c410592056435882a186e20c0a10bc293042e421c134c1591891085e10b8c5302220a5c0fa8269095a328a134c52d15110996104822f84760c8a10bc2970dd231da0fac1f5042e08bc14b826518a6127c2468cdd0dd631ca132cc53192a319c24486eb193908be10b80310ae207d4088822f04ca43245ba426598a600c42b8848d21922e12117c21718a600c42b88111008e14b4297822f0932123466d81f321b21ddc3b986750f8e3a4c27283950b4e01e420889a1199908be10b8c5303ea325424486e71939085e018857103ea04441c080470a5a14ac297821717c2329414e848f192a0e3478384751e8a309c073801f0032156430f855f081e322c1178b751e8e0afc77882690f2e152c11d85c91811085e018857103ea04140888381008e14b4295852f0946127c7b08cf117fe0e3478384751e8a3104073801f0032156430f855f0512103c665821704d20afc107422f8ae20e0402581f30ee23a7c399876f07f2274a10bc7990f2e1f1c2a5839507de1bb415d41f58b0207d483d803b1d2e085a0fac1111eae08bc0fa8489170a3334016804b00da1d0474f89d30866404465f41f5808e2e34668857103ea1d043a38e9f103e274c22885a6845f0e1c296852b0a5e3c1c62984751e8a007c2af840f04ca12845ca8c411996335c2b8802d051210cc11781f284cb33c45c68cd1198630e421990c5045f274c3e88776842f085c629822f19e2126c672422f894212546754217842e)) (q (ReplayFast.packedGroup 6 0x15c43bd48bf8c06411a43ac65110e70bfc35a475b9ebe284a2fdc5fb1dca392a263c44b166911c630a870b202a178c45f904f0c0216f4238865108cd11c680a85e3209e039404f8097117e11c4126809d0b961c2c82084c70aca159c76b8e851f560aac0ae44c7898e2514793894909b22502263c601118621cc49289431f0621d2238c6030c020e241e08785098e006c00c875b1e4e3b5c23883470301248e537851b138522fe80a85e30c2a26d412b86010b7a22fc17f8e1490e718044618f271282248c7c18872917f18540729015136a095c12184d1013a025c04f80dd09ca04bc7f48f611282248c4398f83117d3fa630084bf0c06027404f85e301ca0e243c2801b00323c9c7f483471dad405638586150b9617942bc8655206e119c2f3904f049a180c80a905794ea1364537504f8c2a411e4da8256a07b090c12b820b069a0bbc79d503789a218542e585e50caa1c1437e85e7206e1bbc1a682570c06405680a8a6b0a3229ba81bc4d10c2a179c28589b504ae180c80aca5d14e629b4535844d1f3e20a44048f84a0230124033c02d00cd3eae742816297cf20840178be6969300cc2518f0e962718dc7d5406f805a01ba4f5c2e706ad27464e889eb156a0ccc5894aad89be3bca4f2c511169127464e88339065a2ab24e8c9d106562792807c15b02c204bc2724fa38e423e8a802c0fb08e93ff6009802101553e8e22b8fa2898f1c2c2cb84c712952c8e6c2848b1ae12c7e58f8b2286df1c8c1b741478aee051a7fbc451164d3fc632882bc9f3f1c8c306460b9f3e182a7f4c5cb0e261c143889069039a10a421780970302140425b84711ec216642b44b1f88a22c7a7f0c7211f453f6e0ec87250a763b4c3c34e158dfa1c2c1334dad842a36b2708c181039933b67ba8ced1e79382e32d84b08f571eac20c84151c151eae70a84131c211e7e1c4838707c11bde00c8180858b0d6432e82e504c61bdc3cf87ab058a06ac1854fc58c9a0aea7ddc2971b0137ee6fd86811bf9396e6fc8e5d0d06396a7d9c1d90a7530d63928c349f57040423c499ba0a6266a783c11d1e810ace1368f07064109c613882b29f4f0efc0314f319e6201b21b5c36b127d063e0b4818e985b1c4c38880f918593e962ae85630c093e5e1438dda9ee737241458e189ec70d645e14e598b2e0f22729c62d04f1392e062844299a703040314b398a22146c59c494b8b2e0f024a2c94b09ae25125acce4b1c5a394c5ac8e58927b15e4669436b889624f20e8c1d1066e40541b54f618e261c443858063099e0e3482e4981810a020c0e6480f901e2604225897e9ebb174c1154f5784c63eca7a2c51d14f13cde1f183e909be0f22797c08f03992fb626c8bec9e2706440554f0783760b6a782c00d002e02aa77bc929089624b25e1cbc30a813b5e3268ecb8e0a1bf421786ee9d6f07ac16f4e99866e3baa1aac35507bd3a3e21683e29187230c45f85689d1b0ca45084e838b1e16f272bc01b078936361e483e086d7074419b836a84df0bc41374c2b85d230aa6a4c5590abe181267ac471136533ce2258b32939f273c4e6832d1539273e19b8329139d33b60bd822a84e71c14385827319da0b7a677c16906623c4a676c1bb0649339e2cb83e299c305cc1a2826d0641337e0f381eb05b133562c785ba99a7163c2dc4cc58b9617923a1c02d0e862b32256c5ff0959131e26584c7026e0f1246ac1eb071a18dc2b448d391a623542b44bb785ce2eda65cc12d05f23cd2137c26f1fa532c606881cc97db1c7431f851917d930d60ec8337186932be0e98cae831f063c29a4caf8a6a200c3af82168267133409984c69953022c1154abd966240145994abb957a112c55d4bed97da14ca651c4631cad327e2928fc498ff0c3c1144c778e3a14ea09cc13905bd203e22c880e98d7049c259498b88ba262a634c2f70d65262e228898a98bb1c7454c418f9dee063a001c00300d504ce099847898b709b44fa4c4583a60ccc7d34c3d8a0e14040bc8f38986b147476b8ac698671c8429946479e0a191a618c1370421019e8368066985b03f40e64c2b866e2f421bfc5550aa60dfa614c17f02ee11e260fc13905b907260e48bba828f00d40a34bbb8b1a2eea5f7c0fd17dd22de45b8f9c828f051c5884c15889629f2609c6af0b81303e18782b88ecb04243b24c0d960a114c4cb4c0b930e11444c04c0980ba083a5ffc3010b812fae0428bea97e701847784be79e0201ba4d5c05d17cd26964d5844b134912fe02f84bf078d2fbe188827a97d706540514be7859e083a5e3c1d9178d2f8e042819501552f86189822c97bb19743464bd581ea09e20d1c1a301512f467c28ed3158d2f1e3928ff1158d2f0e35f8f62977f007c0514bb78cba1a3a5d7c3d500ae2eda562c45315892e3e04380a6971300dc0534b83978e0e525bcc01704552dc60b7810296cf314c5e14b5f9e8a3a620fac50d03e92d760188eb696b70a4c8664b4f88aa403a5a1c2f120ad069e26b81a68fe7125c3f947918b1e1e422a3c0fd0a8d15060e98540842f144410b44658062119235dc3610d752cfe2938b90966702f47fe4b3182da3f6a595c5151eb92c462bb804c961f0ce47dd4acd805a2c3a563c72506d129360628f10936b1cac79749b38a563a0a4d1c173064920ee2b78820906f00fc2118fa4901f114c53b47f38ae6) (ReplayFast.packedGroup 6 0x8c465b40e981d603a466e4ed38c46188466ecc3918f23372593c457164d35167698d4b09163512769c4a3091a37721b7c4c11da60dba3aec5151dd61d747bd47ef8fee1fba861c3650c021c5a7d6c1d31f5943062c983c082fb137c790417982fa05e285dc12f216b076c0ae50b382fe1b4419050b1860242be0f1837aa10b164c85c4ef98cca137477c45ff87be42141f343bd8bfe0ef422350a78c563c8284fc3cd073505e60bc8028a1331c9c43950958b9e10327eac44108861c2c0e184ce8a131b1428446cd82fe3f52364c6c90d9a15a2848c5f71d49423606284469d230104748508b869a0952843c23b1679421601d83a297cf034c5f350818c2a1c5a83ec3d3217541ee39686650d6141c601d83cf1bd941be0c180d3015140de01e9036a0db022401e80a6a0bb10a482dc089014d414e0d0903aa0a308d412c504f80aa1f32824c08301123a92823c3cf1cd1410621680a8a07b03dc0145037833e344280ac577200f00bc31dc63b07293fee34485ac9fef01c479a4ee789c23b9a593c7210a71266e4cd905308a62c9a7f6c3630cce1c5a568c09315a13fa60308fe88b5f16cc2d785689ce339c41084fe98b3e0f12266c66d09993f8e18a90489faf3fe413b4fb98c6618bc38b4fa58cd21c5c31984ce9f3f165410746298c52189c38b4f7d8d8e0c92772cee50d9e175c191436d83aa0cac1b64c598642040c36886cb08e52c0e05e8f7c960314b4295852f16022c0c2318afe98af316462b81cc9f2b198c33085689f1b17442344f618e5a3e3c330864b0d653c3e2f684550c193c0e17f85c09cf30be44244cf58b6e2f5a647c5b1191d04ce36286c10e061374233864f02660edc05644c18e42130241ec71d05d220f40864c8f8b6a02b2260c1d708ba14ea012c025018a17dc7528a4d0a5e077404f84c10a5e17dc6478b7f0e520fc41c48f0319ea22741de8f8e89831c3c2cd85cf1cf23b940e684c11365323e39488310e2e1b1477243b18c96119a012c5d90bee17840628ea5004a26cc7724025949a0e241d985dd004a02b42ec85690e5217dc2f083b1018a3a94297862f0e2e3c3c647840c804b17dc52685e1018a3a942ec83b10042103401289b29b87370c1458e06804b159c0128f389e1f29341d8872917923c0e4d98081200e067c69844c18982017c1e34ee78cca13323e1c7c30a413b5e1a2902e9d9300fc2be8e909d2f166c38b4e698b023a420b8c11b022e0d9406381cd02e23f3a72bc1e704951e3e7f682de84730d742f8878f047138a6096815a87ff00c41ff81f29c2b18ac2394d1d9a3a390a708c55d1cad380603d805100ae111a6f6c05700f504561a582fb0755043e6388ffb0f5e1e32005c00b0535001608a8005021d36ee5ff825e9b4b164c1ea85bc9a5715e42ab85cd0d5616ea64fc3891a5527be28d850d13dd282628d850d1411069e28681a6927b184c49e4c1f8be23f5a3f9c02f0fe51f5601687d484df19ac1374bf38d8a327a5a0c671183d2cf62cf8bf288d70d248284385870a11aa59bcb37167a134c5a04da18c0617dc12b49438c26250a695c5970ad114de38e8536967b136459bcb3d09ae2cda694c9c514aa0cb452f4d2794e6115c5354d218282073268fc8411b06126423f8d8893db27b42888b248ff700ec74b43a18b020e82238c05508e11f0e3fd87c2970f15dc01a8b869a3b39a42468d909a3715cc01984a319f73e543244c15982a115c67d404381c6010a688c089085202aa686c73f186534262cc820a9a0b1c8455b4d0394ba29d41738a489a031a245474ac184da3dd2117c22f158133f61ab8a5c949729fc52f82e71495305660a8a8499f7114453b4cf994da11445394ce794ba285419c89c2905720ac7dc4b3b978e284a461cff7165920ae4158f9e917f01fc86048b99f1a2c3244dc1e5069a3cea43ace851eed0ab61568577006a3f8a3ffc5730ffd20ce6a78d5f0916355a021c615008520b6075848d1b491c4e15e82c905751c462458f0e8d0f22e444a867b85ce226a238c5991de10b0e2cc82431de1010e46184710dfa1c2c662842d00860fa42c788750b75010e461847116760394021858f09c616ea021ccc5117e10b423883e30b2e0e2406e842f0852025c04f85cb01a6339c11a823f008619342b4801b1e6d010e1f185970712104413f870b1d960d1c38988d5096e3964021801b00be1c442b482df09ce187c33d82ab10661a1c6818d2b1a52347c6848d11093a0b0a343c571105a33ec69086831a1919ee419867b1a56347c67e8d090aea1a1c6d0467b8ae219ec67c8cfb806a3c0c5884cf99a3a33e47738d20906700b403487410e8e1cdc75087c90ee62c443ea8e29216e36ea416c67b0c82348468280350b163fd233dc82d10661e543e38b110cf63402389c34707c6165c38285011e6e1c4638987110032017c7084ce78b9635243028fa50f22339a59dc59901ca40f2247c48f09461234700448f9be6123c6f64b35966a33e467d848b19fd2cd659a84a3091a349a59acd21091e346a0fcc01103f1230e07280dd08e2411c11f8603166a0d444614b358bc616042bc854d1e0a3cda1fecec907f9252659d8451165d0abe157815c928b112c53649438b1e25062bc85bc91871c1437e86550dde15542a985510e261c443c4809b012a06840cb82bb039a03e4098827c8ef7))) (q (q (ReplayFast.packedGroup 6 0xbf44b888f70676085a858c449114e42be8098e891e1524ee39586ed215d2136426824f10cd213649d884d03a6112442f850b156f17b43908451156d40f61a18bf690ab21541d788629ea706c41bd493b8046005429380a690b71c7429984d710b6426443143e581ae0f943ef49298e3a1c844ba43e587ca1cd60ef834f1e750f96127837106f20c0400e855b0e6a24a40ef80230ac200541f281a5014e06f40b9822d049640f476543e5870e0e240a8814d07ca227a494c2f5041d1f7e011801501451f6e229845d12c1140e1c5838d174d10ee2f68fe081af10ec2fc80d688770e341c5843b126a1b3448383590a56140c285885903ae112449690b11252113c06b80b506ca1ca44d986c510e21c5c49781690fb624ec38e84d91da622f23edcfed0cca23e449884d3024e3d4c29a443b8a06142c42c81d7089224b48588929089e02d41f6841d01771f6c3ef87e1100e02ec21d4503889224b48588929004600541c59061126a140c05250b18bc2035a264c4c9126142661c4838d025e137c26440d781ae24941c383890f3e0f8c271873481af24e442c8449125a115405a8065213224d40eb80d70e9e201c785850d125d42661c5838d0d8a14042858f248893180c224507b8d9a24d2224c3890716033c224506d836a092a735c387071a398e7318e3d091639aa81ec5650aa62fdc08a86568a0705d428150298aa615842f24fdf8bee11024fad0131fbe31c2154c9f50d8e0aa437742c383b604740d2413585ee199c1b182db05b2071c09a82c30e2d06360b481d30e3a135c2a088051002200c41c87a50ebe3afc0c68283051a416208cc16f02320692319c63308e540662db84dd20f5403617c9028981f303c15e4fff83b641527c8cdfd051e3862797c6e10dae1c5a786c59b0ce242e2775c2f51ee13b4e0b4851d06663eb272ec45114d935ee7168e5d094635ea75dc50f147d39e6287851d0a32280a72bc59b0cca42e22e6c5cb0b9a1c5a658c9811961351e6c5828b1a8d2b1639386b8931b2b144c64dbf88a62a126b8c70b0dfa1ae269fc64b0c9e15a24cbc459132d33c60ed817102bd2a4e26c84d3152533966ba84931ae13376749838299a3166c33283c8998719942654c3b885230ea65bc56f0b162e0a5bdc57716f532ce2fb8e58993b03148484c9b825e199427084ca990b074c288853898f7115c28e8d0498ef075c63b4c09825a302209cc671027131960f18e2887fb0ff47c545d78126175c1154c479f7211e261cc4f708f130961458299053a34fa60bcc1705120a5c6e74c179ad20a1c6a54c078cce39e25fbc72f21612d961b0835f16c92f161318dbe8ff314b47ff47e59ff209f228fc51f19dd13d622a882a83530fb435f816d166213d43fc81a90fca10ea5d5c4c507912e36188827c96f300e481e4ad384762b4c0794b6b836e07140ae4b4783760c82567c50f07da13d629c901909e929163ee900d0839275e10582090aae2de2305c45d0c163c2a4d6c17517e614940d2842920d926a6113808b1e5d20ce39084c108ba3c32247c48f1065206e58983ae8f3724a449380288f0315c40f7421b8932086a3bec5570a9e16ea39ac55b0aa616ea2e2c55d0aaa16ea2c2c1e91cad0ff675d8e8083e307c42c285c506c20d7c0f68081212e3094603830716ca31920f8c5c50e1206fc1b1836507fa3194040819f212e1cd4603821513ae07c43768c9b0a0e1444567458586c6283c0f68c2501da0b04623858518ca0aac04045858b0a171604085c506c2284439ac0ed06c20d7c1fe8c6503da067c612835305820aac62345c586c60d8452243fd84620ff22c2c30707fb425c60343838b16169a0f8d037010103a63289098809b01345e48c9c809b15dc01a804d0a5614bc0f887770f8e0e5420884090ef901361c19001009a330c0748b8d179232742bb803504762fdc6688049082618ea1c1c04d198603a45c68bc9193a15dc01a852d0a5e305c03f85c919a2104c1ed882108661f2465987471f1630745fb404d809a32141c140e981d232cc4d4855707fa40d466143fd809a14bc0748cb3175e33445e48c9d07f20004374829718f503a602680e9070732dc60b40e9809a03a4005804f05362f2464e8035190a330c668841308663e443c0881a81d32f2464e852b19a22dfc661841308662c443df8e9f1d420eb45fb859500aa3bc445f823b182d013667880e9182e08c463d804d04fe0a741458bc50e6a30e2026cc170a562dfc66185c900fe33c4296852f07062fdc7c5804d19650f6e20983fd16210136668852b16fe330c21985751792327420983fd00990e0e60b852b16fe330c2e4838319a233c4769857507f232741f8842d07b62e3401681f30ee21dbc2c28baa87b733c437f870d0a5e038c1e783db07b232cc14d8ce50d6210cc34089ad168d0fe62098b8681d333c4775829d01d233746428cc307063b4c2ba808716d6171461c90bf02ca1e6c135858517560c141fc8bf6a17f0a740188575217d1716043829d0062321466183831da615d4187822d044e17142ab823b17ee2eac3b790be975714b429780470b1a0a6c65983cd07812dae0438cdd193a2dac5d58c3896d73bac67880e91da6128c14e85751dbe0c145b54eeb99e233745e28087007a067c0558411010e3b7c216830f193a30e41458b8699bb1c1c37f86ee996f) (ReplayFast.packedGroup 6 0x14344b783af12060dbc22480d711ce17c47ea896088930fd41738bd1065623421b7c389071a069c4b783af1206197435f850d06b20fd45e18811110a200441f81d7013e219a0b6c1a912520fd40b6836f12be112409388e5106621921b7c36f0f1611442f6850907ea07647f0450981ae239405e8fb711990dbe22885ed200507d62318c6a82db24a40c783f502da07d4093836f0bda17bc4ac88df034e143406b84c1915a11361738eaa86df22ac494816d03ea0dbc22886bf06b2063c1fa81a70a1a14cc40088110cba21c21b7c12706b2063c1fa8959034e22b432e8bc3013e21ea0fac6bf06b2063c1c4838b071a21840d3850d10c6215432e81f51022200442d84511faa217a0fac5ed0bde217c224885282db05b435f8359031e0fd40eb845d098220041b7865b03ea11321b7c36f031d113640885ed0bde1fdc4ac436f87ea1304400836f089a197440885ed0bde256c22488e2889b0fd42608807102e1174284860c86df0fd4260880d1002075c1c4838d06de14244088659099e048c3b380b3016a1132284c5ed0bde1136456844911290dbe1fa84c11002075c32e88110bda17bc22680d705ce0dba226c38907160e347ea88de835324a41ac818f07120e3439f81a9129e255428f895310ba069c28686bf1e161f844a841a9831e0e241c5838d03521424226896912e2069c7ea896e889b06a42848449089a1afc224892906b2063c1fa83890716143c22b85331012156c42c88128ab7196c32e88951c062152226c96711ca219428c8b14835324a42ad80d710d217b422681a912ce219428c8ab890d325c447388478896097239fc1270a12211c39f88690bda17c4473486992520fd40d4896712e214642258d0c8c4b0e241c6865b0cba1892423c92906b2063c1fa8389071a253c4aa851f12a6069c28684510d7e25443f08c328e7f24a41ac818f07120e3406b873f129e255428f8953034e076428686bf12a220fc3f0c3af10023c6447d473f81ae049c284855b92520fd42ad81a912e207647d141a98a1e112c0d4455b8dea17b44b881d9089605b4567450992520d640c783f512b225844af894d034e115c28686bf115a14cc32e8809102617bc46f89eb01ad063e1fa873f12ae063c4ba845712d614646198807102e1424476418f831e0e342ad89b312e5156e39f8957071221a45268963089625ac28c83f504a6043c7c288010fc22ccc470418f90d21cfc4ab83890716063c29489730ab6293483089628ab7221c0c7897302d6074c4b5873f12ae14642b285530ac2156c4ba892908ae2c9c423880d02121eec52189b5021e2c3c469418f910e1cfc4ab83f50aca154c2b0855b07160e343668921031e24a4474418f9242221c0e9886912d61cfc4ab851907ea0e2452689630896063c1298f5a91d33b4c469486990d21cfc4ab845912d614641fa81d70a6a201c3a78fef11d21124809896291db24a4306473f91ee178449489750a121cfc2f0897508ba23b247bc96b031625cc28685e1125225d41fa84c10a6623b64348451024e258a470c25111d1041e0838fb28877114421d418d866214440c647e38aca009c2b0834319da1f8c79d48dd867232ba2a0c71d0a81236669a828b1a75235e1b88d68917b1bec42448ad87120e3447e83af12b521561c4838d10a922561c4838d11ae0ebc471487187120e3445683af112918964b683af12010fd626883f5115a134c45544f58bda13d2077c62501dd21662f38440909b0e1c1c4861b07bd1fde22488e08fc70bd413c4783922e1b344b643f587120e341fa430784a201ea135c1c10e2d03be077830704d61e0c78e479f885e02aa3cdc299052e362a39ec26d05b20b5c3818b468de31e7c44f451f8bde17b446e8449129914262f785ed12c6112447444c98e061be435a441b89d242da1f2cd8b091a39921aec0230ac208ac3c4425d8a1e2af2087c25d004e00740118015124a049c087879b013e21c40e9801d002a009c011892504ba049c087879b031624d4496892f0a1a0f920d8cd23108a38aa0c5c5230a05049e1c4838b1c95043e208825d01ae23641ae838b071a24b477b80bd021e24d436689b30a06142448388710a1624bc0b381b103a6106c29a880110061cf43af851f11da4264498812711f201e475381050315106e28481bb125e0e241c684d109a61322087c4111dee24b406b88d90a1e0fb45998abd0fc61f8448387f71002106c43887890426043a20dcee90de2321212ec0d704ba009c00e8023002a106c2f0879a8837106c426450987160e3428444ef89a2347a20dc85911ee075c06b88d907160e3445e8fef13ea1d2c10a87e1120e2ccc83d40bb8a262ccc1f687e30fc202ec3fb8801083614e429a847f0de213ba06ac1d701a923de22e84531272213610b892c8e9b075c22e8d04842f0e241c58fde81af035c12680d7109a085c49a85030a461d3210bc21710e214440e98449125a035c1f2874d109b094449c474d8aa615845b743e58bc22adc49c421781ae09442a98561013e179206bc0d707ca085c127874d1099222e6128c168e9b154c2b0874c909b093c426850b089221ec85788848fb70b44107474d8a4e179217ec38b071a24243668946842f035c1f2884d0a16093c49d888b039e11241c5838d2162258480987db0e9a1d3c3af8807188a14e448f89290d9a)) (q (ReplayFast.packedGroup 6 0x37321f2c5670aaa10020c7c17f031d0ea62fe824a871b005404a8fce87171c0c37d833f1ea60c821c4c015013640221c3c57720210df6190831d06df175433b436d8476095a1b5c6930d3e1c5a1b3c1a101123f421aec4d908dd0d5e1a481a485fb162c2b885a884cf1c2c37e86b0848f198c2d042179b06210427783e483eb00ec03d41b1802a1b2c36785ae8357125c2408e368353124c248847d1c75063e0f581e90da20c920c5c51906ad05b63968bda820f1c9408341278cbe07d2092c51b19dd035e3d78cf2802b049444f801501ae138c42640d7802a138c378825901ae0d9c6004125913e005403c84e30de1043e3938266814b1e843b940278e0a1bba011c72f0e5a096a00ec341075500564558023014a043c0ec889f002a0e241c3807907c6168c84c818f0e3a027c0c5816d07ea007417e8f85100a200c41c875f176e009c10b887f11fe3a6409688f3068e09b456082f10f9a0b5a013c0150316008c44f809f05fa029408781d907120e1c03c83e30b46063c32d80271095043e0f080d706d6043a013c18f002a062c011809f05fa1c7431f8125004e22c2092c3f51f0a3da408789b510d9009e231818f0c7a196c00a818b0046227c093809f05fa0e241c3807907c6168c069802707ea0e3440288010fe21fb441c87f5096212cc3478123035604941708f7909e2041425388451a4610cc45340a58046227c00a8127013e034c0c5802702da063c1fa838707120e3448a886f123606a4488871d1ed2426403c88051002245c1f187f10fea196c2d184b11656210c1d484330c7a06c2011c0150316227c0b6818f07ea008c2b0838707120e2c1c687df0a4e22ac123891b10ae06a4116871d0a1a075c84c8e511c8e38dc6de883f122e172440288010cb61fc43fa84b3035613cc35e80a50c7e128c475811d1b09091e00a87df0a4e0d7402680230ac21e24115817306921b1c1b088ab07ea15942a981db0d0e0b0c0d2812d0cae12ac73586ef048e054445e435d802a1f7c29380230ac21e2411580d703b205cc1a488ab0316227c0b6818f0a1a4264161821711ea18fc41e42fd8a1a146c441429183c60bd4395834306f506a600a818b113e05b448a891b08c6426448b40a590721fb4013818f07ea0df434584a9094a1624019856f0ed5005644f8027031e008c00a894f0352112484c895105fa0d7442e81d7107e201414880a486bb227c013909905fa25440d4844902da24341fa836d052220147c2835c8523009c0b6890d02e60d240c7865b0352112438e894f07ea15942a9838d0fe21fb441c81f511f6316c32b88ef0c7e386c346829109510db644f802700f2034c0c7909912a2196c17e81a908921c741c6838b02da243436683f5070e0e2443b85290a82391c71b8d25100a012c42288390ae615bc345436b936a1f8a17ec027129e39ec0d4421787160e343c141a9804e05b41c5838d121a1b344a940278a3e009c10b841102da0e2c1c681a905fa1b34294878906da008c2b0825104550bf622589108353140c01382fd0a3e085c455841106d6112c4af836f082642640d4436f8a06147c01382170896257c208836b05fa22ac1c5838d1ca2118c84c895a85fb14644554027804e22ac1c3838b071a389472482fd090a393c3738e4c85fb0e1c1c5838d1c4a122c724402791561464208838d004e26cc1b740278a3e085c455841102da063c1fa85650aa61c7429988050fe220e417e891112be009c294835d0d8e0fb431c865719c223f4226c65d05ce1a321f6c6c70f12076c0b9836108220fd40118561002a08ac1f6863f11e2338447e80a70cba07d40618e9b12b50fb61c6893f2132328c4ad402782da244428f88ab031e15940138553070e00541c686c70e520fb432b88f10dde18fc1a481211e290fb61fa89b5068e043c46488dd10f605cc16142fd831e1c741fa8533100a20e428f88ab02da15942a983ed0c4a246c17e8901089a1b1c39485f10dde18e432b868d136a19ea2f8c62506860d1c2f8468782e61594013834908d60b0c13c444d920205b448d818f08220fd4294844d06b90bf61f6868705fa063c38e83f50a66201c3a7901310c917c62f8810e85fb05b448d88ab031e1cfc0c78625115610441c383890a52220c17e807907c638bc2d1848b10850bf60b682fc8e7f1b1c3128ce106ba17c62f888f48d0f0fb41c4838d031e189438e83f50a66201441c851f082205b41c382fd0e7e219403c8e5507c614a42d182530d0e1a3a39fc3f5031e1c7429988070e9e404a343c10f031e0b841748687112204b478345f185d22fb22adc7030ddd147e20890288a2f05ac28b83390eb10d7606b835c8a1335146e9416d82da0e344d9818b06df008c00a80aa86db1164225885e83530e1c1c5838d1c4e38dc1f6846312b505b60c7816d0352259c466836d0bc2254a1b6c71d07ea14641b7886508b2075c260853b11ca203406b87bb06d90dbe1c48a4d04a6257c087844b06563ea20d4c16d03520dbc0878253031e05b40d4836f01ae22ac0d388a30a12238c84c88da8a130fd442884c188b2075c80d8c7686df11241fa8f8510021fd42608b31042e0dba260c449031e0fd41c4838d129e069c4a883af089a23ea224c50d0a1e253a1b7c18f07ea25640d384c0835317840b6c18f07120e2c1c68929035205b44b48971034e) (ReplayFast.packedGroup 6 0x21b45de8e15179a0fbe1f7886690db02dc243847d090a2f345e08bdf175921ae0188ff487df02dc5e68487093a2ef45d683d707dd219e2498bc090cb0d4400047c3833e00021ccc8070e9e0352000c50b037207040d28c3710a6027c0c184110a5e10a42f0842d0732219c4cf80010f8621946458c9918ce05441e88c49190e0a3c219811d1601219642984110a1606e40e081a5085a060c04f8c37085217841cc852f10ce267c00087c3090a21a443284e902a20f441ee8c6f189e329c5be8577051e012c422811d08ba2c2a434c52b0a5e32d45a648678a5614bc65e8c91199a13a42428b4d16ae2d3c4d847c3986e325466d8577006a0e541e883dd0f9232ac6308b84873314c44298411197a32446668577006a124427487c30731219666084e919b5214e295885314f2143453d40018e0e1bfc0828001172d218e0718861806e2b5403d485f90be2f341458ba090bf0a741448c4090bb217428d89e490bb27e428689f690b7157c2a885e490b31cd482048539832214c20a841717923242429cbc91916106465e41118092012c0884851801a2b5239cc6210c46325463c8c268da313647b444f585f2199c60386b90b2a3f2477881611cfa3b521c5c2dd05be0bc413d42b385de0e2c15982db0df213d2366c61d210119ee29580430e4e1b1438b85fb8bb6178c3f045f1811e054c69045d78aee00d424587388aa705fc3688bf90642175c59486cc89df08dc37a8fe4895312a42fd888e895319ec27782e110a212a417288b50c361adc271889c89df17c433d88510042063c394855306e2007444484ef10a5215e14e8d3c90ab199435a44a983d6079c254485383d607a46d3828b1b6121463748020846702f4119484f8c7a057202dc05f00b521362da85b10ad1212e2718cf486af05cc1ab484383ee3d0c2ca800a9083033401442c386a205d429282c2907b0ce47d44833812a026c31e4825967a11147f4481788ba075c7b2442388463bbc2a78e6c9027022401f8423014e20dc2c085cf004a1792031c55d0b2a164c03180288b5b021478945ab83a631ea2cbc70b0dfa1aca29ec28f03dd01b62d6853d0b5500ae015806c8803165c74b41278802049a00ac01519e1204600a8d3e901b00545bc46c9802a1b220bcc01502f11fde00a8e868fdf005480447ed802a323a099c01502651f8e00a8f608fc300547ca4171802a05c23efc0151fb116be00a85ae8fb300547d547cd802a21d2256c015095910de00a84368f2300543c847bb802a41923d0c01520cd1e0e00a90688ed700547e74767802a3b323acc0151e4d1cfe00a90308de300547c745f3802a17ca35ec0151d791a3e00a88248d1700547844687802a2942056c015015904c600a81308c7b00547424029802a00a22b4c0150ad1189621284088bf700840c782352115158e37486b684d706fc135412583a604920d5c493035504d639781348a8300d476145038b362eaa278c0fd1719129617a8c6488df15c423243b182563fda131c57d213d097633083b0818f005411a818f018d04562fd908c817718ac5b34021822a09740c7863d111208540f480211b6a2284225884f0176189401288a484bb063c31e8889042a07a40108db508b2228408ac5e10177140c31e80210c4a063c0f581e90e5613c444482151b52098c08a40218c4a07ac0f48f750a82008405d809f08de0cac347802504b911be23785410c4a027c010868b124e0094225892a88df1504312809f0d0d0976487844b121502ee2a086250176027c46240bb8c4a00842a084570896233c01288c680431504312809f08de150431281eb03d23dd40108563013e1af4252802504a602ec2058bf304ba076448240bb8d7a18942a0809f03d607a47ba818f0042158c012825308162fcc12e890f1216246405e80bb12251af63128541013e07ac0f48f75031e00842b188bb119e2314012840b118e2fcc35e425d831e0cac493892b04ba24ca35ec25d119503160628ea48d1f247422b890a8d1724dc22b8926831711640c54541831e1504312867b0e5218f4444832f022b045444746878aaa158c12985e48c4b1894444467ba0a2063a312c625031e085431e46259112189431ec1eb03d23dd444b462590d60ccc2f8818f046a189412b88990f0e1e9c3d888af0f1631c44528b171ff91896435862509e313c4449462583d20ccc0f58da904c626d444745f18042004c051456585c62f122b0c7d9117d154e0c78541846a095228fc12d05bd140e0c7823504ad13d60d9837a89e307ac0f38eea89df085444b44a99ee2224a18ec12f1dcd063e446818f063a13c4229884e863b112412888a508a222ca0c7c88d09de13d442782510186161444488991166179c38281d9031e225c195882a831f063c18e84a9115e0c9c43585111f5113d6126884e89df13bc4468449114a22641278b4f116513be277888d09e202d4392888906563f9a277c88d09de07ac0f381e9116617e444b824b037a3df2278c449114913be0eb844903d613bc7d484f5121e063c4ae851108d621e2277c327063a225a259c351058512c67be83528957078c79d44a983d607a44d144a7894e2204286887c894f144428d8964863b07ac0f4831d063e06f43828584894b15542b185e488df15542b18b6e8893033c301858488031fbc7bd43f583b220aa1f6ce210516))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3332033c70d01d1011e0058001009a1fec0338c99008e10e4000804d085e07ec00580e3034602e60ac82bc808f002c0338c9917f6321c1308001009a14bc02383dd15da02e46484047808e3244005806719322fec643800101720132023c29b00ce326421c8ca50016011c3418268808f098414d80471602325461b886b1759061e2ac85510b79019e21c81cb09a2329439c800b00ca098400086ff0a5a1c34297806705361ac42b686810c8a2d4459b882f00f23a4c4d783a7016a205a033cc910a5e002c5d784390002013464381cb00ce02e62198b451915019e268800b04c21bfc296870d0a5e2bfc5a58b2f09ae21cc41a400b801609843238b7519122df45c384131701002e00582e10002013429581c70a52019c59f8f5080cf10e4016826100ce061c3bb874501721f2c0e040b984c22dec05c84a304c2061c3bb87450aee00b465087cb16d230dc5cd8bb080cf019c21c800b005a098465287390aea07cc3bb87750e8a20543208683035d071e000842f009906be14d81af0f96321a05cc6210bad019e00582e10b49002e05c8067038e002a0fdc001009a14ac5d141c7800201348198c910aee05440dccbb9022309844168ccd18a631e466b828d185d019e6448001009a40cc13081b916fa322c2bb81c70536011c08887d5170e019c3b9845b219d06e6000804d2066071c14d826107f215c4023826116ea06e43ea87731d2611742d341c7801602e4000804d085e04120dcc26116ea044403341058af21abc30d877d0bc902e608280b90c8e326205ccccf04c22e1c295852f0822104c05c4105801604141328b950372098433a86a50536011c7fa886b006a2d8c1548b748373071c0dc82af03f509960e381b904ca0572154c00121360132132c001009a30dc5c2862104c2175c84d8b74820b002c082830a83f7098452184d904c214b426b8b06822715442dd41058cea098408286a5005a044c0e581fb0aea099439c8bf10c89099633a86a503f615d4016826119f507ee1308ca5055a0aa41fb8c82839709940e58ca5179a11fc61b8ce28397099424b848119b22eb20e0c261199232942bb8ca082270004026909b0225041633a857280d3135c521400b838e06e4005810502b5002e5b6802d04c2000402687150e0e072c0e386ff037207043868ba50a2a315c2f68647189215dc3068c63001606bc2bd8c4d03f6012c16d8ca117b2210c23e806901a6083c00b905288fb098439b8773030d002e130829b001611f43ea4647800240cc026460d986e315431082610bad17b65d28c3718aa00b413086750ae61a8c7cd8c63189218843884573805a098414d80471fe90a362b9828c8b8709845dc8cd7199a1ffc64845a5838e06e40b14515838e06e4268816289db164c1f044e98ab2195a130c3f704c112be016905f1e02124a23ec73b0925098621c847d04c2320a154c001009a08c460d85790ba210bc5704261852e098462082a9179911f614c847c892700b460e447d84c2308c14e8ba9055303d413f800121260132090c0410241098613083f708720aa2185c52d15260c2a21cc0010dce01321fbc0010dda0132146c28d21b50fd62c983c885530aa4641828718810fbe1a7825e874f011c2d243818c363cca1acc5571f910aa61458299184506be296852f07a24302000c1af000214ac154430b8a5a0d7454742a9938e144454541af835e314c429830b055210b464a42a9835e1ba4629830b18e6000428586ff0372070424f8491177a336c0a8837b06b20e041548e6e870314ac286851b13de275419589e886b306bc3748c530616127c5de885318e6176c0008707038214ac00f80f5064208b4608850d0a3608c44ea430b90a610b424288530bc200041c0852b1922114450441af991200040d7830b06b20e0421983a70a1a146c29589f287030e0428a83ee86b3332c243835887df14ac297851b13f90e9e1d3848708fa121465d8ceb079632921acccbf186e0d621d3c3a7092612741ac8c3719b632ac1e58c94874f338c5cd8cba870314ac297850d13f90c2e1858ccd186e335c1acc4a107dd0c2e2438cd6835f0004429850b0e0e1bfc295852f0dde17841938381035e27ec5018a0509d613b422885ed07ea27b41a189e706b214bc4fd85ed08a21c842968a01038e1c3430685c31046196c32f87a5140e278418582f7207106be38386ff0a160004377832710a61784296852b0a5e14440e98b55169a21a45ab87210bda20ac4f68343163a0d640b483a70872411440481af095e14ea1d3c52b0a5e2d341d388290f5e11b460f89b1049a2b5a1d3c52b0a5e2d342f687210c190e0642985e1070214444348cbc8703214c2f080010a5e28144fd8451197900061c08853013e14ac28689850a1a14ac2978a8300020c9c05a8453074e14342958a65069e00021c0c853013e00041fb838110ca214c04f80010a5e13a41a78a6289d30c9c39284e915fe31d44ca44e9864e0a4c1448ac70f721ec43a887a51d7e13a48098349133113a61a48b1a87ef0c9c295852f169a26c405a8453069e2c941d3c7251fcd0e063e18381177a219c429809f0a5614bc6448bb509d22d344d8845317710e0643388650f8614b4295852f18f238542398b9b179a187c2af8bb1206a0e045da885f160e2c2457f8575074e0fdc323486790a61f0c050852d0a56) (ReplayFast.packedGroup 6 0x123415482ba929b17642ee80ad1225251e39686d90bba231c495493f85260a546c0493b8cd60b6a49cc1c3036a1f441ee815e926f023c5f044819eaa38a4240484d811e08b2367c6cf0d96213249ac5790bc921d643a8f32926700f40b04931812a067c04d80810fff1f3431e87fe925f027404b87cc91fb23a46c744818b2a1202471c5d10dd21f8437186b48b5b00f42d647a18e161bf435a41b986c204440dc88fc81c3036c07080370f42025447148cb9196170a496cdeb0d0638ca495c7e10d6124a602b86698e5219a408847f7812a1fda18ac5d50629249e07c886689bb1cbc26e40ab8a5602aa492c5e30bb619aa334c401078e19a43784315862a08a2490c5151e71247e2028ea4923b0d4480f491b8db2239a48cc4c5087e03a232dc72f0cb51b9600083c686bb123432b854d0ce502de1ae80b68db71b6c37249178bb21ca448ac5dd0db2244e33581109223010c1a9490f89be42ea486c4df02b9231611a818f032a026c46242f38cce0bcc087490b8bf208d40c783650e5a1f84088490985e23f4a483c1fb041d241608881fb0cd6083a481c2d10221240624f86cc91ff1b342518f1491fb1b2c2b448fb8ff219b42b448f9876e168247bc1e3087123d61b284011df9236e2ab88da91e711444d348f18a2a23be07d8f388dcb1b9408848ed91da127c2508df291db37c42518e0891d712746ad48e98932126c24a8e4091cf10041e2466f86a61b8c4338f7c8cd719bc335856891cb08d40c7836504460c4c471c63d01d11b5636a811091c312f47c548df845a157c13e48dd934211644d248db8abe19ca469c6950d420442468c31306a5233e18988cd811e3b7a465c31301d1232636c86e30221231e34d86ad022123161b2863d0f5d131602f84c4917b1f8435948bb827e052c07448b18b4202b2457c08706fa089a415c08501451f6e2ce87da85a707dc07682a905a617342b44813902630ea3d5c7ab10563832456c1bd036a0692455c7030df21aca453c19d032e03a2451c747005522860ed8e9a913f37a414e8d4c90571eac44f47f38fe61a0441587c090d721ac70c489f9c2e105c70948958fc2072a449c037209a18f430c48918dba1232447c56f170522360a981410a55221e0a1815501d1221629580a6800f15bc2098433000e0e520e0c72d0d8e17743f08111038217d62fa87e291072f5c35b88818afe1f8243fc7ef01d121f607a802890f7039406e80e890f306f40e1810290ef18f476d48758db20c2a364c6c90a0121ce38485068e9315d43a448718ba231fa437c70f0e021ad2436c091011a0fda435c29d1ac521a614e8e1e90cf0aa413c48658c2e3a0a42fc4fd04d506c61b081b10221214e0bd8028908f351c14e82891bbd210e42182930502350a421cd550512370241acaf508a22bb2418cac309ae2afa417c17b105b05dc014482b9d2601b2262c4c5205920a620b8419093a393a411c0910819205e1d38f048fff076c3d080db01d11fee1958fda8fcf07743f2c83302b91f460da8fdc8f970d8c09680e889eb0be433384e30e4e2b1435a85b10b6a20440e585fd09e91f0e5fc8b128f5f078406180e88f4b4234700476782fe3caa39fca7312fa423472e473b85e23c1a159c26d067e0aca39cc0c704951cde02e805901d115b62b68e8a8e2f3dc438acb4108ed1c4621c870d832203a220dc41708351c1e640828b18411bfe33284e10d691bae1718ac68d9b1b343758d89093a35b2375c485090e35d2366cb231b1d1aee36383430ddd1aae2fb8ea5088a32a2345c0cf1e21197e04780e88cb7199c63444dd8cca137435c46478e16166c06283c480b7291c517908314850006000805a8803000420045f1800217c2322c0010d990dae000836a8c8300047eb4629800232c22e6c0010b9918960008c468c3300047ff460d80023cba00ac001002917b60008eae8baf000456445c3800226a22d2c0010fc915ce00090c28a5f0004802452d80023e920b8c00102e114ae00089808a2b00047dc448d800218a2240c0011ce111f60008fa088c70004695446180023fb221cc0010fcd0fde0008ec0874f0004375430b80021f42157c0010d750aa60008ff88537000482a428d80021d9a07dc00101f509a6000873e84cb00047a44261800220c20fdc0011e85073600086aa8397000434541c780023ad20e0c0010c3106e60008eb8835f000475640f1800203c2088c0010e2d03a600081cc816f2a4c547406794da29ac5128a53108e29c2026c44516a5011e00081e70da61b742ed8f430ad1002e2c9907c800303a40338047001614bc6448001175e04445da8bb1082610cc58887bf1d3e3a847da88bf17322e7402a8ad2800303a4000804d0a5602dc0d081c70a5104460008fc3009903a6297852b000201343128261008e019c5bd8b870946104c3738cca80cf03a4667804700ce002c1ee829b0ade053c0dc406781d214b403384e5199d019e074800b00ce05646674067808e0e3c00586ff0e1a019c35a814f022211845dc848d0b850446005870d0dfe019c35a814f0cea14b4295811108e6187c5dc804704c22d2466b4111808e09846718d1b1779019e074804700161bfc386806705361ae42b7814f022202da033cc5304c214b429586a319b6019c5788af308c62bba074c0e9008e09845bd40e9808e0e3c0e5847f18a6)) (q (ReplayFast.packedGroup 6 0x3bca323c05d021e28341298a1305561e1c3d8878b096a301c50786470c361592323ca1305c61e1c3da879d09a213843ad8a1b143a146c7ab89b9069228422b2c88917ae1c3c48544b580ba094425a8a0a8a2f1f2c5f78f708a071b4c45544b583ee2cf45818a4d14310eee3e580910f7508261b08208821f186c1dd810e876719ac2d0412387b20e82087c5e1021e1344129805d142e1d6c28e83511371043e2f083b3021e0aac129805d0a0628541f383a51426288c50787870cba1ed43f881e1155a3cd450e812309ae12d2281c07907390ece2f0810f0556017439480430db21ba41d983e903c23cd478d8ef3038a20c41c3850287671ca42ee85d900ba22241d9864511f601e449488310a07094c02e8a4d1576340c28b43b397ca288a087c61b021d0cae419815a821f017444482ab0fc6198c08742ab85560ecc26f850300ba2224129832b0ac90eee02e888912290ece28183b309ca0aaa195c0430556054426882e104a601742f083bb065516fe0fb820b03f703b40fd43bb83c2293444b86468767186c1558503028a13441dd82e104a617845e483b31289140e15583bb04a60bfc34d83530c2a0aba155c3bb00ba222412985bf0aca186c155804304a6017444483bb0b7e078439482e10bc217642ee86d90a0619a4088864711f62934418832a8cd3038c5b546478db2017444486470cd1140e03c83e907ce2dac78f8837193a140a2dfc2ff06a60d8416386150bb21ba44a343bb80ba222412983510776159648a830287770eec271802504a601742f084d105c20caa28bcbc715690eee02e888901c6067c3f34389832a21ea1c3c4010dc90cae55d8b3a858f1cb430b8699036108ce44a85be80bb178402e4209905e221a0f8c1bf10e501765e4805c83db00841c481a482330ccc4ed405d80ba0d8c30a82510466094c01085d90bba19ac15786450d8a07c402e83630bb208cc01085dd0cd619143628b7f193a037407286150c1a09441578feb0c3a2534071861b04a60fa41f184d1167a0eec08c82091a5207b4170884883db25bc0f6850f020e2992104c095013604c20f6c419082a08c46db41198f56289c52f8a550f4e29ea02ec1191f8e17742ec81190c36094411982530042400402e82c7149229745128a6b0412242c3f0810f06c207b44b88a3514a60a3c2b2420994ba340c53a871f0a2e0e1a02ec2512002046412981f7041203b402e88171e0a05d43c481f0858f08cc0718251200217742ec81190c2a094c01080d314ba289453582c705fe1f844148a35055e0cd4529821518090b1e52e830314ea09fc38f851714a6085419582c71a0d145e3c48bf91386145c53848298bba176430a825104a600843f082af0c8a1b140f84387914a294a163cdb3070e364a0f8ca5314ba28943d38a708233038c30d823304a6046438781c501da425c44c8971109620a45238a4b00b607c416381ed19422dec28c82b50dce2e2a44cc1190c3622624b8cc430462300a44ccbc907673e640404119979208cc01081191216038c2ee861b04a60fa41f184d111321b4c36286d7015a0ecc20480dd12ea3ddc41982bd00b625c24bac5ad11752266010890b0c3a185408884010de218c424686ef1cee0ad42858a3300b63aaa08ccbc903c2038c30e86150c3608cc129850707c63e6418188990b36100430686d3057604647c44973863203f413e433986560ce44ec490b8bba176430e861b0fc222f43698644914b0cac6d641f9864605dc433831e823304640fc48998bba187430a8021015a1bc408886311f8904c61b18131005203a407e82de8473007c58640bd817a08e2119c2530bc208ca1d9c3b31499140e28186448a0f01e427183e88467141c396861b0dd217642ee86d91216400430a8233125622f42718151128e225e1f880808467004c0f5818f11323ff45f18f7d004a076444b8233114924c6359890982b2119a283c5e10a0d23e613689088a0f094c36c872901c6186c283836311f22f2449880251ffa245247cc8f90a0f2f24283485d9cf221724b8c96d12df3aac52f8a6120c22992414cb911eed141e30d80e3064e141c1f484d110520b841818f99028a0d44040894590f6059c4a2896d92da271428c89c692db146c7a249459d5629a44e0871d1f5920a6071861b07c61ca436c86ed0bba17643748829193a17dc01283b3206e2dfc7fe80811eaa3acc2b4862f022120a60698c3b126203b485482c703e22d9413f901116f62e1c4148b8a92630f8c0f0896b0c8f00345f180008a0f1b64193850706060d4415580431e0a3ff4040866920ae2512283c6d9064e415c4a28507193a17dc01290371e0a3ff404086688a0f0c9c37686d90e52094482b8945187638444988f050c8e1e14157826b0a0d25165268a6b128a25624b5c3e308023cda47cc89d1229141e2838066899b14b426685688cdb19b447c491586c6187430a85d9122925a63f081b092cf0d840744965807a10e202fc55700bd243602f828d121a0f2202fc05f025e0f224b1c035196d24ce49987d892c315dc636495f813a00a24aec09d12b9140e072887b0002140a4aec0970c791f5e20985c900fe10cc3eb8fb492b718f401480f102bd17562ea811092b33f6c52e4957820e29724aaca5d0ff6294a27ec1bb099e13f423c40ab9e0e02aa4a9c31b04d525462c88672929f) (ReplayFast.packedGroup 6 0x2fdc044897293cb067c3ce49e183d2072a0dbc1b7038a058a4ecc9db0c3617044ec825504be0ec479a812d025e3e7c4f0824b19aa1c042be83e093c3186c4ec825f03c20ec44bc816113b60a32336c97903c619b24edc1b51ed901a60348a3c92e7186c4a18972929b1e842bd8e82926718744a645b5812e24ca256c61b04bd02262da81e302c604ac7638f9f0b6216dc3978bf70252070c77a8161051a24cc0cf84ad04b2022433086b5056239ba256c19f0252070c1258e6f05621e82044c089095a36324ecc1e312f2186c336c66d1e75275e39389d5902e238a07dc0fb01d1273e81f87ba938b0c2c2b442dd96820f043cb859b05b927065cf8cc50495216642c825e9363180c114464794d611644be42b393362d62114c0cf0495089e11d89af04aa0acc1148647044d26be11d89d6935304442008672934f005c0c08736934b0cfc1268fea83cb09640f282549347238c39781e506f641b412c48e384aa097c061824a89db13b47994033805e00cc67b43a9836a0ea2324c1e911c5190e324853f0c8511b67878ea308d9268614c8de49333097c4c9c7350151264639a825e930b1df449a49679c0e259c6e1829d0686410c6ac4225844a09524c0c23f1eb925fe1458dfc895b12b406241cb8d22072a4bcc35f04ad03de2bd869d0d223a0c07b49718e5e25c24b9c5790b7a164446449718e5a097a4b7c7310755259e6f382991c0d251e25a827a83cb0794397837a920312b4220482d88ba2622190c31f0642088c416425786ca095612b825491b32364144829d1b551b9633389008923124437249459e561112480c759120124fe0b98ede92773aac590492b9f121bba494cdc90512358a493c4891c1d245614c8fba920324040e54257804a095a35ec4b50d79244e380824a9217180c72c487595a21112380cda11cb11b362228f8a8d63349c4ab466d8dc621d2331c70f0e021ac20cdc19b032a03a225ac0f90969128633680ac86530ca436684a10cc52406102824691ff041c519485f820e2b923f5c7eb0abe30e207dc85f01f523f6729862d11f703f407c896704ed23a639386b2918b369481f41218e560482452ceed0e561b4c185489992f6117452048979d562b9a439c45908ae261a437ca7714fa11544bf484b95ee114457e4831981a11742288992905f28e42288a408897112c582482995fe1144585481788c2241a404c1cb11920082308cafd08ba2642266c61109991fe639388bc8fe31bac49a47ed8e4e1bba3f3c36312251f9623189348fbf0c5c5bb827c8dd7155c2a785bc8127008404986eb1e551be638186f90d61044e2ac8112890b121473246eb8dd600a2086c7270219114e4ff845312f11eee6058dbf08ba302a3dac4ad088d1ec653e845d12fd1ebe2bf86dd0b9a179227ac043119106c639681b087170d8c27a40478bc6011a19cc12d071505c60ed8170866b273c19a83388f57071449347a7812a23123cec021106504ce3f6813286b718b41ad478386ca1eba39dc12d0e751aee39586ba8ef700d482f4367884e0d9a3aec63512e51d6e1ea90848e6717742ec8025095215a20fdc1f703f51bc601282548dd705dc62c45cb86621d72231c5cb08c515266f785491bed1b4614b82991abd124624886d08dcb1b944748ce48dcb38f471f84a11add17c604585f08da3125c47e46c9927e41d2334ce191c1a128c6b144f1857213c415e42d79276079c16b46638912240471d46478aae005c77846258c6e30a476c456599be1f7a283c895102221ba25ac0fd01d111e60108782889b1cb435943b9946a270c61a8a5c86d31ccc6b282891b950cb628a86c886533c5447f8f7f0d9903ee07d862485c70c7409784e1175e058a136c5dd0e521bc405687f884a723ec08842519812078439b87af1de1043e15c834704f904363f0892b01ef1b4c08840d7889a057a02ec7371de1009602e825104a603dc1938a13004a035c4dc832d066e284450685d904d9035e1b183b908f228340b98e8c804b017407b82531426283c444802513720cb419b8a11141a0d8406b8a2305ce1c9476887b91012043206bc2ff1215009602e80f704a6284c507825114160c9c0128a19021e283419482e314223b4404f85530f72285c06b8a1e821f222408e80e306d20b0c4198f4109a2287c1708eab0a1e043a23cc12d10f50ee609680e30e750e36246902084db09b4676436983c2038c08e87e482431b14088410d8da2286a07bc0f700ba0434511866304a6284c38f875b0f0e1ee44048a1b0da214644dc810f813e285a086c05d021a16dc50a410d80ba285402e80f709c6159207bc61b00ba2854170805d04a6284c07b8a2306d21ec43c584b50f7220243da88390fe21c7c0f08479021e034c090875b0a1604343238151028a0f2c6698a1b03da1b444dc410d87c60fa41d284df143a286c08684871c15048651184d9143503de17f82f900ba285402e82531426283450786eb0f621e2c25a81e108f2043c44480d30a0e138c1f386470cd2287464d9073077203dc1c681208cd301742698a1a8c8f345c70e877b1b3511e602e80791429113635182bc86d31c7c1b442e981f611e2155c1770f75043e155805d0c8e288c331810f141a22241748915141d0ba602e825314260ba438f83690f6a20e4226863f1435198e0f0805d09a2135c50e8a1500f2))) (q (q (ReplayFast.packedGroup 6 0xbd41668259041e26c479b42cd828201dc44242cb83b62f24040885116c2216c13c827b025a1e2436381730c32221480081a5019e01dc370896a824f076c44586d104f209ec16582cd0f1205cc30c9001034a0924306410780d221a4093810714860b9c3fd8ad890d3270444b44c1898226520d5ca9d154e2a8c5528aa903562a6a260caf909822b2a2b6c6830ad908a620490950c0621a4114486f83b612a473b86d1198e03d45ea811b02e61f2c064886f134121a600b820e8da321a4368889e93ef01cc01448fb8df623ea4d0c9a1052a3e42342ce5b0d0a37ea4d0c9a11f211a1634286891cc124b63ac82d30e7121a6149828f052a35a2243c92d1c610bb617684868f3712d413a44cb8f3621a2196c80f099507c62ac81f10659132e68a8e1913ee36620e2c4a1038a428c265486990d23592093cadf15d62b6c0938ae893ef15d465044bb93ee0c0a07dc4bb097203ea07fc0ff00512806064844693ff0d8413a491f8052032448f49fd8b36402a0f7d0ad03dd25de2928b7e92530bfc737471d84ea18d4191452986c21b8429482a921650a5e4948297050e350a299c97708ae39ca1ccc3990a65128625082528d1b1c7434649fb84060c0a366c6cd07c514b60fb80ed0ab230c429648c382a20aea263c8c308ae131a4fcc1db0ed6213a1dccd27077229aa4fbc66b0a3d237625b8f8a90df237443749ef85960b3418c826b01d121ce4be845d14e51ec643987b0908327bc08840c9819221024fac059088d25de73a8b2c8533203c66382989173111c0649094804f1bf401345a5896a16922adc6fb0ab5114622889768a3f147c18144739172102211cc4731e7208e461e44cb91f6132a14cc2991ee51da659a848b0ed234ba4f9c88b106a217a4f7c1fb0c0927b62c8860c93d726ac39c44ed89da0fa24f4ce81041a1f9a4f3cca11a5d276e1858f32932f18d4817431981d20c644a345138aee15d42b88e4289431c142504487945e28dc5188a3d147e06ae2898126835306a40d544859612143c57c41a98352121424e8486890b06a42428e3e92e714642868afa88ff1bec4b941ab9cc606ac720847f1ccd25fe5318a8d14f2115c08349738e061c2c1294915956609e4094815c87db24541f641f983f209dc6a4864083f30c8c0fc81bd1a920222077cdb91ba238940778e2a92ab25544bf897292ab0a5c4aa497f8512051c6e34973828e35824aac287028e350214cc2991f2d245614c82871bc123ee381870b0e1e094a411c5cf104522f647d827890d740fc74089b0890f121c71a47c38f86428239dc4010ad1184639d8610901f2454435473b88ae265a2fad0230a51095e7b78e8107bd091e3b58f40836f06644424197833a065c3144137804a12a409b872d0c3606dc3f185dd0bb2091c45e86e90ac62fdc12b448b9a3a38e46c3848b1ae507062ec81c0867f0cfc5fb42b792aa285209bc9d5004a12a439a81370bba17644bf805b004a27540ed85e1056e046c020813f07eb25e444242b793aa04dc01281db0fa242a40b084d11eaa3a6c15b8f4f06923e3437485e10e6a25cc40786150be90ade39a850b0a4a1b9c297848f07e904de39489d5004a12a41a88f070e7604747a781c5025223b437386d7056e04dc76b86150b492766063825493ab009480f49c194862b9c1738adc937704bc29649a3811622ea4bfc66b109125ce36488fe8cbf022c32f496780222efa476c0a1013218f2475c13f114314ac81d46bd897a26a22fac22904a9175679c848e836f009425485f4826f06dc5c740cd826e03347d345b591da353c4758d5e8b43425c2ea84688ac7224436984010e65130e4dd8215137d06e62d081b887eb3aac531410f821e0af21d8c5351d12035480980b314510bb652184d514790a76689829d19ed0b7628a847284a30ad462f82bc836f00f415e41638032269a052c2ed014a07ca02ec1fb00b9047e26188ee821b068405440b79fd20b72044c4b504f1010604480b70ac6047c1d88025011202dc35b857f1e4635c402081b70042043439385d113a9047e04480b70d6e15fc6b88041036e12a408685d904bd02de0b081631e6a02dc4f2811e816f010412a81b702c60ec479a812d0db21b8c483812f016e0094020808913b6058411a818f0b6a2e444e083e91a0601f208fc04104aa058c79a812f016e04a409681e1076201040db89db02c20fd4128855100fa016c08f82b51f121af2128c163004a06dc4ed8f1b114227042f2855704a1228601085b583c216d21fac02102c63cd409780b7025a07841d88025008202240db89db02c23c6c36e86d30afe39fc4838f3d13820fd468189d11bcd058e2548041011206dc4ed81611e36259c73e81db1142046c08e8163016e18f402d825f0c2a408c6fc904917220fa44cd49678082407c12f44cd825e094c266870b214e327a4a6c97f1b81010639a84ab0112158c0b084ab1dea3b1c0f18089036e276c4da86e9016e10e402083e914ea292451a82e512cd2166020843887eb058404b83f507d10d761ae811087eb01043ec41e583c61cc41bd40c599ce2562044c9d90c360fd40b080891e6a00f44f28d11088a03140f286e90f410fd64ec885919720ec47cf81e1036e05844ed828d0c360fd44a6897313450fd642c83b11e6a04bc1fa8bc907c1216630d89d9011312a40db825f10b2) (ReplayFast.packedGroup 6 0x27347c08a9e8cd7023c0f4831311a219ec0c04663827e07a407888bb10a6170a330c1f701da173431846418afe25e434f86930dd21b4c2e6802117ee15cc12a463389fe1032318c6e30db2232412188408c232d0460384e48be328d45378a750eca270a021c025136a010c47145ab92f226d44eb44e98a9a13a22b6ce291eaa22f425845099a5e123c59a848b00de1d043a38795103e1da42b682c10a110b0e2458b35058634ba28bc08f096a0c5c46f45118486240a276c08f062e2ecc4a34089896a0222098ceb70261133617a8f7110921bec318851706f513060668cf88943285419d89c28897009412682af113a24ba044c089076735240b642af855e29aa1d8c35304aa05ec11a818e855f28944e182af14e50e462af89a88037006c1e3436597ea092c4d8894a836f216c0db4335866a04621accf7106b20b5a1afc37104a90a7e30c829f034a06fc0b7894705e209f214fc29f032a1f2c13b435580c20f044a58557045a21e20fcc1e1004a0bd4126837903f10ce6425845708950cce03488fe859b203c47f42ab8b8e217a0fcc2ab0eba07e2165c71d12290b0e45b806e855f17bc2d542ab81d212d43ef417b82f60aaa150ca710a22270a133c1d707610676054819d1109095e2ee85d9076623ca11cc23908e507162b78390836f32b433987ae820712dc19440a3895200a408180a282db27fc4334121815200f40db40938242024c2db825f06020482049c1210952024c2bf86a70d421a54369825d07be25e40abc5cd0e75024e09084e30cc6099c37c82f906020bfc7cc83e907be095c0a9814100e601dc12f82550e5a40640b6836511ea092c3308cd101123a944728092824304840ab86dd0da607145e789da838b04842bf86d30dba055c0e284a904be25e412c807302b20bec1ef86570abe1234266890a838b04840ab81c506be097a0e2c1210afe055c27682a302a21ba44bc825f04b20bec32b88910c0607143dd8296838b0f8c1d28a43148225ec38d8a388243055c0e282a100ee053416185791e663bfc08983d519aa16444bc825f04b218341bc82f502421aec5af82ae8587055c1508159029a01dc03981c509520f7c4bc825f04b20dc41bc82f5014e3a042f182c3085e21a2161c5e307be12a448582c3015a0d5480e86ee85873a042cd840102421b1c31982af8c8217c443c42a182ae13b412f8371021107160ab81ab85f6097a0abc6150c3618744bc81570afe17842b185ff02b20f8a0abc1570bc2247416641578c2a055c36c81c50bba176439484a90fce0a820abc4a902ae18542ec85dd11f61ca44bc861b0c8a0f8c2a284a082af18542f085dd0bb21ca4254861b07c6055c33587e7055e1b042a28b610671055e0e2861b07d205440ab84d107c6144c4bc85e10e520c0c740824f03561ccc15485151116290c16584c083570f8c1f484d10bc21ca42ac859b066606ac09080fd05ba222c19484c11485071630d82c30bba176439484a907be0fa41788257038a0d1c1a686d906ca1854294c97904a50d9602b8cb312f209542f888f50495071616183e905e2095c7cc85dd0bb21ca425482bb06ca18540e2436585863e641f482bb05e20f7c02b85e10e5232cc4fe82af12f217c44a786108587056430d861512f2178439482fb04aa0d941f182f11d02054426f82c307da21445b082bb1f1225aa161c2f10d8a0b0c4d486ef11ea14a412588cd0bad17c62f88ede923b186c7cc48a58a2a26a2166c15301020b3238dc71b08d90d7e1af88a4865f0cec19789be923335f472f8b5d1bb115ce40887e10ae502e60a780b890f3092c43c87389107186c441490d811a1ed247bcd67051237322d9c745155d040e3f7810289fb16cc27e48f386c624ca240cfcb09011ece3d986d08923134424847df811e1f7a2e9c0250bc904861af812082fb174c0be487d83d621f2459c4a9004a22ca1e2c90d078908ce4a1823281af0bfc06b48938952224a3b0c1cf0ec113f6396896883db1c0c27e41dd83ba07b21ddc1e107751206854848085a707ac1694711807a1c42229c727126111461af88f687f71c3c48c4365804a24720e0c3610381042626f80a7085e10b4214897904b2097c22281e30ede05440ac82fb05ea1b341b28109101e0cb435d82e686cb10b421780a1034a0d940de81750a5e0ca451d410988a60fec22889b7106218fc19d81091ad1227e194888b147521be44582cb14751dbe255825e86cb0d94254880f11162ca419483fb0c06033c25a886e88bb17a42f5876e87f70fec22e88f290eb180c437c86f123d1b3677f86cc90df0ed4500445393162632228c45308ba114422943318662284219ac33b066a0cbc4f1486986be176c013872b09411c1e07a8bd5132e09d2053c0a70d7b26d412f422995a208a2308cb6101521e2413e43ed90ea26c2199c6e10dae1af430642e7937a28341998a30814f029c05442cb93ce2cd20d5c5d11fd632a40448cec81fb09e413b80fd1e59046619a8adf02322a7a0bec2491951029e656885b0596068401e8199004e156c82e8b8f17e61e247a5817d05ce06440cc803d014e020c3e583ed0c22041e2428069020e06aa242c97309090fb6663803d014e020c0cc81a110de0fb409e8ab10e0e1c42173cb6106be1cd444289eb04b10b2e4288cad03b62f240408985059611ac12f8f8d0e6a)) (q (ReplayFast.packedGroup 6 0x175c2768087130203cc5e4804d03d2009427283e30efa0db42bc84ba809b020402684e1097a04bc7bb80dd212e078474d88cf210e017c75385170111017e06e909703c23a6c276813900bd022684b81e9020a0aea02fc18d060501360448081010e260484b81e901ba13440f0804d1c52056c7aa892f0256074409884e307a208d4126823b021e017c0ab8271043e303a0abc1e1004a034c02d897f1e7a23f423b82c280bf3cac1168ea500bd043e0f0815b025238a44c08fe302ae07dc607822d0abe043a0fbc6df0c9a26a20abc1e102b604a4714802500b625fc0ab885b0ba9055e36f835c809b02040438981212e03742eb80f3009a0bd412683790cee0dbc1c8404d8102021c4c080dd212e175c0798145011207840fb83d102ae0134753851703c23a9c15d90971f8a087e36986dd135101360f080dd210e425c0f484ed06060b7c8318255124a021c7828f37009a1d9c1f64157a12e021c18988d1126e3cac75385570abe3a9479b88ef0ce600640ab41f78102021c4c080dd212e175c07984e481130f2c0444097a12e1a4c34f809706d50746097812b010e2fd43cb84c5026201341f68f2b1bfe1c9c27241a7812e09aa0c6c087130209341bc836f04d5055e18986db1e562e9c0c04131a12e021c33b8b530aae0f12082cfc50caa1b4c36e815681e7425c34d86ad118e025e18d85a0811302040438981212e07a406e8837007e405c2968ea50c7a15342a785830bae11a433b80f3126e0c6c18b8321049a231c15d8cd30606147c33883c0810303740f08025011215e4040803d027e25e4078852b00c63ccc27185bc810302240128105012e1abc0408eff008504164c284e30fe1025e012892f012e027627185c4810302240bb80810af203740f08025028a304c08286af0bae14ac26f83d1013a10bc2dd8eff022602ec0e88591026223bc45e889e812f07840128097013a24bc1bf855d0b7905de1eb8ec881770094089857b20423d9c02140898112063425580bb09be138c4bc8089179203740f0802504aa0cbc01e89651a2205da0c6c0bb011203740d3818d007a26d4228418d91363d540f08e2917920f8c1268b3d09be138c4bc80dd004a034c37483430dda1e6c1f2892f10b623bc2848eb30319069e05d84df09c602245e480dd004a095419782c9206e05de3668042817702ec0d3803d1a22022426880250956095422281d2817725e406e81a703c204fc295803d01e225d40bb8089056202ec2cb89b512f2009412a88e30b0a109c01440bb82ee069c4bc80dd12ea139405d8042834f05dc04484d103c238a4807864109820af20bbc9790112037426881e112ca38a40ad8f55201e04a43208597089625e433780ed8da21a5205dc1f701da079c27a85db0bc611fa044cbc902ee138c1f1808905e20bec2df408989a205440a2817709c6137c10f8bc907c6020443d80dd03c2009404484a504aa02ec3668efb05a22dfc21484f909f613fc0bf87af0a220ca4445871915f22a944ef8ed315c502ee12a80211792020429588e30f1e26c437e87050c021c04616847718760034782879f0a02060413985e3125902260a8814502ee138c26f821f1792020406e81e1004a0c0c12680890afe06dc36986e701760a8c2088429063e1404173818d055e290c5188a3f034e28f2157c8f712aa15b428d84c31a71063651d8a8914ae2a3c4e3818d151502261818379049a087c06e81e1004a2f2428983e31d020204044860510b623bc45e886e81130f8c740808911163dd4173882f0659087e5e483e3010221ec06e837103a20bc42df41d186be0dc41a983030dc61b6418884a682ef1344012817705e20bec12a886b03a505de0bb8151028a13440e882f505f2087c27241d182ee2f240a88081028a21ec06e84d103c2009415786a70602074434a42af82ee2f240a88081028a21ec06e8025060609340b382af0afe0a8c7ba82e70be10abe26881d30c0a0aba0bbcbc902a202040a2887b03c214ac1af817705fe0bc4272886b187613d41a380430db21bb425c87db0a021bda0bbc35f06e2051443d80dd0dda0d4c37186d902fe0c440bb83650606129e288878e86cb2dfc22286e30dd20dc40f081450a5605441708bc901ba134401284e10d360d94297866119a60ca4253893a8c0b10a47658ea48adb127c49341d182ce2f2404082e1101e222c45e879b0eba216c5fc842f08523b2c3778ea50e320742176c2ed14750f9626f856711520f9447785088663079c0308028865f0f8c0f08e2902b604ac12a8e8112250b2606e81e106a60d8416481e11c52056c2b6812b0ab23cdc435825485cf0b9c1978331137116fe1818e81008504c666981308983112c260452d9f8e405c2aa892e89830c9c0128255046a21ac0c7892f098e2562250cb3d1a1216fc29681ec884f079c1a3867b134d0b2609f8710818b0094069873f01890a862508a34843f25e443d82e101ba009412a8695059211144d8821f1eea27443588fbf084e0a8447b42c9860619c412a82e1004a1814164862504960ebc3c284c10189181612a802501a60b7c1218fe90e7e1812253c4a712be217234ac9dd15422b947c18aee8c0b0a5c42f41d193e22c7c59c81d0887715e434b86a90b9a10ec2c7825511922fda21dc60510110ece1d9827883a7270c5398a6d03a610ea08cc119154a) (ReplayFast.packedGroup 6 0x41c18082f904aa037481f86190f3627ca083c105004200fc0a28013013621ec0b787ef19a6041c17a824d06f21284272410793f60952082c03f01ef05141c440ed871200fa00dc84f20e6157400d40df89d202e412689fa8173095417a820a802700fc0f0801309c602e4062c03f03c205840ae879d01871e9c1af4013807e078400980b9823a020608d8043822e27940404013808600fc0f080d302c21f440ad8075013e1e7400981e70aaa07ac3d383a307ca0d2c12a4043807e0784021811d012f04f408d811701031c442b5847880872f2406e803f012a026c1f183e9028a175c30c816f066202047c6804281030f8c01f80dd07d205140cd88a703ba0ed42eb816f02ea243c23a861909a2027c170802501020bd40fc81b710b6049c1948339090a2462040cc15066602e463e829680eb00fc0f0832a80e3222c19488290b8e041a01fc97903c2009404b80c50186037c03a80790b82020421c8651018a030c0f080df00ea01c401f8235031e02040a6895b07ee10e40478097004a01e42e087a1099216aa040c0c5012e037c01f80c3046a063c01280790b82061c040875b03c223bc83f807500e240347b780ed12b603dc00f900d207e1e8410b824b044609f415c810e81db025c06f803f004a01e42e081e1201a3dbc06280c3046a063c37581410f0605ec42689430495037e01f80c503c2010404b80c301be03c401e813d125214ac031838081bf009404b80c503c200fc0208235031e05744ae87e4818b025c0f08025018a01d403c8fcb0b8203b409d825517ee037c4658043087103b604b80c5020a00fc0f0815f025e009403c807503863f2c2e08c0704aa2fdc4da875b030e23bc2e0907f117a03b43d082170f4a043e57789491085041604b80c5004a01e408240c5807e010404b80c50232009478181e1021d046601f802502c204165ff8254818b00fc0208097007e078406281050afa0d7c010811902ba037442c411992ba4272082c03f07c2025c2c9825506020e0206bc84d0495031617d8254812f038c01f8041018a0bec17f8105138629bc82b8ce7012d03160628105007e078408c82f50602043c06b411983c2043c0628021020a0b8401f81e1004a05744ae83b8818b0dc40f083530d8e043c01f81e1020a0b84012907302ba3c7c096830304aa2274393895d070e40fc062410f81ba2592082c03f17920fa2062c4c7018902060978081198503b62e086910af61a7474186d481af41cc0ae8a35166e04a4265835b06d1033620083c6818b248c67e40b9982a0b3204bcf8114b90136048863304d500fe01f80df0099017e2ae85550b79013602f804d09c200fc03c807500e200944bc8889110e082404b86a30d2e1d6c05c824d0876250c3d240b9807e017c4bc80b909ea0ec204bc03f12f2013402f888900ea01c4104814f02b2025c320872f00f2078401285970cb61acc0768e57141a423411786c88173053c0ac84d101721b4408c405f807e037c01f8979009a01e4012889d00be2fdc0628697030e1e4446440c5809a017c0f0803f12f2050c126872f09c2134403c889d086e14bc062807500e208240a78159004a39a4320848b0b2e196c35985a501da19642a58acb1616277c5718b090e4217bc7b1405f83c200fc4bc804d09c2050c03c889d00ea01c41048887029e05640128255012e41fc35186970eb640fc066818701ae1b4419a8947106a3e1c334805e819b24444644097807e01e444e807500e2082404b40c5807e25e4443804d09c2050c03a807103c2082421b852f019a0312076c5970b4a0ae2066c03f00ea01e40ac804d1cd2053c320889b0e5e2fdc2d18079004a165c22985471cae423437683290bf621742638918818b00fc03a80710412168c04bc03f12f2221c026814f02b201e404b8ff1029e0564268864101d9025e393897903c20ec4488865105720bcc2d2404d807e01e40ac814309ca013404b8a14809b037c83c81e700e210dc026820f1d0215642ce8081099d013683c81e700f20784767804d096a0eec4124097807e01e444e803f012e037c4bc888702b201e4308814f028601d403881e104120334062807903c209342e18167136a1e6c1738a3511b2130c3b28a74819b314401f40c58dd23cea04bc03f01be056403c861100ea01c4268802504aa08d40c78209011229bc04b8b1f1f0627c204bc4d1056d02264a2886a8103078421b82e880bf13c451d404d90363b3a01fc4d103c2009406e8081212e00fc1468965009a137c11380cd03a501360f080dd0102425c01f8965117603c44ba8151010e2604113804d012e301c28b82b5212e2694335404d807e04fc040909701ba07841468965044e334c45d8151044e021c4c090971f1a233c18b873d056a193410f403f8102425c06e84d103c2013401f84e1025e137c74d8f7702ce017c17d82a10be1017e0438981018900fe0268081010e07a4012805f0f9a00fc044824d0cee0414271844a820b1df41f184e4811302040438981009a134404484e3018903ce33b88af0abe22f2044c05f0102021c0f487cd007e013427283e3125e00944c2405f8102021c4c0909701ba175c079805f05ea09340c688db0ced017e0408087130201340f080dd212e175c0798bc9119e017c7538517004a13941f181131186254436e81a680bf0784040909701ba)))) (q (q (q (ReplayFast.packedGroup 6 0x104c6f083671bad002e6ed80ff1b2a352c01581351a16004c83f8dd30aee12646a28ddf07ba05640058dc50572375414984650b1a013c4c78771170e113c405413581fe36540248135082204e480a8dd2827304d409c842b1bc104e66a5802b092a05dc6ef41358056352c09a8dd70272374c2be90a507460f5c00780111bbe12542418de10fd6377209ccd4b1a8a127c6f084f716fd04d607f8d950092376c09a8dd30826405209ac0ff1b2a01246a58ddb04c637547da88a30fa500ae01581351a1604e46e983cd1d9104e607f84af1b2904d6015801307aa044e01b8dec8057186c6ea81131ba6375483f8d0b1bb603fc6ca804f1a9600ac3a08e9f1f6a0eb46eb843108423052089cd4b006203fc6ca8577072e1f243bc84651b8a00c42bb83970f7e1e545dd8b7b046a0d7c4454103806e30fc6e28e7708de2fac0818d4a81ff03fc6f185950226090c0f38c3f026a027e30d8579013e0e0209ac1391a1603fc6f18f6f0026165430d838104be1a3c09a413981fe378c2ca8113048630fc032804107021a3c2f640ff822608ec6d581391a1603fc0ad80411b8a052c6a582b90526059c0098f55030612c46ed824f1131052e61f819f0257052c095415b9b9e0ad473b8231141903fe09c8113047636ac1218c3f01fe08c46e786ed1bc2056c6ea80610fb623220adcddb0b460e9481f8c3b1bae10542198a6d1d1e29da07fc1391a1603fc0ab8dd481ff04e46858113047636ac11a8acd0ee23a7410e8dd7142a167c4d58c3f10262dfc2148dd30126285c6ed887b083213e46f040a380aa079c01b80e3029a05040a9888d014603fc07441398226090461f81071b8a00dc09c8e770526056c6a541398226041c01b8241187e04e415a82b902b7038c5f583f68273044c11d8dab1b8a00dc2d18241187e28341188dcf01c62fac4438ddf0d6e04e20abc57100960252093c66711d1044e09381131bc6004c0ab8d4b1116056c0c181671a1641dc12a825905ea07920b3c0310ae21f541ff85b30eed056e09381571116004c0898de3187e02a420881671a161f543bb87c71076056a0b3c0131f92413483b859d111a3f4a0abc013024e373c089815701523d642088dab0462051c0add0411ba5055e098803d1bc6079c61f81db0322047439b837d0052020c29588bb0f9604f46ef86b70f66371409cc689148504c6009811712cd049e1af8dc50226378c0938d0b0ae230fc59e8255008237541b9804b16b6352c0cf812b802623aa093cfc920ee0d7c2a6812d06b104660098258822b0bdc12a41138b2a082c1c0868f026a0952087d07f1ba5041e0838013021e378c30d8dba821f05346a581591bbe041c0098c3f07e204146e9888b0435041e0098093007630fc0a08153085a2212048c091110d041601b8beb1d8a1ef423e41038eda020c1fb40cd84a6033207bc11106d6409c34340ed822e2dc2070c73904b1037e1188a14816f02dc1d740db8aea0a5485681f281af0ddc07440c5837a05cc06b40c393de22f2060c7290af61b4c2ec86131122271205fc5ff073502ee30380b98026097a055c72118b9027e2318894813b09541af8734813715d40f7409791ae357a04ac02d1e61022e08d811703d200a43f789a2810304fc08d811703b607a40408017011605c43314081845a08ac063861880f7174435540798e2a1f0a03acbe913ea0842031c2ef00c501c6008801900f5018e49582ba80bf014406840438e6e1f6a01fc79b117a05cc36580f30645006e2c58200802725e401f81e10136004c08e80428027018c01f80950136004c03880210ffd004e031801b007e025404d8013004a017c43b4071807e065403880db110d01c601f80630026006c04a809b004a017c3e640638036004c01f81e1004a3c0c0318071029a045c4f2856b0e220084040407180c600fc04a809b03c201d401080e1109d018e009801b004a304a00dc013007e009403c801b00c600840cf809d02c1018e00d8079007e025404f809b03c220cc12387cd01560304388401b80f200fc04a809b03c2018c03a80210036213c040870c80c701e401f8095013e026c00981e1004a05dc1e884e309be05440a285c502261df408280dd10f6186447788a7053e05bc0ba87ef109a018c08a8cd3017602e415d824d040601c2040c03f017e03043b58fcc80cf044c810401b8f3a00fa009c0e3007e004c033811d01be00fc033811d00260784012809b013e0254040801b09a20bec17086b08103078403382fb007e0474009809f012a026c17080750042213c2688255207e0094263895680eb030c01f4067802600fc0f080c500ce020401f8f4102c201d42ae84be80cf00fc0f08097018a004c01f81e10136027c04a801b028a03b401080f70d4e139406e887b097a1fdc30c816f02ea018463e851f049a019a07bc0ed00420784009803f0136031404a801b028a037443d8619114e05bc0ba87ef01ee138418082f908ea09543cd808906a903de01f809b012a078400d809f1f8e13940818a6e80cf13941df806681db0784009803f0136031404a80f700350316009803f03c2026c062804301bf227403a40c5807e025404f809b018a045c4f285ad0ad605441d3802113f103160628013007e07840a281070d4e1394076802101ba1fdc06f8cd2820f051426882e1002600fc0f08025020a) (ReplayFast.packedGroup 6 0x9fc36882811d42002c5e48d7500e61bb46c78097085235e404f8fbd061e34ec20d8b131b11027e5e48d751f1a3b6469d841b1b11025e42d8b61155602a2035cbc91aea104420984191af2363c4bb80a8809333fc0248d9100d60e4c69d801300e62f24170825f0126037c04b404980e62f246ba8d810aee2f2c04f8d330fca0124208884501a6024c43940738c3636440398cff0c0e00b403583931a76044c08a815d97920f8a08ac61b1b2201cc67f806b0c2a0094254859f11e63a02089cd8107e228546ba82311ad21bb46c78419111e29ac2c48429104a35da039c11300ae35dc03981148227001c0898d7702ce0452089c007004a044c0ae81f51ae90576303815d1b22258c0bb8d32822705ec0898d7482f710441ce4113804a0e3c08a81131aed04566ba803502ba364401286070b12223c208800710c1027e30d809f1dfe165408a409f8486165411a818f1796027a08ac115041505060098d2708222c443df8ea11d3e00dc2148d79028237b46bb417780c2001c3ab416780761d520a9c5ed039a01020a0c4331f6a22fc6998d3b1d8a2e4a039c3a1000f001c6ba83d91b16004c0ae8d9100e6357c35b86891312362c6c0853108b2363c2158a7e80e7001c6ba8d81079e004c07f8073028205dc699414182ce206474f80071aea0f3c6bb8d811f6a0eb46bc8431084501ce0b388190f2a001c6ba83cf1aee095411a8073177634ca039c14102a601cc0038d7504aa00ec00984a91796090407487ef105505de12782f520ed059e0ae8d91000e35d41e78d771b02004c2b88176800f004c0ae8d910ae2059c1e98d811aee001c0bbcc4b0c0e03fa003c16707a635dc6c0801302ba364440c881d1d3e1f1c0038d79006e41720b3c15d1b220e3c00980931b16059c40e881f0f8e1de4588877b030a104424881a30da1059e0ae8d91071e004c0498d5f0d6e362c344806d105a360209cc13904a905760ae80130af2186c462825882bb41fc6ba8577006a36045d78d77187635e42098433072a1efc74f8ea11f6a22fc699904f1a75056e01b905a80d734cc6c0806b179235d2035c02d0ae2012431d80490b1601ac0ff82350ae210646c790010dda34ec6b482310a821d0c3b9845b19b901ae0248571005a1dfc3ca87450f8e2064035882108b60e0a0a8c2810015041e2bc893d13da16e203ac1fb00e903de76782d3168103867c582d881a31bec381870b01ed03260d0902a81332f24049408b80be0eac4b786fd01c1017e12f82550bf2092a02cc5430a7e0cf2011c1db002612a40d28f1f010a05bc01b89f6803b076c009836102e6007402c805f0046057430c815f04ca0c0434c80b9095216dc0d885f70bf23b14068402380be007402c80130952008c0b082c700b20074011808b02c1008e00e810700be01640e1809903b640340b9801302823dbc26487a101920c9412580230f55032600e80990282132406483410f42017c00984a904be089427e40c9802612a4064902e820f026402c834505fe0af204cc05f00b200740b9836103b6004c25486a502be058404c803711da2e3c76b86cf08f9026602f805903b60074352815f201a070c47e846a80bf00740ed8059201a02640af81610d6e3c8c0e1805f002612a4064c03711da2e3a02fc1731dae017a04cc1db00b2004c00e900d05fe05cc1a4846b04ba069413c852716c1022e18080b880b3045c08d8059060204f44ec861880b31e240ed836102e6007408b811b010e004c25482690fb100760b98361002612a400e8151022e047408d88bb018e032423587270f1207040458059180e0eca040c39b026d007600e81070102056c0b983490a4a1e24772809882b71384271817306c2076c39386c7070d041e0ed8356813311040be84428103004c0b98361095202042eb834917ee070412f40818692070c00e817306c2076c00981a5033a041c01b87d10d8e1e2412488c6803b004c25481db003a23b414d405f91fa0c9200ec01300be033c01180130102017c067801d04b5020602f872d003a033c378405f810205cc1b081db0a4e069405080990682056c0b384e306c2004c0bb87d104ca0c1c02f41778e5a1384271801309521a6c12a80cb0bf209041e185df0371059e27180130d5e04143e8415b8026076c04081730a4e06941a0825e8103046c0b983611176045c0638013095203240cf811d027e076c314837d00b2301c3838bd50abe020200ec3010039052e0dd81bf1195030e15480c28057173c015413983ca096209ac6211631043615e80130219043e0e18121110a00dc7e6410790a2065c05441039172102207fc9cf04b1001624a81890009013e2ba802d0f59002e0058de301fe36542c5804f1a16012400985710926025465087410e8e1e5440f904b1f3a169c2d482350c0e0b94800825b1b8a36ac1b882311b9d013e02780351792374a027c0371bb6002c6f180130ae2041c82e8dd71792374c1fc841317a6040a015c58108421792005c0130016043c6ea400b8016374c2be804f1a16376c01680ff1b2a30743a08e9f1f6a39b46eb400b809e342c07f8d95009200ac005410f81fe36540278d0b0092002c0878dd3005715dc0159006821f002c2be83cd1d21013e087800b002600ac58887bf0f2a00e407f8d95009e37545dd82350c360962027c01307aa37b2015cddb0832)) (q (ReplayFast.packedGroup 6 0x49c368826d000601b41228d3680db1bb46ad822907d6001c03f85c9017a35445e4806d1a9e16d422281c507b61efc22a8ea112c61fcc20d8d2d1ab223746ab40bd861a10cc2b087ce80db172403f86ed1ab608a400385751792353c2da81c507b628ac3df87c108aa3a8474989630b4e01b485b85870cfa13ac05e400387d61b441368003086211144388d3700fe17241ed82399792353a001c127005a000c6a886d104521b441368239048b0c3c7c642398da21bb46ad85a3024e34dc5e48d4f0b6a07144b087bf1a5a3a847f48f8b08360fa425b8d56845310543768d5a824f049c14e40e19d9e0f242cd80e0810b02142ad41eb8e521b146988085022105a60b4821509dd06de3f185d90bba15640db87f88107078c09783011df20b8c26e40398072038c3b68beb010607aa10bc1e3025a11ea0c7c013095204bc7798f2102be015c762880c82fb1bf43858201126904fe12e84e4824f0a4c0be411f810e4132076c13703f63bc2060c1db1f261f2c47e408b8da61b740428111040615fc66286e90042004c0ed80df0232090c301813f047e091421680a111da18ac316819701da022c049899f052e28d2045c01301150216060808501bf004c35e40c18c4e15fc0938656810b189c38586e9004215fc2ec811f11f61ba401080c10bb21784012857f0da61b9c0938bc9010a17fc0c78b3701bd063e0108bf3135a08e40da87b481bf009406f8e151fbe063a042cbc909ca02141f1418f8bfe0aca093c64f0da61ba401081270bb21f84101412780261b4c0938217132104fe11a818f0eb104ee09e813b027e01020b8c13d02e103361a882bc80bf22ac124400d8c2a0094006805f207e0274054405f8bba009425485cf0db214a4376840b08e6007c129404b873e04da006c5dd004a12a42e7822f0fc21b6429482610dd21bb4740820904c627f4239843f0c3603345688229081a208c02f835f001e3df41a6800d1c02411c1e9826b0352012c17640cd8dda1b642ee80250952173c11787e10a520984131850508e641ac04482091d020d7c0068057217201dc0bc400d804a12a4020813707960e7c00680cc84e704f40a48196836f1b4c0db42718186222a075c29301d61224847426f8b9e417421485d2838f1b4c0e3418d8d46035e36e86d301ad014e2bf86dd0bb608242b4405180a601440c6419f833e04aa0e0c8551e7d02462a18e94811b023404841298e0604a416d40038866000a025c26d108e34042a5400393a6012c001406780ce185c0338729038109b613680070512002a136c28b10ad02167708083010a088a06bc97901ad06de4bc81b681a325e4068410792f2041a135c97910d902464bc809084d325e432f410f92f2043a066c979019903064bc80c0814725e405140c392f2030a01fc979007d09964bc863084c725e4452426192f2245a07dc97901f509764bc89ba84b725e416e411f92f2047a08ac9790229061e4bc818684a725e4490416392f2058a089c979022509264bc8816848f25e43d7423392f209b2117c979119108ae4bc894e844f25e41c3422592f2246a111c979110d087e4bc88e6843725e4483421792f2234a108c9791129083e4bc8736841725e443d404792f2011a000c979000108264bc8400840725e4322420192f217320ffc9790c1907e64bc85ec83ef25e42eb41f592f214520f9c979091907be4bc847c83d725e41fb41e592f20c2a0f0c9790551071e4bc81c6835f25e40d740f192f203c2088c979022103a64bc80e883bb090c23841d392f223c20e8c979120905ee2a2817a837f015c3ab4183893e06fa0bec295000d049e00984a90c9e192c3ac811880930be4333817d11d2193c7c3862d002612a4024838b180e2b142708bf50306049c5fb825482fb25e400984a900920e2c60386670b2a0744130817c83a3049c5fb80b8824f25e40248667002612a437488c90716250c17c8126809325e46038f8705f2199c0e881e317ee2d0c15382a50cb61204127804883a3301c0e8820504a907460e88f870172301c0e987130e5a004c254826f0ca617cc16941d392f2199c17c80b90e5a3e1c47c826f002612a464986b30b9a16ba0e8cf87054e199c17c801304be186c226415392f2054a0e6c97903b621fa00ac12d002904164bc81048397125c24c80068387019402041c192f20e320dfc49d000d06f60ca88928297186c2bc80ff8026369407f405d92f208ec18a825506e60dd40a5805c826b1dd440a8134837718fc32e868c837318ac84441b78afe220c2f9836a836712dc5fe41b189ae14da0d3c0131335068e4bc80cf0bad06860098092833b2b448598f2a8337004c054419792f21c420a5c1bd029504ae4bc812a80871c3c021416783c61332090c979024104a63848166822b06cc08a40ed825203b20cac5d11f2506360cc89790e19061e2bd81ca83070d8c372417d8af208ca0bdc1e713d105de13f829882cf18d418c414192f2228208fc7290ac504560e1811e822715ec4f040df881a243420340d78c36276a069c0132045027e04f861b0026266204fc61b12f21f92047c9791f2608ec5c989af04aa023c16780d680e715c42bb8e3080d700dc071905c80930d3437186d906a20d1c12f89110bda276a003cbc91aea01cc6c08049000e0502024cbc91aea36040248d5f002601ac5888b870f7e) (ReplayFast.packedGroup 6 0x1fd43ee874f083e107406a8f290ade00bc1f981ad016220641c284f280a3014454c80a181ba1cd2028c013069e149c39a872b0c0e077c12c80510195021611f822d0d860442028c2590a4e021445a80a103221fbc0288243040e04442f180ac819722d40d281af019605c203dc73514d207643928a2301e2004c4c4825f01b214ec3fd880714b61d3c3c485e115a201ec8098a8681b31cd4009825f131203c454b8a690e4a1344020806501fa178406c8a7e81fb143454740f180261cd412a8a6903b2262412f85f903d60c9c3c38fa91fb61ee407084d10ea229fc020840300ca3b7454340e18a322a3a06ec2e1004a26242f08a7f01ba29a40c58a8e81bb00944c485e114fe11640eb81df049e0dc45118a2d01663fbc3a5874f0f16201c4d68a970a1e14e43798237042608543c48a5a81a7093c51640cd8a362a3a05ec09720e2010203ec6150c3622c4101405184be1cac1a7808b0ab6009c7a688ad00fa092a014c037023e103c02880288147193c2b9403b80762532036c5cf00da1792049c1111e46044c35a40878a663f7c4cd407f8956408a014c0211eb2021c0c8819910fa00a4457823d01e1011e00987ba803704d43a4400982ca1e541608ea90012006a00cc01303ce1cac12c82430032015402385db0bc6074405180ac808f00646568f4705ea264a00cc72b00fe00642a785db0402024c3ed90bd008d024e03f80190bb6264a03fc0a304b1006600c85e50b02264c023c09312fa29cc015cb4f14d9006612c82430476079c39585e3008e05ec1088569015a16ec0f081d1002e0064015837106ee1bbc7ba807f041d00ae3958259048607d402380410e6a01a435d86ef06e6058c5d3802b07c604fa023c1f3008d028e2cc859d0e5607ec36380e50aae09942ca8559040a08ec120824d017a03340bb89b501fa1e4c05189091155028e521810901461a12066c9b501fa20c473b814d111502f62cc859d0aae0994072824d0b2a167c05e899f07ce138c08440bd936a16642ce80e50e5607ec363855704ca15640bb824d147225ec5a78a4080ff148c293818080fb08047c982691dbe08fc4a980e880d31bb425580d2802b009481580150bb2177437680210dae080c47d86e10c2a149412d873509a21b9c012850b17920324368848f019a225a00ac5d90bba1bb401086d7040623ec373807d036e1784012801501921b44086806880fb186c37086d703ca3ccc37086d703ca15e437680210dce01f43d0850708c217440208f470026097c12c83a91e7501f627186e10dae079430d8940802b00545e48dee802b00541c780130386343c208815b0a91005600980dd1c0a37e40e18d0f00fa2c443df8ea1006e09bc05e8df701fe36bc00a86070c1241446fc80dd16221efc75088bf086637d421a8e050b9242dc03f87c11d261e5474e80130386343c03e821d044208c435f8de701c2365c17e858b170e0b140fe40e180ae07742cf8e8104be03841ba82d2802b070c687807d006e09bc6fb8df901ba2c443df8ea101fe36bc45f84331bea015c70280bd002612a44b18d970b3e3e2c1fe8b3d1d0204bc0a580150bb602a207fc0871f1a070c6878013037903766fc81c31a1e01f430d80fe817b37dc2188445117e02f2060c4291dc502f68008dae814f09fc13886d0812f0f2c7e3405d8da61b740f9805280770a540a840358dce1bb4053403389c23ce2001cd550472000c22b80331aba00d467b856f17ce000c30380331aba00ec58887bf0f2a017469b82311a9a2e1c1c786e90dda09fc1368127012d017601a8cf720020e4c11a8f9d1a5900ce2bc803519ee000c303838f007602f46a682311a6e021c4c08013173e065402e4003800634dc0198411082610640cd8d5309b6356a019c035071e000c69b8393026e34b400981950ba2021c4c080331aba24d402ec4291d4a1eea001c38f007608c46a680350dda33dc6ad80bd0832357458887bf0f8a1f045c387fd0fd21ba40c1800304da354c0938c3b16fe10c4273845f20de148201dc147071e104c20c8d531ab6173c3768b730dce123c36882ac806700cc65b4035807600d402e8d2d0af21e6430d8da51a9e2e7c7718d511a6e354c3eb8d54806b01746968411007615e4009907f0c3636946a782591aa215dc01a8235072a1efc3ca8bba80bb017469b803700d635546a980dd018201fc2e48d5108660f6c8558d4e81cb1b4c36e811080bb004c02e823b027103762bc803b80763552060c20d1d02167c00981e7037e0f4c10b88f304bd00ee6ae80c11a6e00ec6a7803501ba2c440a387bf04623a846a680e3006e41743768d531ab622fc21884331aa203941e985311ab1052e46a82d681cb3fa4696899d196d030601d8d4f002617446aa80dd01ca35345c3827f0da20a1c69e80371f1a3ac40b980c081cb35540a5805d1a5a00ec6a78d5501ba06544678b110f823a4c6ae82fd02fa088c6ac403b8b0200ec1d083d9074635646aa842b01c905f634080070dce03962988d5a81bb104c0358d52817b186c6a780bd08223b8c3768d53082e356a05ecd4f005e15dc1ca87bf017a34dc30d86e9170e09fc13686ed024e05f442d8097045e2fbc06e80e504160b5445e41279ab63a846a784291aa642dc20d84e71626355a05ec61b0dd2353c2bc8b9f08223e345c3830f04d901b630e800c8007))) (q (q (ReplayFast.packedGroup 6 0x12cc2858cfc8087186c30a803704aa17642ee80130952010c12b807d0fc20c0a021c24100861f2c0fb8467060500fe2f08001007e00dc17080131e3e05bc0b981751046134404387290116185403d8547055501ee1a882f1057608ac13e4001807e00dc12a861d0c2a17742ec817b018a00040d1807a8003076c0008225043e1b5c051407b83b63f3405890bb2122111c1fd822703fe1b647a6403f8292004c03d803e806f00dc03d81e3002600fe09e8140806f012c17d8081049e0dc417a81e3002600dc2f080a900a200fc0554037806e078c0a280130bc20fd201bc03705ea004404083710e620bec01e80a10c2a05b405380ab911628d2053c61505f60c0400984a909d208ca050c03d049e0bd4008808106e20bec18081e309ca2cdc78f8fcd01e60b2c1b48a34811b1e6400987f10342266201ac035020d020e009808313920fbc05c8a8d011a2a542868013130e075c5fb802f107e13644028839095626d417082f5148206ec527408d8026020c4e481db00f605d429283ef0349020e5468013130e073c0418a91014e00bc26a808d14b2146c41f88030ebe04940508a40811b029c0178a8d01be290431f8083152213540098987039e02ac28d8c2b011a299c1728291149d029e0418a91151a134c05380bb14820cfc05b8a668177029c54680831522134c28d903d0175029e54680831522134c28d8013130e073c52c80a7148233bc2e5875f152a200c29a87b11f821eea053ca59151a020c54884d3014326d46cf8a668107004c4c381cf151a146c0508a410106029c01780ab107e18fc61588051006299c41c875f0e56078c6778a5906860a441bd8a4f05c22f72053c013130e073c546851b0106028452084e10cca032c0f180a681972a3428d80bb94ce0cdc7af4083825e2a34009898711661364539802f1df2020c09987270cca0c7454287bb14ce04441d280b50e4a179c21e40a1951a02ec26c802f05fe028205dc9b514ce2a3405bcf83144102ce2a7855f0b9e240203cc0791c5502c603d90b4809302c4271804100923dbc2db80b30f42092c471893900722fda059c5b1095220442fe81868163138c4b884a90d721adc44086e909c601045fb85d9180102be1288276814f0c740418301031d028639386510dfd018e03183de8017002c1364099882202a2005c2950015018e00183e280b7026403d809900b60d3c0ef850b034a05bc456873501421cac0458027014e018c75d405b81321464287805b1515028e03d902480b7004c4c18459136605d43628a630e4a097c12a87290bf207ac088832700b63f9c05781db01d102860ef817500f6069204cc41112d9023e3c881f8804701ec0098f4d004621443ab90b4811b135c82c8f6b03610216042824a81131a14017407b8276045c08d81db00f6064c07480c701390206009809880f704ec009807b0956020408c85e10241020608e81170236031c139407b84aa046c09d811d022e076c063819680cb1c9c0514009850a002202fc5d1011d01460098050809b159c026405b8c5e045202ac013095101460da810e809b15440f8401581c60412003c44910e9000e0a7804d07a60204001807b04aa1a2c30383dd00260f640ac806509a2015427184df005e022400380150b69001e003871708ee0ae402d40078a26122c69786830b1601440034055809a020403d80030c2a056402a861d07ba017c017825504820f4c345801309520f6403284d102aa050c03b84df0446074c0e68179011217d419440899306298c540871f19d10136001804d00e3004c256404d8006095404080250c2a05540268ec500e200dc82681ef127e1ce2026c081004a000c12a8241044618540ac80550c3a01ec02f8ec517260554038808909ca0234222903f10d60ef42e78f0d01ee177c026408d9fd202dc09f81ed0435022607d84e4810302e4001c15900f6004c0a7808107a60f641ee808904b208d481f8003011a1eec3648da31cc2391471981c90309023604083d30026022412c903f0031000e04083d30026022412c903f09c60f741ec814f00f601942688003005e02ac3dd848709462a0467489828007000c01787bb0d0635fa044c0810bc201dc009814302aa0fd2040c0810c36004c25481b7010218542558375002612a427285dd0bb21b6429440818956050c0aa814f002601ec4da83750686096451a86c919f240fc067860301123c3409481108017001c005828304d901ee0ac86e9009601b6009876e8097178402540519fe611ba025c08b0335003e2ee800f161a01b42e785dd001e10343628b0d1dbe0144040400f801e0234025406d9362177403684ab04a901460bf8223019e32a40368322805f288c01789cb019a014454c802f1396004c4c4882d00f63eba028c025131200bc4e58a230bc229fc22c851d107a29a402880a1152e00944c485e114fe1164511802f1396147441e8a690ec61e343d489b5049e28b4059816914b60d0c1488552814300944c485e114fe1164511802f1396147441e8a6902d602843b080b301a5028601789cb004a26242f08a7f08b2288c28e807b907a29a4028c33b136a290a017c02f153200944c4805108b2178453f4051805e2a6406e807a805f02ec009805114fe028454c8457069e077c4c489ad03ae038454b8d05164e3c9430586f50bd617a44008803100e) (ReplayFast.packedGroup 6 0x2a006c57f0019001e2bf800700060094123400b9792002c208802c80170014000803b170d001e00580070af2000c0008119017200545fb86490025005600180b9000219b2005c007000617040038015001e000400d4007802e0004020806b001e0004003800300e211144178e770072002a003c0070032394c13a8003000200b405c80690d75006601780f901ea000c000815f004e0582003c02f003a00b400180011d8e04b40f1815f00ee03d408c8007018e00640b3402f8002010400ac015004100b6000819b0e6a0072010c0030041004e00980488057004c820402980aa014a012c05501a1008e02a80ac803b004c001825e802f000c08c400f80060004374806c801b00740068a6b013e17fa006c18d002e29aa001c00f001a186c2f080230006048c05f40038c36000c0118062802f2f24031400f8c36000c011815c801b186c00180230b02018a001c5e10006069c0118615088e01442f080030046069c2fb8025010e040c0008729001e008c81f8025095202cc2fb85dd0d8a1f9c03a40038bc2008c00185f7088e06d481f8fdf00021ca40068f3b04a9000e02580030c36005a001c0031792186c000804109a2008c1f1802500fa178453680b5004a12a40008a6b00b600a452e81b7005e1c7c1cc4029849e099a011c023004a12a400085dd0bc21ca42ec8097005217dc015813700c215140e8402b8006008a014c0230bc2025c0008029000604da014c0230bba23842a282028047000401485e1005618544ea802d0082015c1e4859b03fe008a016c6150bc200940219049171100ae015802509520edc30a8232805700040df80408053000402080570e521b6410486e90dda1ccc01285e1017a00342ec85dd095218540bd823303ea01341e481a907da29e404e8098803b1ba400e402783c63002010c01300021dba00ec013000201fa00dc7a10992054a00bc00100f50026098856a800b006c71880011bd600243448e2d0006006c0008009090e00146dc85d10026005c41381370dd21dba00bc01d000237ac00d80051b72008401387710f2a005c11a823b0055005e00980010f6e095412c80170e6203b2004c009005d009e00d8e31000237ac0028db9002601cc23287d51ad600a468c4021800a36e414782811c1a0c3c6e8401d8012006c00080210e0a1c0c07240098036000428180051b7240040028db90ba207a400480651c6500260028db91f1a00146dc823b000237ac14a86391b3a19d400d8e31000a36e400980730e4e00246e8830f0dde0074815401b80ce00146dc80010026174430d85790bca01a47c686bb04bd00160028e0d0036009c1c080051c1a006c30d80270002084c009805f1281009e2c8858f045d006e0008deb1c62009c33a802d1c660a5401a8d6b08de1dd43d18037006600046f580351ad6009c33a8073005a38cc14a801b1c5600c45948dd10c46036a01bc2bf05d500ce0168001006a0ae46f580270cea01cc71982951ad6006c71581010d6e18dc0194035800200b401386b7000a067c706402d800a1ba47064027800a383437480010043121c0174005800237ac118828f000a38cc2ba80211c62121c3c0809b01221dca010c0051c6600046f5828f04620c9c109861b0af200dc0108a431ece0ad404d862100f100860028327000237ac1478021006e00b4013861b04262fdc3f6868f11c500b630d8e33000237ac00980690dc21b5c04680351a3200b402780db0eea187c3108815011e38ac32181c1007d00de11880051c6615d40008deb0c3614f43b88e9d191a288401b80c11c4900de78e821d061217bc04040058da608c40008deb051e019c0418037064e38c43c08d190dce38bc3bb8f170afe084c0ab8e23000a35ac01e81b904de04ac077902f192500de68c802d000237ac71887810ee63a4c3bb87450ee201cc71683e90d1201647fd88c1012a01bc052845d008a00da002c02d00ce01cc14780eb03120014715810b1c5a039c0d940838462038c0008deb051e019c71887810ee23a740358e25192e374478e8305192635ac04589b92056062471740818cf219fc341860e8013188c004821880fb0f8c4be407b8d6e0222038c6b70d0a00ec521403f9af600fc719849b1ad5019e033857b10ca071c06b406780e201ec4da806680f700040c685b10b6e1a74348801304b2012411f809280bf012408c405d80260fba021c001008100fe0e58d7a805738c46ce8f9d1a310006015805f0002004c12c825f05ea21ac00c402b802600ac01f808b015100fe000802b00ba004c12f837106ee0de4041825910b6010c03d80130002097c1b8803f02ee032435d407b946e25ec02d8b4f0e9a28e42f38445019e26c4061819c80bb004c000825f06e2020c01f880f04b2010c51b897b00b63c2c5a78803148a28e2021c013000206aa015c07b00860004041801312fa096481f802a808701ec00080130952097c1bc837104b201743018445019e010a02ec00101060e94009897d00ba29b203dc42d03410176390846c800302042f08863000100fe040805d0bc200fa02ec013133e3ec4009803f08420684254899f04b2097c22280cf207e180c1bc8371008710942e784050bc601740bd855b0d76021201fc647004a349a01bc1d50e461d4a000c5e1002602a400085e1007e076c01b82e10116095481f81a70086)) (q (ReplayFast.packedGroup 2 0x40fc0bd89b0800b001400180de800b000c023800700060174004802d082200ac5c380048013001c374800100121b22003c02d0002001c005800300d2178c2ad800d0d82008c36380af04f6004400f8565040a0462006c00700061bbc39580b8800f002c31686d3001e001c208800c801f00a4003400b801e) (ReplayFast.packedGroup 0 0x180b900420014374802d0dc6178c2ed800100d2000c35d8f8d0232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28479 : (runProg 6 (evenMask 217) (s28479,get4 s28479 0) p28479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h48 h70 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5172 u106 106),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1897,Z6298,Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z7677,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z218 u6 6),Z4170,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u18 Z1290 18),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2139,Z6530,Z2139,Z2139⟩,Z3085⟩,⟨⟨(R u65 Z452 65),Z4452,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1439 76),Z5560,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,Z6769,Z2342,Z2342⟩,(R u127 Z3252 127)⟩,⟨⟨Z669,(R (R Z4776 u20 20) u84 84),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6004 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7157 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u17 17),(R (R (R Z5205 u20 20) u84 84) u86 86),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u118 Z1956 118),Z6406,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2920 49),Z7729,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4218 u20 20) u84 84),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1317,(R (R Z5330 u36 36) u86 86),Z1317,Z1317⟩,⟨Z2155,Z6560,Z2155,Z2155⟩,Z3110⟩,⟨⟨(R Z510 u106 106),Z4508,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1496,(R (R Z5710 u36 36) u106 106),Z1496,Z1496⟩,⟨(R Z2373 u62 62),Z6847,(R Z2373 u62 62),(R Z2373 u62 62)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u70 Z715 70),Z4868,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1762 u106 106),Z6120,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,Z7361,Z2645,Z2645⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1161 88),(R (R Z5232 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z6448,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2987 u62 62),Z7765,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4275 u36 36) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R (R Z5379 u36 36) u86 86),Z1343,Z1343⟩,⟨Z2230,Z6612,Z2230,Z2230⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨(R u76 Z599 76),(R (R Z4562 u36 36) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1529,(R Z5777 u36 36),Z1529,Z1529⟩,⟨(R u49 Z2514 49),Z7097,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨(R u79 Z750 79),(R (R Z5062 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,Z6152,Z1812,Z1812⟩,⟨(R Z2698 u84 84),(R Z7571 u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4024 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R (R Z5260 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2083,Z6490,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z7831 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4344 u106 106),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1394,(R Z5522 u36 36),Z1394,Z1394⟩,⟨(R u76 Z2278 76),Z6670,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 (R u118 Z3217 118) 126)⟩,⟨⟨(R u76 Z615 76),Z4640,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5958,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z7118,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3455⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5120 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1866 u104 104),Z6256,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 (R u118 Z2793 118) 126),Z7629,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),Z5184,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z6312,Z1919,Z1919⟩,⟨Z2876,Z7684,Z2876,Z2876⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u18 Z1296 18),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2143,Z6538,Z2143,Z2143⟩,Z3091⟩,⟨⟨Z478,(R Z4476 u36 36),Z478,Z478⟩,⟨Z1456,(R Z5567 u106 106),Z1456,Z1456⟩,⟨Z2347,Z6815,Z2347,Z2347⟩,(R u127 Z3256 127)⟩,⟨⟨Z690,(R (R Z4782 u20 20) u84 84),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z7162,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),(R (R Z5214 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u118 (R u70 Z1960 70) 118),Z6414,(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,⟨(R u113 Z2943 113),Z7745,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R (R Z4226 u20 20) u84 84) u106 106),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1324,(R Z5335 u86 86),Z1324,Z1324⟩,⟨Z2159,(R Z6576 u104 104),Z2159,Z2159⟩,Z3114⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4520,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1501,(R (R Z5754 u36 36) u106 106),Z1501,Z1501⟩,⟨(R (R Z2396 u106 106) u112 112),Z6878,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u15 Z728 15),Z4877,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,Z6128,Z1783,Z1783⟩,⟨(R (R Z2671 u20 20) u36 36),Z7412,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1171,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1171,Z1171⟩,⟨Z2029,Z6456,Z2029,Z2029⟩,⟨(R Z2991 u62 62),(R Z7797 u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4284 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z5418,Z1369,Z1369⟩,⟨Z2237,Z6626,Z2237,Z2237⟩,(R u127 Z3162 127)⟩,⟨⟨(R u76 Z603 76),(R Z4582 u36 36),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u126 Z1536 126),(R Z5797 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2521 49),Z7104,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3366⟩,⟨⟨(R u79 Z754 79),(R (R Z5070 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z6160,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z7581 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4044,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1259 u17 17),(R (R Z5266 u20 20) u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2095,Z6498,Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z7841,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4364,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5536,Z1407,Z1407⟩,⟨Z2300,Z6686,Z2300,Z2300⟩,(R u126 (R u118 Z3221 118) 126)⟩,⟨⟨(R u15 Z621 15),(R Z4664 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),Z5972,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),Z7127,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5133,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1870 u104 104),(R Z6266 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2808 63),Z7642,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z5196 u20 20) u84 84) u86 86),Z969,Z969⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,⟨(R (R Z2885 u24 24) u54 54),Z7693,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4200 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1300,(R (R Z5300 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2147,(R Z6544 u104 104),Z2147,Z2147⟩,Z3099⟩,⟨⟨(R Z483 u12 12),Z4484,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1479,Z5620,Z1479,Z1479⟩,⟨(R u48 Z2352 48),Z6826,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u70 Z702 70),Z4817,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1733 u36 36),Z6020,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2622 113),Z7171,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3847,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1081 18),(R (R Z5223 u20 20) u84 84),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1977,Z6426,Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z7751 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4236 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1333,(R (R Z5356 u86 86) u106 106),Z1333,Z1333⟩,⟨(R Z2210 u47 47),Z6586,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3118⟩,⟨⟨(R u79 Z550 79),Z4532,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,(R Z5762 u36 36),Z1506,Z1506⟩,⟨(R u48 Z2465 48),Z7062,(R u48 Z2465 48),(R u48 Z2465 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z742 79),(R Z4884 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,Z6136,Z1796,Z1796⟩,⟨Z2681,Z7433,Z2681,Z2681⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3984 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),(R (R Z5245 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 Z2038 48),(R Z6466 u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z3004 126),Z7804,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z349,(R Z4304 u86 86),Z349,Z349⟩,⟨Z1376,(R Z5447 u106 106),Z1376,Z1376⟩,⟨Z2242,(R Z6640 u104 104),Z2242,Z2242⟩,(R u127 Z3166 127)⟩,⟨⟨(R u76 Z607 76),Z4600,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u126 Z1545 126),(R Z5821 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2527 113),Z7109,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨(R u15 Z761 15),(R (R Z5078 u36 36) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1852,Z6236,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7590 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3649⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4148,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1268,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1268,Z1268⟩,⟨Z2121,Z6510,Z2121,Z2121⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z434 65),Z4392,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1423 76),(R Z5545 u36 36),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2317 u47 47),Z6700,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z646 79),Z4700,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1643 88),Z5988,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7133,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3488⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z5149 u36 36),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1879,Z6274,Z1879,Z1879⟩,⟨(R u63 Z2826 63),Z7648,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1032,Z1032⟩,⟨Z1935,Z6346,Z1935,Z1935⟩,⟨(R u118 Z2896 118),(R Z7717 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4210 u20 20) u84 84),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u18 Z1306 18),(R (R Z5310 u20 20) u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2151,Z6552,Z2151,Z2151⟩,Z3106⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨Z1492,(R Z5664 u36 36),Z1492,Z1492⟩,⟨(R u48 Z2359 48),(R Z6841 u104 104),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3264⟩,⟨⟨(R u70 Z708 70),(R Z4842 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1737,Z6108,Z1737,Z1737⟩,⟨(R u113 Z2633 113),(R Z7346 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),(R (R Z5227 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1990,Z6436,Z1990,Z1990⟩,⟨Z2965,Z7756,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4248 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1338 u82 82),(R Z5368 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2218,Z6598,Z2218,Z2218⟩,Z3122⟩,⟨⟨(R u79 Z557 79),Z4544,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,(R (R Z5769 u36 36) u106 106),Z1514,Z1514⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7071,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3324⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R Z6144 u104 104),Z1800,Z1800⟩,⟨Z2694,(R Z7446 u104 104),Z2694,Z2694⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5255 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 Z2045 48),Z6476,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R Z7823 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4328,(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1389,Z5509,Z1389,Z1389⟩,⟨(R u48 Z2254 48),Z6654,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u126 (R u118 Z3212 118) 126)⟩,⟨⟨(R u76 Z611 76),(R Z4624 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5855,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z7113,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3418⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5103,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1859,Z6248,Z1859,Z1859⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z7614 u104 104),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3665⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4158,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1285,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1285,Z1285⟩,⟨(R Z2134 u106 106),Z6518,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3075⟩,⟨⟨(R u65 Z446 65),Z4428,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1430 76),(R Z5552 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,Z6738,Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z657 79),Z4765,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1650 88),Z5996,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7151,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3496⟩,⟨⟨Z934,Z5160,Z934,Z934⟩,⟨Z1887,Z6282,Z1887,Z1887⟩,⟨(R u127 Z2841 127),(R Z7668 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R Z5173 u106 106),Z960,Z960⟩,⟨Z1899,Z6302,Z1899,Z1899⟩,⟨(R u127 Z2852 127),Z7678,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4172,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1291,(R (R Z5287 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2140,Z6532,Z2140,Z2140⟩,Z3086⟩,⟨⟨Z455,Z4460,Z455,Z455⟩,⟨(R Z1442 u84 84),Z5561,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2343,Z6776,Z2343,Z2343⟩,(R u127 Z3253 127)⟩,⟨⟨Z671,(R (R (R Z4777 u20 20) u84 84) u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z7158,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1063,Z1063⟩,⟨(R u70 Z1957 70),Z6408,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u49 Z2921 49),(R Z7734 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4220 u20 20) u84 84),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1318,(R Z5331 u86 86),Z1318,Z1318⟩,⟨Z2156,Z6566,Z2156,Z2156⟩,Z3111⟩,⟨⟨Z512,(R Z4514 u36 36),Z512,Z512⟩,⟨Z1497,(R Z5714 u36 36),Z1497,Z1497⟩,⟨(R u126 Z2382 126),(R Z6863 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u70 Z717 70),Z4870,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1763 u106 106),Z6122,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,(R Z7382 u104 104),Z2647,Z2647⟩,Z3585⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u88 Z1162 88),(R (R Z5233 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z6450,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2988 u62 62),Z7767,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4276 u36 36) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,(R (R Z5380 u36 36) u86 86),Z1355,Z1355⟩,⟨Z2231,Z6616,Z2231,Z2231⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨(R u76 Z600 76),(R (R Z4564 u36 36) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u126 Z1530 126),(R Z5780 u36 36),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2515 49),(R Z7100 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z6154,Z1813,Z1813⟩,⟨(R Z2699 u84 84),Z7573,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3635⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,⟨Z1236,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1236,Z1236⟩,⟨Z2084,Z6492,Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z7833,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4348,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1395,(R Z5525 u106 106),Z1395,Z1395⟩,⟨(R u76 Z2288 76),Z6672,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 (R u118 Z3218 118) 126)⟩,⟨⟨(R u76 Z616 76),Z4644,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5960,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z7121 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5127,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1867 u104 104),Z6260,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 (R u118 Z2796 118) 126),Z7631,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3763,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z965 u84 84),(R (R (R Z5193 u20 20) u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1920,Z6314,Z1920,Z1920⟩,⟨(R (R Z2882 u24 24) u54 54),Z7689,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1297 18),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2144,Z6540,Z2144,Z2144⟩,Z3092⟩,⟨⟨(R Z480 u12 12),Z4478,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1470,(R Z5569 u106 106),Z1470,Z1470⟩,⟨Z2348,Z6817,Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z693 u6 6),(R Z4791 u86 86),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6014,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z7166,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 Z1967 118),Z6416,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2946 113),(R Z7748 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R (R Z4228 u20 20) u84 84) u106 106),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1326,(R (R Z5345 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,Z3115⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4522,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1502,(R Z5756 u36 36),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6882,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u15 Z731 15),Z4880,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),Z6130,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7422,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z5238 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u48 Z2032 48),Z6458,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 Z2992 126),(R Z7798 u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4294 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R Z5424 u106 106),Z1370,Z1370⟩,⟨Z2238,Z6628,Z2238,Z2238⟩,(R u127 Z3163 127)⟩,⟨⟨(R u76 Z604 76),(R Z4584 u36 36),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1538,(R Z5817 u106 106),Z1538,Z1538⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7106,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3392⟩,⟨⟨(R u79 Z755 79),(R (R Z5071 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1846,Z6166,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7583,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4122 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1260 u17 17),(R (R (R Z5268 u20 20) u36 36) u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2102,Z6500,Z2102,Z2102⟩,⟨(R u127 Z3057 127),Z7845,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4376,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5537,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2303,Z6688,Z2303,Z2303⟩,(R u126 Z3222 126)⟩,⟨⟨(R u15 Z622 15),(R Z4668 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,Z5982,Z1629,Z1629⟩,⟨Z2541,(R Z7130 u104 104),Z2541,Z2541⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5138 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z6268 u104 104),Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z7645 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1023,Z1023⟩,⟨Z1925,Z6332,Z1925,Z1925⟩,⟨(R u118 Z2886 118),(R Z7705 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4202 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1302 18),(R (R Z5301 u20 20) u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2148,Z6546,Z2148,Z2148⟩,Z3100⟩,⟨⟨Z484,(R Z4486 u106 106),Z484,Z484⟩,⟨Z1481,(R Z5653 u36 36),Z1481,Z1481⟩,⟨Z2353,Z6828,Z2353,Z2353⟩,(R u127 Z3261 127)⟩,⟨⟨Z703,Z4818,Z703,Z703⟩,⟨(R Z1734 u36 36),Z6026,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2623 113),Z7296,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R Z5224 u20 20) u84 84),(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R (R Z1100 u6 6) u24 24) u54 54)⟩,⟨Z1978,Z6428,Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R Z7753 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4242 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1335 u82 82),(R Z5358 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2212 u47 47),Z6588,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3119⟩,⟨⟨(R u79 Z551 79),Z4534,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z5763 u36 36),Z1508,Z1508⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7067,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3317⟩,⟨⟨(R u79 Z743 79),(R Z4886 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,Z6138,Z1797,Z1797⟩,⟨Z2684,Z7434,Z2684,Z2684⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z5248 u20 20) u36 36) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 Z2039 48),Z6470,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,(R Z7818 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z353,(R Z4306 u86 86),Z353,Z353⟩,⟨Z1382,(R Z5457 u106 106),Z1382,Z1382⟩,⟨(R u48 Z2243 48),(R Z6642 u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u126 (R u118 Z3208 118) 126)⟩,⟨⟨(R u76 Z608 76),Z4604,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1547 u86 86),Z5835,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2528 113),Z7110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5081 u86 86) u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1853,Z6242,Z1853,Z1853⟩,⟨(R u113 Z2739 113),Z7596,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4150 u36 36),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1274,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1274,Z1274⟩,⟨(R Z2130 u106 106),Z6512,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3068⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,(R Z5546 u36 36),Z1424,Z1424⟩,⟨(R Z2318 u47 47),Z6706,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z647 79),Z4704,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1646 88),Z5990,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2549 49),Z7134,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5152 u36 36),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1880,Z6276,Z1880,Z1880⟩,⟨(R u127 Z2834 127),Z7651,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1038,Z1038⟩,⟨(R Z1946 u6 6),Z6348,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7722,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4212 u20 20) u84 84),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1307,(R Z5327 u86 86),Z1307,Z1307⟩,⟨Z2152,Z6554,Z2152,Z2152⟩,Z3107⟩,⟨⟨(R u76 Z496 76),Z4496,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1493,(R Z5680 u106 106),Z1493,Z1493⟩,⟨(R u48 Z2361 48),Z6842,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u70 Z711 70),(R Z4859 u36 36),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1759 u106 106),Z6110,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2634 113),Z7348,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2001 u47 47),Z6438,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2968,Z7758,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z318 15),(R Z4266 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1339 u82 82),(R (R Z5373 u36 36) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2219,Z6600,Z2219,Z2219⟩,Z3123⟩,⟨⟨(R u76 Z593 76),Z4548,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1517,(R (R Z5771 u36 36) u106 106),Z1517,Z1517⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7081,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3326⟩,⟨⟨(R u79 Z747 79),(R (R Z5058 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1801,Z6146,Z1801,Z1801⟩,⟨(R Z2695 u84 84),Z7450,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5256 u20 20) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2046,Z6478,Z2046,Z2046⟩,⟨(R u63 Z3024 63),(R Z7824 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4332 u36 36),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1390,Z5510,Z1390,Z1390⟩,⟨(R (R Z2266 u12 12) u36 36),Z6656,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u126 Z3213 126)⟩,⟨⟨(R u76 Z612 76),Z4628,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5890,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z7114,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3420⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5104,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1860,Z6250,Z1860,Z1860⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z7617 u104 104),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3671⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4160,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1286,(R (R Z5280 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2135,Z6520,Z2135,Z2135⟩,Z3079⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1432 76),Z5554,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2339,Z6742,Z2339,Z2339⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z4770 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,Z5998,Z1655,Z1655⟩,⟨(R u113 Z2569 113),(R Z7153 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨Z935,(R Z5165 u106 106),Z935,Z935⟩,⟨Z1891,Z6284,Z1891,Z1891⟩,⟨(R u127 Z2846 127),(R Z7670 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z5175 u106 106),Z961,Z961⟩,⟨Z1901,Z6306,Z1901,Z1901⟩,⟨Z2855,Z7679,Z2855,Z2855⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4180,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1292,(R (R Z5289 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2141,Z6534,Z2141,Z2141⟩,Z3087⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨Z1447,Z5563,Z1447,Z1447⟩,⟨Z2344,Z6778,Z2344,Z2344⟩,(R u127 Z3254 127)⟩,⟨⟨Z677,(R (R Z4779 u20 20) u84 84),Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z7159,Z2594,Z2594⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1064,Z1064⟩,⟨(R u118 Z1958 118),Z6410,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2932 49),(R Z7741 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z295 70),(R (R Z4222 u20 20) u84 84),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1320,(R (R Z5333 u86 86) u106 106),Z1320,Z1320⟩,⟨Z2157,Z6568,Z2157,Z2157⟩,Z3112⟩,⟨⟨(R u15 Z530 15),(R Z4516 u36 36),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1499,(R Z5733 u106 106),Z1499,Z1499⟩,⟨(R u126 Z2384 126),Z6870,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z720,Z4873,Z720,Z720⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z7387,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1165 88),(R (R Z5235 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2027 u104 104),Z6452,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2989,(R Z7781 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z335 79),(R Z4278 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R Z5394 u86 86),Z1364,Z1364⟩,⟨Z2235,Z6618,Z2235,Z2235⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨(R u76 Z601 76),(R Z4568 u36 36),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1532,Z5790,Z1532,Z1532⟩,⟨(R u49 Z2516 49),Z7101,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3357⟩,⟨⟨(R u79 Z752 79),(R (R Z5064 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,Z6156,Z1814,Z1814⟩,⟨Z2700,Z7577,Z2700,Z2700⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,⟨Z1248,(R (R Z5263 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2086,Z6494,Z2086,Z2086⟩,⟨(R u127 Z3050 127),Z7836,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4352,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1398,(R Z5532 u36 36),Z1398,Z1398⟩,⟨(R (R Z2289 u106 106) u112 112),Z6676,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u126 Z3219 126)⟩,⟨⟨(R u76 Z617 76),(R Z4654 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5966,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z7123,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3458⟩,⟨⟨(R u79 Z792 79),(R Z5128 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1868,Z6262,Z1868,Z1868⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z7636 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z6316,Z1922,Z1922⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7690 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4194 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1298,Z1298⟩,⟨Z2145,(R Z6541 u104 104),Z2145,Z2145⟩,Z3094⟩,⟨⟨(R Z481 u12 12),Z4480,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1471,(R Z5591 u106 106),Z1471,Z1471⟩,⟨(R u48 Z2349 48),Z6819,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3258 127)⟩,⟨⟨Z694,(R Z4796 u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z7167,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3842,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1074 u86 86),(R (R Z5220 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u118 (R u70 Z1969 70) 118),Z6420,(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,⟨(R u113 Z2947 113),(R Z7749 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4232 u20 20) u84 84),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1327,(R (R Z5353 u36 36) u86 86),Z1327,Z1327⟩,⟨Z2191,Z6582,Z2191,Z2191⟩,Z3116⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4524,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1503,(R Z5758 u36 36),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7056,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z732 15),Z4881,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),Z6132,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7423,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2033,Z6460,Z2033,Z2033⟩,⟨(R u126 Z2998 126),(R Z7799 u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4296 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R Z5436 u106 106),Z1371,Z1371⟩,⟨Z2240,(R Z6632 u104 104),Z2240,Z2240⟩,(R u127 Z3164 127)⟩,⟨⟨(R u76 Z605 76),Z4592,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u126 Z1539 126),(R Z5818 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2525 113),Z7107,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨(R u79 Z757 79),(R Z5074 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1847,Z6168,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7584,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4136,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1262,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1262,Z1262⟩,⟨Z2107,Z6502,Z2107,Z2107⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z420 1),Z4380,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5543 u36 36),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2304,Z6692,Z2304,Z2304⟩,(R u126 (R u118 Z3223 118) 126)⟩,⟨⟨(R u15 Z634 15),Z4676,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),Z5984,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),Z7131,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z5141 u106 106),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z1873,Z6270,Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z7646,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1025,Z1025⟩,⟨Z1926,Z6334,Z1926,Z1926⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7708,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4204 u20 20) u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u18 Z1303 18),(R (R Z5304 u20 20) u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2149,Z6548,Z2149,Z2149⟩,Z3101⟩,⟨⟨(R Z485 u12 12),(R Z4488 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1482,(R Z5656 u106 106),Z1482,Z1482⟩,⟨Z2355,(R Z6832 u104 104),Z2355,Z2355⟩,(R u127 Z3262 127)⟩,⟨⟨(R u70 Z705 70),(R Z4819 u106 106),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1735 u36 36),Z6028,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2624 113),Z7331,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3849,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1129,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1129,Z1129⟩,⟨Z1980,Z6432,Z1980,Z1980⟩,⟨(R u113 Z2956 113),Z7754,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4246 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1336 u82 82),(R (R Z5363 u36 36) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2214 u47 47),Z6590,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3120⟩,⟨⟨(R u79 Z555 79),Z4536,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1511,(R Z5765 u36 36),Z1511,Z1511⟩,⟨(R u48 (R Z2476 u47 47) 48),Z7069,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3318⟩,⟨⟨(R u79 Z744 79),(R Z4887 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,Z6140,Z1798,Z1798⟩,⟨Z2687,(R Z7437 u104 104),Z2687,Z2687⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5249 u20 20) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2040,Z6472,Z2040,Z2040⟩,⟨(R u126 Z3009 126),(R Z7819 u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4308 u86 86),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1383,(R Z5465 u36 36),Z1383,Z1383⟩,⟨Z2245,(R Z6644 u104 104),Z2245,Z2245⟩,(R u126 Z3210 126)⟩,⟨⟨(R u76 Z609 76),Z4612,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1553,(R Z5838 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z7111 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3412⟩,⟨⟨(R u15 Z766 15),(R Z5083 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1854,Z6244,Z1854,Z1854⟩,⟨(R u113 Z2744 113),Z7604,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4152 u36 36),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1282,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z6514,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3071⟩,⟨⟨(R u65 Z440 65),Z4404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1426 76),(R Z5548 u36 36),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2319 u47 47),Z6708,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z648 79),Z4724,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1647 88),Z5992,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7136,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3493⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z5154 u36 36),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1881,Z6278,Z1881,Z1881⟩,⟨(R u127 Z2837 127),Z7655,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u17 17),(R (R (R Z5202 u20 20) u84 84) u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1948 u6 6) u54 54),Z6402,(R (R Z1948 u6 6) u54 54),(R (R Z1948 u6 6) u54 54)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7724,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u70 Z286 70),(R (R (R Z4214 u20 20) u36 36) u84 84),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u18 Z1308 18),(R Z5328 u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2153,Z6556,Z2153,Z2153⟩,Z3108⟩,⟨⟨(R u76 Z497 76),Z4502,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1494,(R Z5688 u106 106),Z1494,Z1494⟩,⟨(R u48 Z2363 48),Z6844,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u70 Z712 70),(R Z4860 u36 36),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1760 u106 106),Z6112,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2635 113),(R Z7355 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3864,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1158 88),(R (R Z5229 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2002 u47 47),Z6440,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2979,Z7759,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z320 15),(R Z4272 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1340 u82 82),(R (R Z5374 u36 36) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2223,(R Z6604 u104 104),Z2223,Z2223⟩,(R u63 Z3136 63)⟩,⟨⟨(R u76 Z594 76),(R Z4556 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1525 u62 62),(R (R Z5772 u36 36) u106 106),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u49 Z2509 49),Z7095,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3327⟩,⟨⟨(R u79 Z748 79),(R (R Z5059 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z6148,Z1808,Z1808⟩,⟨(R Z2696 u84 84),Z7475,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5258 u20 20) u36 36) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u48 Z2050 48),Z6480,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3025 63),(R Z7826 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4336,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1392,(R Z5514 u106 106),Z1392,Z1392⟩,⟨Z2276,Z6660,Z2276,Z2276⟩,(R u126 (R u118 Z3214 118) 126)⟩,⟨⟨(R u76 Z613 76),Z4630,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5902,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z7115,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3451⟩,⟨⟨(R u79 Z786 79),(R Z5105 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1864,Z6252,Z1864,Z1864⟩,⟨(R u126 (R u118 Z2790 118) 126),Z7622,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,Z3672⟩⟩,⟨⟨⟨Z194,(R Z4162 u106 106),Z194,Z194⟩,⟨Z1287,(R (R Z5282 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2137,Z6522,Z2137,Z2137⟩,Z3082⟩,⟨⟨(R u65 Z449 65),Z4440,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1433,Z5556,Z1433,Z1433⟩,⟨Z2340,Z6745,Z2340,Z2340⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4774 u20 20) u36 36) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z6000,Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z7154 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3500⟩,⟨⟨(R (R Z939 u17 17) u20 20),Z5167,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1894,Z6290,Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z7672 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z962,(R Z5176 u106 106),Z962,Z962⟩,⟨Z1918,Z6310,Z1918,Z1918⟩,⟨Z2859,Z7681,Z2859,Z2859⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4184,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u18 Z1293 18),(R (R Z5290 u20 20) u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2142,Z6536,Z2142,Z2142⟩,Z3088⟩,⟨⟨Z465,Z4472,Z465,Z465⟩,⟨Z1452,(R Z5566 u106 106),Z1452,Z1452⟩,⟨Z2345,Z6782,Z2345,Z2345⟩,(R u127 Z3255 127)⟩,⟨⟨Z683,(R (R Z4781 u20 20) u84 84),Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6010,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z7160,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R (R Z5213 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u70 Z1959 70),Z6412,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2940 113),Z7744,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z4224 u20 20) u84 84),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1321,(R Z5334 u86 86),Z1321,Z1321⟩,⟨Z2158,Z6572,Z2158,Z2158⟩,Z3113⟩,⟨⟨(R u15 Z531 15),Z4518,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5753 u36 36),Z1500,Z1500⟩,⟨(R u126 Z2394 126),Z6873,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u15 Z727 15),(R Z4876 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1782,Z6126,Z1782,Z1782⟩,⟨(R (R Z2670 u20 20) u36 36),Z7411,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R (R Z5236 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z2028 u104 104),Z6454,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u62 62),Z7783,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4282 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z5403 u86 86),Z1366,Z1366⟩,⟨Z2236,Z6620,Z2236,Z2236⟩,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨(R u76 Z602 76),(R Z4572 u36 36),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u126 Z1533 126),Z5794,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2518 49),Z7102,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,Z6158,Z1815,Z1815⟩,⟨(R u49 Z2718 49),Z7578,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4040,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1257 u17 17),(R (R Z5265 u20 20) u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2089,Z6496,Z2089,Z2089⟩,⟨(R u127 Z3051 127),Z7839,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4360,Z406,Z406⟩,⟨Z1401,(R Z5535 u106 106),Z1401,Z1401⟩,⟨Z2295,Z6678,Z2295,Z2295⟩,(R u126 (R u118 Z3220 118) 126)⟩,⟨⟨Z618,(R Z4656 u106 106),Z618,Z618⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z7124,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5131 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1869 u104 104),Z6264,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2806,Z7638,Z2806,Z2806⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z6320,Z1923,Z1923⟩,⟨(R Z2884 u24 24),Z7691,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4198 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1299 18),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2146,(R Z6542 u104 104),Z2146,Z2146⟩,Z3096⟩,⟨⟨(R Z482 u12 12),Z4482,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1478,(R Z5601 u106 106),Z1478,Z1478⟩,⟨(R u48 Z2350 48),Z6824,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z695 u6 6),(R Z4816 u36 36),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z7169,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R (R Z5222 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u118 (R u70 Z1970 70) 118),(R Z6424 u104 104),(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,⟨(R u113 Z2952 113),(R Z7750 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R (R Z4234 u20 20) u84 84),Z300,Z300⟩,⟨Z1330,(R Z5354 u86 86),Z1330,Z1330⟩,⟨Z2198,Z6584,Z2198,Z2198⟩,Z3117⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4528 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1505,(R (R Z5761 u36 36) u106 106),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7058,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4883 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1789 u36 36),Z6134,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2678,Z7429,Z2678,Z2678⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3982 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1217 88),(R (R Z5244 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2034,Z6464,Z2034,Z2034⟩,⟨(R u126 Z3002 126),(R Z7802 u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4302 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2241,(R Z6636 u104 104),Z2241,Z2241⟩,(R u127 Z3165 127)⟩,⟨⟨(R u76 Z606 76),(R Z4596 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u126 Z1542 126),(R Z5820 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2526 113),Z7108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨(R u15 Z760 15),(R Z5076 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1848,Z6234,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7587,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3645⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4144,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1265,(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),Z1265,Z1265⟩,⟨Z2108,Z6504,Z2108,Z2108⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z426 1),Z4388,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1421,(R (R Z5544 u36 36) u106 106),Z1421,Z1421⟩,⟨(R Z2316 u47 47),Z6698,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u126 Z3226 126)⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),Z5986,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),Z7132,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z5143,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1874,Z6272,Z1874,Z1874⟩,⟨(R u63 Z2815 63),Z7647,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1027,Z1027⟩,⟨Z1929,Z6336,Z1929,Z1929⟩,⟨(R u88 Z2892 88),(R Z7714 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4206 u20 20) u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u18 Z1305 18),(R (R Z5305 u20 20) u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2150,Z6550,Z2150,Z2150⟩,Z3105⟩,⟨⟨(R u76 Z486 76),Z4492,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1490,Z5658,Z1490,Z1490⟩,⟨Z2357,Z6834,Z2357,Z2357⟩,(R u127 Z3263 127)⟩,⟨⟨(R u70 Z706 70),Z4823,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1736 u36 36),Z6106,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2632 113),Z7338,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z5226 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1983,Z6434,Z1983,Z1983⟩,⟨(R u113 Z2958 113),Z7755,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4247 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1337,(R (R Z5366 u86 86) u106 106),Z1337,Z1337⟩,⟨Z2217,Z6592,Z2217,Z2217⟩,Z3121⟩,⟨⟨(R u79 Z556 79),Z4542,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,(R (R Z5768 u36 36) u106 106),Z1512,Z1512⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7070,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3320⟩,⟨⟨(R u79 Z745 79),Z4901,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z6142 u104 104),Z1799,Z1799⟩,⟨Z2690,Z7445,Z2690,Z2690⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 Z2044 48),Z6474,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3015 u106 106),(R Z7822 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z378 u24 24),Z4320,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1388,(R Z5489 u106 106),Z1388,Z1388⟩,⟨(R u48 Z2248 48),(R Z6652 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u126 (R u118 Z3211 118) 126)⟩,⟨⟨(R u76 Z610 76),Z4616,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z7112,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3417⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5089,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1858,Z6246,Z1858,Z1858⟩,⟨(R u113 Z2745 113),Z7611,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4156,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1283,(R (R Z5277 u20 20) u84 84),Z1283,Z1283⟩,⟨(R Z2133 u106 106),Z6516,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3073⟩,⟨⟨(R u65 Z441 65),Z4412,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1427,Z5551,Z1427,Z1427⟩,⟨Z2326,Z6736,Z2326,Z2326⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z656 79),Z4760,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1649 88),Z5994,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7144,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3495⟩,⟨⟨Z917,(R Z5158 u106 106),Z917,Z917⟩,⟨Z1885,Z6280,Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z7662,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u17 17),(R (R (R Z5203 u20 20) u84 84) u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1950 u6 6) u54 54),Z6404,(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,⟨Z2912,Z7726,Z2912,Z2912⟩⟩,⟨⟨(R u70 Z288 70),(R (R (R Z4216 u20 20) u36 36) u84 84),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1315,(R Z5329 u86 86),Z1315,Z1315⟩,⟨Z2154,Z6558,Z2154,Z2154⟩,Z3109⟩,⟨⟨(R u76 Z499 76),Z4504,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1495,(R Z5709 u36 36),Z1495,Z1495⟩,⟨Z2366,Z6845,Z2366,Z2366⟩,(R u63 Z3271 63)⟩,⟨⟨(R u70 Z714 70),(R Z4865 u36 36),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1761,Z6118,Z1761,Z1761⟩,⟨(R u113 Z2636 113),Z7356,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 Z1159 88),(R (R Z5230 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,Z6446,Z2016,Z2016⟩,⟨Z2981,Z7762,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4274 u36 36) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z5376 u36 36) u86 86),Z1341,Z1341⟩,⟨Z2224,Z6608,Z2224,Z2224⟩,(R u63 Z3140 63)⟩,⟨⟨(R u76 Z595 76),(R Z4560 u36 36),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1527,(R Z5774 u36 36),Z1527,Z1527⟩,⟨(R u49 Z2511 49),Z7096,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3335⟩,⟨⟨(R u79 Z749 79),(R (R Z5061 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,Z6150,Z1809,Z1809⟩,⟨(R Z2697 u84 84),Z7567,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5259 u20 20) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2053 u36 36),Z6482,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3037 63),(R Z7827 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4340,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1393,Z5521,Z1393,Z1393⟩,⟨(R u76 Z2277 76),Z6664,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 Z3216 126)⟩,⟨⟨(R u76 Z614 76),Z4632,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5918,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z7117,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨(R u79 Z787 79),(R Z5108 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1865 u104 104),Z6254,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u118 Z2791 118),Z7626,(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4168,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R (R Z5283 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2138,Z6524,Z2138,Z2138⟩,Z3084⟩,⟨⟨(R u65 Z450 65),Z4448,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1436 76),(R Z5559 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2341,Z6747,Z2341,Z2341⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z4775 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6002 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7155 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3505⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z5169,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1896,Z6292,Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z7673,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28479 ok28479)
