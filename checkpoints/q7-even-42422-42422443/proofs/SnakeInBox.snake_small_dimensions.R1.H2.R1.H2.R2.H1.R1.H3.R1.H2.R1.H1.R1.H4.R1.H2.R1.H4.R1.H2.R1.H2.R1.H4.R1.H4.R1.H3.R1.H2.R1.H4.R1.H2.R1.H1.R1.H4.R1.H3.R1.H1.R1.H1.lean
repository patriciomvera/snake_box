import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9482761497348356702400) (lf 8117459179931387346952) (lf 90117)) (node (lf 51129505521677) (lf 100066497314856) (lf 1062964973129269330) (lf 51129505521677)) (node (lf 1581121) (lf 963869282075574312) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 909808494965243924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 22541666230281) (lf 3375405) (lf 8560172032700990390284) (lf 22541666230281)) (node (lf 303139) (lf 105564055601216) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 131953475846196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 1044926379995160614) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 3342675) (lf 8707854076080038838292) (lf 13892968591)) (node (lf 11745452199) (lf 7084360451406527102992) (lf 11745452199) (lf 11745452199)) (node (lf 16711950551) (lf 138552290541646) (lf 16711950551) (lf 16711950551)) (node (lf 16712114405) (lf 990899676537126980) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147990677) (lf 3408255) (lf 8707628905994274553894) (lf 12147990677)) (node (lf 135801968320663) (lf 963853888912949272) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 1062924286098661384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889558125) (lf 8117197971152999383048) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3326217) (lf 666609713080860684) (lf 1204363)) (node (lf 121506572181645) (lf 878301994572759086) (lf 8707809067571555745862) (lf 121506572181645)) (node (lf 1663171) (lf 1008911876090232872) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 122606686879780) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3424567) (lf 8707908114877520871436) (lf 2885787659)) (node (lf 56628003282983) (lf 136347495497763) (lf 56628003282983) (lf 56628003282983)) (node (lf 131956429406352) (lf 1008906378532159542) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 909820589593149482) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 3375457) (lf 891806189405683748) (lf 9731940489)) (node (lf 131954281660560) (lf 1008885487811231760) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 1044943972181205062) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 864770297789153296) (lf 9002812842170206535722) (lf 14429905047)) (node (lf 864792845495992472) (lf 9150666008041444212760) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925349) (lf 1004400582834143244) (lf 1925349) (lf 1925349)) (node (lf 16980549853) (lf 101164196855816) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 909804095509135372) (lf 4630814725)) (node (lf 1319063) (lf 927840490224205876) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 16912449576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 115461539381284) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3522881) (lf 8707610881700160389140) (lf 13624500363)) (node (lf 57727112241161) (lf 1008919579315667022) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728661) (lf 117660629778496) (lf 1728661) (lf 1728661)) (node (lf 7986896979) (lf 1004413779524010034) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 3244397) (lf 115461069619236) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 85772107743256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 630578720997998600) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554745) (lf 1098989367538212938) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88520954912905) (lf 107212584845336) (lf 7748542331546732412970) (lf 88520954912905)) (node (lf 12550758555) (lf 8855247889082935050268) (lf 12550758555) (lf 12550758555)) (node (lf 7315726437) (lf 990868890009985036) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 8560036922513145774088) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 8117333081340843999244) (lf 4765048839)) (node (lf 6509830173) (lf 963877534855512118) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 123156980039726) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 860280998456541222) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3162443) (lf 1044936278552674324) (lf 1171471)) (node (lf 1053937981793255562) (lf 6641512492847125954576) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 47834326425623) (lf 15033172040) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867123) (lf 127556168122472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836931263069331474) (lf 3375481) (lf 1062960569982205988) (lf 10182836931263069331474)) (node (lf 12416622741) (lf 9150368770466037219352) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218653) (lf 882810539452432392) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255332411) (lf 1062977068226936936) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107389979) (lf 878301993364799516) (lf 8560181060790966075442) (lf 6107389979)) (node (lf 16980025501) (lf 123155772080156) (lf 16980025501) (lf 16980025501)) (node (lf 1099008067021611204) (lf 747678908379611156) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067521) (lf 8117369107938839773192) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8560199052099731406856) (lf 155659)) (node (lf 10478164982626875817996) (lf 1335336) (lf 1098999267706437724) (lf 10478164982626875817996)) (node (lf 1441222253865320480) (lf 100060390408232) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 57731273269289) (lf 990873288258060308) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 79791760533807327459983364) (lf 3408175) (lf 8707754992490189996044) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 963875884313002048) (lf 1368227) (lf 1368227)) (node (lf 13893197967) (lf 8855401024664405458996) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 1062972118746890278) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143082815497) (lf 3490135) (lf 765703198936973348) (lf 18143082815497)) (node (lf 16040452263) (lf 7084369458605781860368) (lf 16040452263) (lf 16040452263)) (node (lf 1843353) (lf 123159932829786) (lf 1843353) (lf 1843353)) (node (lf 16980549813) (lf 1044957722250641476) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910023) (lf 3539327) (lf 891813892429758502) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 113259898847256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105569) (lf 860268902083624972) (lf 2105569) (lf 2105569)) (node (lf 14020102025499227619420) (lf 666607514057605128) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1597587) (lf 3293453) (lf 7231790286609372577804) (lf 1597587)) (node (lf 270359) (lf 13087653934) (lf 9003074066341757288518) (lf 270359)) (node (lf 1459205866317692932) (lf 113254932742184) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136355549880550) (lf 122607492284452) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 2885902347) (lf 3359035) (lf 765693303332306964) (lf 2885902347)) (node (lf 56628540137479) (lf 13826023502) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033618214931) (lf 9150449853951027707962) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974511) (lf 1044928579018416170) (lf 1974511) (lf 1974511))) (node (node (lf 10805715081) (lf 3490145) (lf 1062942977795899428) (lf 10805715081)) (node (lf 63225610018867) (lf 117657408552976) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003542139035) (lf 122605479125012) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781943) (lf 1062972120894373958) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 9664225296) (lf 945857088226738218) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 85766739132444) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 945830694041714696) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 1062926485121433612) (lf 10000375941)) (node (lf 1269911) (lf 1008905279020367907) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 1080987063388209192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 120952655151140) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263563) (lf 3227973) (lf 7453250299084138692628) (lf 1946263563)) (node (lf 1333122667058069512) (lf 1080981571400237142) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 16443400389) (lf 136352327729216) (lf 16443400389) (lf 16443400389)) (node (lf 7718199347) (lf 1062954527366152242) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 3408241) (lf 134152767569956) (lf 12013723795)) (node (lf 29140480991253) (lf 810731499300388888) (lf 29140480991253) (lf 29140480991253)) (node (lf 1567305453124927516) (lf 1004384089891045384) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 17249018101) (lf 1044950569250971730) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268876937) (lf 963859940656201752) (lf 9002920928561263624234) (lf 10268876937)) (node (lf 138001260109979) (lf 105563585773596) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 1044912086343999500) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 828755799051681800) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 7748434228663000907788) (lf 13355786375)) (node (lf 4362346513) (lf 1080963977066709046) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 8264979113515059462196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 105015709843494) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301739535) (lf 3293515) (lf 7453367392674450538516) (lf 5301739535)) (node (lf 7315218469) (lf 8264825971336519286800) (lf 7315218469) (lf 7315218469)) (node (lf 12618104422856248573974) (lf 981897974504865864) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681444) (lf 129757338861676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516071190675) (lf 3473785) (lf 1062964968028782628) (lf 99516071190675)) (node (lf 1499191) (lf 98966247473176) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 1004411577682149384) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 1099005867393450088) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 13087506460) (lf 9003056040948131495986) (lf 14698127515)) (node (lf 138551351525532) (lf 7896134290838605381660) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047274567) (lf 1004396185324437524) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 891813890416492552) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 8707809033486695284744) (lf 1138821)) (node (lf 121506572230797) (lf 117660831105064) (lf 7748524331441874059332) (lf 121506572230797)) (node (lf 2105537) (lf 864793387331960872) (lf 2105537) (lf 2105537)) (node (lf 66528037642281) (lf 1062930883168165908) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 684626317392527492) (lf 3162419) (lf 9002920912068589207564) (lf 684626317392527492)) (node (lf 2751766533) (lf 1335368) (lf 2751766533) (lf 2751766533)) (node (lf 8781650092016033906830) (lf 7084387493895012302902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 860285396771553322) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784716) (lf 3490139) (lf 909818389160312868) (lf 1224996691971784716)) (node (lf 12953444497) (lf 864770298124697616) (lf 12953444497) (lf 12953444497)) (node (lf 1794139) (lf 131956428636256) (lf 1794139) (lf 1794139)) (node (lf 8121147507) (lf 1098986074036666436) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838659603) (lf 878285499884830736) (lf 7305793449980110340134) (lf 5838659603)) (node (lf 136901614297269) (lf 131951596797976) (lf 136901614297269) (lf 136901614297269)) (node (lf 876647) (lf 76972189581324) (lf 876647) (lf 876647)) (node (lf 16980599029) (lf 7231790284410349322248) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 8707529812508821061644) (lf 1409359877)) (node (lf 221199) (lf 1135014320159031342) (lf 8707854110164899299410) (lf 221199)) (node (lf 15369543813) (lf 136347495497768) (lf 15369543813) (lf 15369543813)) (node (lf 7315742795) (lf 107758515421220) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3506491) (lf 909808493555646484) (lf 9597722763)) (node (lf 127005875364007) (lf 15033172003) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668770955282) (lf 136351925076026) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1974509) (lf 1098983323848310826) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 3260771) (lf 891810587452260388) (lf 1543675923)) (node (lf 63225878437907) (lf 136349106503696) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407790235) (lf 122608700391487) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440393833) (lf 1004418179181199434) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261025489527685128) (lf 1116999919636250640) (lf 1098979475557613610) (lf 1261025489527685128)) (node (lf 67623924949019) (lf 1080949679992406044) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990891) (lf 891789698409218060) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 1098953083654012936) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1105927) (lf 3473693) (lf 828753600296828940) (lf 1105927)) (node (lf 1237135) (lf 1080971125033140276) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 6715425586424339398702) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 127558314950692) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3162439) (lf 828760197903564820) (lf 86321394720907)) (node (lf 7181033515) (lf 1117012567442522202) (lf 7181033515) (lf 7181033515)) (node (lf 1810581) (lf 9150566950839874437184) (lf 1810581) (lf 1810581)) (node (lf 16443662515) (lf 107764958822468) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 3506545) (lf 1098986069003108388) (lf 14161436819)) (node (lf 1387172460461703188) (lf 981868287690604568) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305051) (lf 860278797419986952) (lf 15101305051) (lf 15101305051)) (node (lf 17249018089) (lf 1098993770618060882) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416458905) (lf 1080971123154092056) (lf 8707908131370195288106) (lf 12416458905)) (node (lf 12953542813) (lf 10469572636) (lf 12953542813) (lf 12953542813)) (node (lf 7852564517) (lf 1062972117002059788) (lf 7852564517) (lf 7852564517)) (node (lf 2023615) (lf 8117333079141820743688) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 891813890684928012) (lf 13355901063)) (node (lf 10805813393) (lf 1135014320695902262) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 8855301945472603127860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1004411579695415334) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3457359) (lf 9002893894868871446548) (lf 9731956875)) (node (lf 164933992267812) (lf 702640711539064848) (lf 164933992267812) (lf 164933992267812)) (node (lf 16577650887) (lf 1135026961187029064) (lf 16577650887) (lf 16577650887)) (node (lf 13724936103172250566708) (lf 891820484734795844) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147925139) (lf 3219847) (lf 1098999263142838308) (lf 12147925139)) (node (lf 101717107957911) (lf 9297969744653746339864) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 945830694914506760) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 630578717038575624) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 981891931620196380) (lf 1044942878038360132) (lf 14698111115)) (node (lf 532543) (lf 810743593928343592) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 105015709696020) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 1044936277747367944) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 9003001974662858768392) (lf 1138823)) (node (lf 10805813389) (lf 131954482479144) (lf 8560280149878373056580) (lf 10805813389)) (node (lf 614467) (lf 105557948629032) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 1098983322371915796) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83572548509830) (lf 3391797) (lf 9002956940865608237068) (lf 83572548509830)) (node (lf 88255274414891845003001860) (lf 119859854393416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16175079569) (lf 8043645207327418089526) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 882798991828877354) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956877) (lf 3277149) (lf 1098969576328445988) (lf 9731956877)) (node (lf 12886327440) (lf 9298023783451228373008) (lf 12886327440) (lf 12886327440)) (node (lf 51133398212635) (lf 138554572243056) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 945864779774967878) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282175639) (lf 878300893047848976) (lf 8707854085975643488294) (lf 12282175639)) (node (lf 106115288703129) (lf 8265123213309972791320) (lf 106115288703129) (lf 106115288703129)) (node (lf 942187) (lf 860280996711710732) (lf 942187) (lf 942187)) (node (lf 17249050869) (lf 9002677715489687502856) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 801717702841630732) (lf 2483134469)) (node (lf 778263) (lf 878304193998700596) (lf 9003074078436385194076) (lf 778263)) (node (lf 47834057990151) (lf 14630469672) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 122608834625572) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476787339) (lf 3408193) (lf 1062930883167944724) (lf 11476787339)) (node (lf 1035927981061849222) (lf 16107724912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 1080969471201968192) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105585) (lf 882810542271004722) (lf 2105585) (lf 2105585))) (node (node (lf 5570224147) (lf 3211625) (lf 1098976173398310948) (lf 5570224147)) (node (lf 102816619602099) (lf 702645107438092312) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029609626) (lf 122609640030271) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1693419988264583272) (lf 1044957722653294666) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268893333) (lf 878297595049787416) (lf 8707746001783609655338) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 7084360458003596869660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 1004413776973873164) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 7231871349203642138632) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 828755799320117260) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 107214598111286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281671176) (lf 8265006131814288850990) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8389501029) (lf 129757338239012) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174300680324) (lf 3342663) (lf 8707664924895688933396) (lf 79174300680324)) (node (lf 102816082649227) (lf 1135030264486920288) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443285653) (lf 9298239982621621616704) (lf 16443285653) (lf 16443285653)) (node (lf 16846315699) (lf 122608835559494) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 3277173) (lf 1098987168514752548) (lf 29139004497941)) (node (lf 134702591025331) (lf 95667712540696) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832853149) (lf 1004396184519131144) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812360888) (lf 1044957723861254236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959660571) (lf 878297595318222876) (lf 1098979476094484530) (lf 3959660571)) (node (lf 16980074653) (lf 1116978477548503068) (lf 16980074653) (lf 16980074653)) (node (lf 15638241477) (lf 105013292859412) (lf 15638241477) (lf 15638241477)) (node (lf 9445859000902036996286) (lf 828760197098258440) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 40133315338247) (lf 3424553) (lf 1044936278015803404) (lf 40133315338247)) (node (lf 15100813465) (lf 981891933633462330) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 113261777895476) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 1004418176765280294) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745222795) (lf 3195219) (lf 9002902902068126203924) (lf 11745222795)) (node (lf 61026049777679) (lf 864770297587630096) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 117661569302606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 1004413780731969604) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876933) (lf 3473789) (lf 6567806593440074252326) (lf 10268876933)) (node (lf 135802102669463) (lf 105563317338136) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 1044940126038065160) (lf 1843297) (lf 1843297)) (node (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 1062958376059502662) (lf 15944730714125)) (node (lf 1581247) (lf 864790088797028392) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 1004410478975811604) (lf 16040911015) (lf 16040911015)) (node (lf 17249018049) (lf 8560172030501967134728) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8560181037701221892104) (lf 155653)) (node (lf 51129237020685) (lf 107214597963816) (lf 1098993770148298834) (lf 51129237020685)) (node (lf 175926223028256) (lf 1008905279020367912) (lf 175926223028256) (lf 175926223028256)) (node (lf 1908841) (lf 1004413777510744084) (lf 1908841) (lf 1908841))) (node (node (lf 40133852274697) (lf 3391789) (lf 8707745985290935238668) (lf 40133852274697)) (node (lf 319523) (lf 12886237248) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 136351522422836) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 1044957720237375526) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 8707908119275567382548) (lf 7600842263877932630150)) (node (lf 11745452175) (lf 810727102596153360) (lf 11745452175) (lf 11745452175)) (node (lf 15101255833) (lf 119861129461846) (lf 15101255833) (lf 15101255833)) (node (lf 136905641205941) (lf 1004423676336767044) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 9002776811174164250662) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 981868287690866712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 1062972116733624328) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889558109) (lf 8559919828922833928200) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1335435) (lf 3457291) (lf 6124985642184786214924) (lf 1335435)) (node (lf 14832345229) (lf 878304193596047406) (lf 8560280150977884684358) (lf 14832345229)) (node (lf 1728707) (lf 1080969471201902632) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 105014769303588) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3473719) (lf 9003056020057410568204) (lf 5033271307)) (node (lf 30239321546759) (lf 136352529055816) (lf 30239321546759) (lf 30239321546759)) (node (lf 131956429406352) (lf 123157516910646) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 945860936517435434) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715085) (lf 3408225) (lf 909820588183601188) (lf 10805715085)) (node (lf 16107700368) (lf 1116971880478736400) (lf 16107700368) (lf 16107700368)) (node (lf 104576584825607806998102042) (lf 8855446081551400173658) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577880279) (lf 1044957722384859206) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 107212047974416) (lf 882806693443436586) (lf 7896026202252887867526)) (node (lf 1116998273120780468) (lf 810733698323644444) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 105015709630476) (lf 1990885) (lf 1990885)) (node (lf 16980484317) (lf 882780298319003656) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 945832893064970252) (lf 9463472261)) (node (lf 1319055) (lf 927848737702264884) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 1080977167783411752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 115455096930340) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 9002758786880050085908) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 1080977173353726030) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832787653) (lf 119859653066816) (lf 14832787653) (lf 14832787653)) (node (lf 7986896947) (lf 1004418177570586674) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 3211631) (lf 120958627840036) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 8043483061248158040088) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605853) (lf 1004379691844468744) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130793) (lf 1099000918181838922) (lf 16712130793) (lf 16712130793))) (node (node (lf 101715631349909) (lf 10939990040) (lf 8117477213021594533930) (lf 101715631349909)) (node (lf 16845856939) (lf 100066027552796) (lf 16845856939) (lf 16845856939)) (node (lf 7852597349) (lf 990868890211549196) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 8707610875103090622472) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 8560054939110678544396) (lf 9597689991)) (node (lf 2214797329) (lf 981884785264377910) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 131953073193006) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 1004396186532397094) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973579) (lf 3195211) (lf 1062950677062189076) (lf 1140973579)) (node (lf 1053944578863022218) (lf 7084234350616960499728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672326) (lf 16107044936) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306159669) (lf 127555697705055) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10182836929063844724740) (lf 3408249) (lf 1098989367538040868) (lf 10182836929063844724740)) (node (lf 16443187381) (lf 6862999526919656341528) (lf 16443187381) (lf 16443187381)) (node (lf 16980353181) (lf 882780300131205128) (lf 16980353181) (lf 16980353181)) (node (lf 8255266907) (lf 1062977062656868447) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361555) (lf 837759151358033948) (lf 9002902918560800620594) (lf 10537361555)) (node (lf 105565599989916) (lf 131951865233436) (lf 105565599989916) (lf 105565599989916)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 8560090965708674318344) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 8707773004689676255240) (lf 286739)) (node (lf 86322065875085) (lf 1597480) (lf 1062977067757174888) (lf 86322065875085)) (node (lf 1581241) (lf 12214255656) (lf 1581241) (lf 1581241)) (node (lf 66527500738633) (lf 1004423673115541524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 79791760605864921497911300) (lf 3440943) (lf 7748542315054057996300) (lf 79791760605864921497911300)) (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 8265123228703135580212) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 1098983323579875366) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 3539287) (lf 801731996492808228) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 8264961079325340647440) (lf 96218744414351) (lf 96218744414351)) (node (lf 2039961) (lf 131956025983066) (lf 2039961) (lf 2039961)) (node (lf 16443547829) (lf 1062957277017636932) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691192343) (lf 107212852977692) (lf 990893084232089638) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 117657945423896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843361) (lf 666609717040283660) (lf 1843361) (lf 1843361)) (node (lf 14020102025499227553884) (lf 6272559592575707807752) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 7453151215494289850380) (lf 7158066364012550996100)) (node (lf 270351) (lf 963877534318641198) (lf 8707854105766852788298) (lf 270351)) (node (lf 11953940559313576148996) (lf 119852807815208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355549880548) (lf 12819300388) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5033385995) (lf 3391803) (lf 101165002162196) (lf 5033385995)) (node (lf 88859811084653856798556166) (lf 14362894422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668972421186) (lf 12482838586) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175177961) (lf 1044957720505810986) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187977) (lf 3514795) (lf 1098971775351734308) (lf 1187977)) (node (lf 32439284424723) (lf 119856431841296) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 14965792804) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 1098987168514957382) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 13087408144) (lf 990893084500525098) (lf 10330320810210796666888)) (node (lf 1116998273120764056) (lf 10469310492) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990887) (lf 882782499154460684) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 990866690986508296) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 1098955282677268492) (lf 13221601413)) (node (lf 1269903) (lf 1008905283517022260) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 1117015860944044072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 122610311200804) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957189) (lf 3260741) (lf 8117333085738890510356) (lf 1140957189)) (node (lf 1400875) (lf 1117010368419266646) (lf 1400875) (lf 1400875)) (node (lf 16443400341) (lf 138551351017536) (lf 16443400341) (lf 16443400341)) (node (lf 16577896691) (lf 1062972119552196658) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3441009) (lf 891820483057057828) (lf 14161207443)) (node (lf 64324987412517) (lf 864774695634141208) (lf 64324987412517) (lf 64324987412517)) (node (lf 12839492374438441861148) (lf 105012487553032) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114409) (lf 1044957723190165586) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416393365) (lf 963877532842246168) (lf 8117513241818613563434) (lf 12416393365)) (node (lf 138001260044443) (lf 8265006121918684200988) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 1044957718492545036) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 7231889363602151653384) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 8707664920497642422284) (lf 11208351879)) (node (lf 6509830161) (lf 1080971125167358006) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 864790089333997620) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 122607895887910) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301723147) (lf 3342667) (lf 7748515297854340235284) (lf 5301723147)) (node (lf 7315218445) (lf 9150269686876188377104) (lf 7315218445) (lf 7315218445)) (node (lf 14430134471) (lf 981902372551442504) (lf 14430134471) (lf 14430134471)) (node (lf 13724936103172250681396) (lf 134152767570015) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10268876947) (lf 3506553) (lf 1098993765584617508) (lf 10268876947)) (node (lf 11437512784544503578646) (lf 8043591147639215128600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778331) (lf 909832137216704520) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 1099008064269221996) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 927848736091652124) (lf 9003074055346641010738) (lf 12550627475)) (node (lf 138550948823196) (lf 8043708243428550230044) (lf 138550948823196) (lf 138550948823196)) (node (lf 7047274535) (lf 860285395295158292) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 909828288926007304) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 9002956938666584981512) (lf 1204357)) (node (lf 14832345243) (lf 119859854393384) (lf 8117459212916736180292) (lf 14832345243)) (node (lf 1597507) (lf 102259413696552) (lf 1597507) (lf 1597507)) (node (lf 62129453998121) (lf 1062954525352886292) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 684626317392527492) (lf 3277107) (lf 8117513225325939146764) (lf 684626317392527492)) (node (lf 6778331173) (lf 1597512) (lf 6778331173) (lf 6778331173)) (node (lf 16175079631) (lf 102266795671606) (lf 16175079631) (lf 16175079631)) (node (lf 70926084186217) (lf 101166478778410) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784712) (lf 3539291) (lf 990883183660941348) (lf 1224996691971784712)) (node (lf 16174817455) (lf 105562780467216) (lf 16174817455) (lf 16174817455)) (node (lf 51133398278219) (lf 136354475212896) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147495) (lf 1098986069003329604) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 107212047712272) (lf 8560172046994641551398) (lf 5838921751)) (node (lf 106115288719513) (lf 136349643374616) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 122604942032908) (lf 942183) (lf 942183)) (node (lf 16980599021) (lf 7305577260705321746440) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2483101701) (lf 3490065) (lf 9002677717688710758412) (lf 2483101701)) (node (lf 778267) (lf 819754099167117364) (lf 8707908153360427843666) (lf 778267)) (node (lf 125357547602052) (lf 138546787188776) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 122608700391460) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3522875) (lf 945837291111481364) (lf 10403029131)) (node (lf 819750800901554310) (lf 15033720928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 12885491776) (lf 14698602707) (lf 14698602707)) (node (lf 17248952553) (lf 1098971775352168490) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812111379) (lf 3309923) (lf 909824986230177828) (lf 1812111379)) (node (lf 92487031301390908245950482) (lf 138548129792016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675210) (lf 107764958093380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122665) (lf 990902975072010314) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1261025489527668744) (lf 878287699444989976) (lf 7305793452179133595690) (lf 1261025489527668744)) (node (lf 11584834533905444192282) (lf 1116978477548240924) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925315) (lf 1004411577950584844) (lf 1925315) (lf 1925315)) (node (lf 1007727) (lf 6272640657369000624136) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 8560036924712169029644) (lf 1006706695)) (node (lf 1564823) (lf 1135014320561684532) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 98967723868206) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194667) (lf 129749620351012) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321394720901) (lf 3211591) (lf 7231925398996240449556) (lf 86321394720901)) (node (lf 3959775243) (lf 1135026965952036954) (lf 3959775243) (lf 3959775243)) (node (lf 2007237) (lf 8855446067257749012544) (lf 2007237) (lf 2007237)) (node (lf 16577880275) (lf 107764488331332) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 3539313) (lf 990900775847247908) (lf 1220629)) (node (lf 1387172460461588500) (lf 1008889885857480728) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 139103322218715) (lf 747672311309844488) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 1098993765584724050) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 9003074050948594499626) (lf 12416393353)) (node (lf 16980123835) (lf 981870486714122268) (lf 16980123835) (lf 16980123835)) (node (lf 6778560549) (lf 1098983321835044876) (lf 6778560549) (lf 6778560549)) (node (lf 1958111) (lf 8560054936911655288840) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 909828289194442764) (lf 13356032135)) (node (lf 12953329821) (lf 864793393975787578) (lf 12953329821) (lf 12953329821)) (node (lf 1053955576127045770) (lf 12080185396) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 1004413778718703654) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 3490127) (lf 7748524305053594992660) (lf 9731956871)) (node (lf 164933992267788) (lf 85771570872336) (lf 164933992267788) (lf 164933992267788)) (node (lf 14430036119) (lf 1080987063388209224) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028083) (lf 1004411581708681284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339658901) (lf 3391869) (lf 1062977062656868388) (lf 99516339658901)) (node (lf 135802102669491) (lf 819738699897421848) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 1004418174752014344) (lf 1827035) (lf 1827035)) (node (lf 16846250203) (lf 6124949611188743929864) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 1008913529384468508) (lf 1062957276547874884) (lf 14698373275)) (node (lf 516155) (lf 95662343831592) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 122607895740436) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 1062950676256882696) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 8707908112678497615880) (lf 1204359)) (node (lf 121506840682637) (lf 136352529055784) (lf 8707908145663846449220) (lf 121506840682637)) (node (lf 680003) (lf 12885426216) (lf 680003) (lf 680003)) (node (lf 108807751456828358694338600) (lf 1099000914557960212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83572548509828) (lf 3424565) (lf 8560280119092047478796) (lf 83572548509828)) (node (lf 1368103) (lf 123151745351715) (lf 1368103) (lf 1368103)) (node (lf 16107962574) (lf 8265006136212335362102) (lf 16107962574) (lf 16107962574)) (node (lf 1657395039200723048) (lf 1004410480452206634) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956873) (lf 3293533) (lf 801734195516096548) (lf 9731956873)) (node (lf 16107700398) (lf 9664266256) (lf 16107700398) (lf 16107700398)) (node (lf 50033349713947) (lf 138555109113976) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429659287) (lf 819744752043212816) (lf 8707908129171172032550) (lf 14429659287)) (node (lf 136902151184565) (lf 9298140881439586730008) (lf 136902151184565) (lf 136902151184565)) (node (lf 876579) (lf 765688908842614796) (lf 876579) (lf 876579)) (node (lf 17249050861) (lf 747672307484622856) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 101164465291276) (lf 4630618117)) (node (lf 778255) (lf 864790095440904244) (lf 9003074085033454960744) (lf 778255)) (node (lf 98531217821735768226848834) (lf 15033172008) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 111063492804644) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3440961) (lf 1098959680723779604) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 16644595832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810643) (lf 1116998268757803072) (lf 1810643) (lf 1810643)) (node (lf 1990771) (lf 882803389875388466) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 3309929) (lf 107764488110116) (lf 3422773267)) (node (lf 133602945179827) (lf 6641530511643681980440) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 122610311200831) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1693423836756623464) (lf 1062960569982378058) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 101715094462601) (lf 878300893584719896) (lf 7453376411968333201450) (lf 101715094462601)) (node (lf 12550824107) (lf 98966515908636) (lf 12550824107) (lf 12550824107)) (node (lf 1597603) (lf 945860934504169484) (lf 1597603) (lf 1597603)) (node (lf 2105595) (lf 7305658325498614562824) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 7231889365801174908940) (lf 2617368583)) (node (lf 2214830105) (lf 13087719478) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 11677532206) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 134153237332004) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 85771571798154) (lf 3424585) (lf 882806691967041556) (lf 85771571798154)) (node (lf 129205167055019) (lf 1117024662070427760) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269451923604) (lf 13825065032) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16309182643) (lf 111063023214666) (lf 16309182643) (lf 16309182643))) (node (node (lf 29138736029701) (lf 3309941) (lf 945866977925742628) (lf 29138736029701)) (node (lf 12148170901) (lf 7600842268271616311320) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766813) (lf 1004400582565707784) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 1062970465587028060) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 810737553593761820) (lf 7305793456577180106802) (lf 6107144219)) (node (lf 12953493661) (lf 113260167282716) (lf 12953493661) (lf 12953493661)) (node (lf 16443613413) (lf 81370236092436) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 7231925392399170682888) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133852209159) (lf 3457321) (lf 1062950676525318156) (lf 40133852209159)) (node (lf 15100813457) (lf 1008908582051905594) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556295) (lf 117659824472116) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 990883183862710310) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 3227987) (lf 8707773011286746021908) (lf 13892706443)) (node (lf 11142328850567594852390) (lf 79169669365776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1843415) (lf 119860592590926) (lf 1843415) (lf 1843415)) (node (lf 139104933028069) (lf 945863686705791044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147957909) (lf 3539325) (lf 828755801064947750) (lf 12147957909)) (node (lf 100617327796375) (lf 8043645190834743672856) (lf 100617327796375) (lf 100617327796375)) (node (lf 70925010313249) (lf 1044909887320743944) (lf 70925010313249) (lf 70925010313249)) (node (lf 2072701) (lf 7305541231908302716936) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 107214061027368) (lf 1098987173078532166) (lf 51129237069845)) (node (lf 1564859) (lf 98960878764072) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 891817739512496148) (lf 16577781959) (lf 16577781959)) (node (lf 17248952545) (lf 8707745983091911983112) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 8707754990291166740488) (lf 90119)) (node (lf 10477894764999764770828) (lf 10939334696) (lf 1044956072177893468) (lf 10477894764999764770828)) (node (lf 175930450911294) (lf 1080962874132037672) (lf 175930450911294) (lf 175930450911294)) (node (lf 66527500755017) (lf 945837291984273428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 40134926016521) (lf 3457325) (lf 8117459182130410602508) (lf 40134926016521)) (node (lf 352291) (lf 13087801408) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 138550545711156) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 1062954526560845862) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 3424599) (lf 9003056024455457079316) (lf 1187857)) (node (lf 16040452267) (lf 98965710602256) (lf 16040452267) (lf 16040452267)) (node (lf 16711868569) (lf 123159664394326) (lf 16711868569) (lf 16711868569)) (node (lf 16712114357) (lf 1044942878508122180) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 3473791) (lf 9002812839971183280166) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1008889885857742872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 1098953083654496264) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727329366109) (lf 8707493781512778776584) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3178765) (lf 6272559594774731063308) (lf 1597579)) (node (lf 8117288054694580748428) (lf 107214061240366) (lf 8707908146763358076998) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1116998268757737512) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 122606955348004) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885804043) (lf 3506487) (lf 9003074034455920082956) (lf 2885804043)) (node (lf 56628540153895) (lf 138551552344136) (lf 56628540153895) (lf 56628540153895)) (node (lf 16107962512) (lf 105565599039546) (lf 16107962512) (lf 16107962512)) (node (lf 16175194345) (lf 945849386612178986) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 3440993) (lf 990885382684229668) (lf 10805715085)) (node (lf 1466419) (lf 1134986279256653840) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 9150666047623862812768) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 1062958376529264710) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 9663963152) (lf 891813892698193962) (lf 1253401)) (node (lf 9150449853405433594008) (lf 819740897712603164) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876163) (lf 101164465774604) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 891787497707962376) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 990868890009763852) (lf 10000343173)) (node (lf 1564833) (lf 963877534721294388) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 1008923970718318632) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 122609640030244) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3178821) (lf 6567806583544469602324) (lf 1155085)) (node (lf 10920940888539839889416) (lf 981902379597906006) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16443482323) (lf 123158187999296) (lf 16443482323) (lf 16443482323)) (node (lf 8255332435) (lf 1004423675128807474) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013707411) (lf 3285391) (lf 127555697704996) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 8264843990133075312664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 860268901815189512) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 990907373118521426) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805780629) (lf 13087473688) (lf 8560199070791429079082) (lf 10805780629)) (node (lf 16845856923) (lf 102265050841116) (lf 16845856923) (lf 16845856923)) (node (lf 7047258181) (lf 1004423672578670604) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 9002758780282980319240) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 9002776796880513089548) (lf 10134560903)) (node (lf 4362346521) (lf 981891933365026870) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 138550143057966) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957302051044) (lf 860285396503117862) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1140973575) (lf 3244363) (lf 1098979474081218580) (lf 1140973575)) (node (lf 8633913991695749628042) (lf 684626313029550096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12617996332616565440534) (lf 16643981384) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867061) (lf 127558315606120) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931262867980292) (lf 3424633) (lf 990907372917112868) (lf 10182836931262867980292)) (node (lf 134702591025301) (lf 7084360455804573614104) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520860) (lf 1004410478170505224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255266875) (lf 1062977070374420584) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361547) (lf 878304192388087836) (lf 8707809056576439468082) (lf 10537361547)) (node (lf 138551351525556) (lf 136349911810076) (lf 138551351525556) (lf 138551351525556)) (node (lf 7449944167) (lf 860280997248581652) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 9002812823478508863496) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 9002920909869565952008) (lf 77978150488493595035746308)) (node (lf 10537361557) (lf 113262784528424) (lf 1099005864776204392) (lf 10537361557)) (node (lf 17248559289) (lf 963870381587218472) (lf 17248559289) (lf 17248559289)) (node (lf 66527500738601) (lf 1044916484390510612) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 8117477196528920117260) (lf 79791760605869319544422404)) (node (lf 1466531) (lf 1008911876090257472) (lf 1466531) (lf 1466531)) (node (lf 13893165199) (lf 8855419039062914973748) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 1098969576328912934) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 3359067) (lf 101166210138148) (lf 10035172900632860393480)) (node (lf 131403384938639) (lf 7084387473004291375120) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950489) (lf 136354072559706) (lf 16711950489) (lf 16711950489)) (node (lf 9298276040563618513076) (lf 1062957271447494724) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838675991) (lf 107214597963811) (lf 1044936279760633894) (lf 5838675991)) (node (lf 106115288719541) (lf 119856968712216) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877)) (node (lf 14020102025498824900700) (lf 6567707497755597504520) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1089541) (lf 3375377) (lf 7748299120674179547148) (lf 1089541)) (node (lf 778273) (lf 1008913530592428078) (lf 8707908148962381332554) (lf 778273)) (node (lf 11953940559313576148996) (lf 123151745351720) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 14966784036) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3440955) (lf 882786895388770324) (lf 5033517067)) (node (lf 88859811120682653817520134) (lf 14630469667) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470404365078690807826) (lf 123157785346106) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175177961) (lf 1062942977796333610) (lf 16175177961) (lf 16175177961))) (node (node (lf 1319057) (lf 3539297) (lf 101167015542820) (lf 1319057)) (node (lf 63225878470707) (lf 123154966773776) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 12818571300) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 1099000917913403462) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1261025489527685140) (lf 1008913528579162128) (lf 1044936280029069354) (lf 1261025489527685140)) (node (lf 1531963) (lf 963856087935942684) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1004410478438940684) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 1044909887320260616) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 6272640659568023879692) (lf 13221666949)) (node (lf 1564827) (lf 1008905279020490804) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 1135030259721961512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 127556167467044) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3293509) (lf 8707628896098669903892) (lf 1946296333)) (node (lf 3959808043) (lf 1135024766928781398) (lf 3959808043) (lf 3959808043)) (node (lf 1810629) (lf 8265069192104676802624) (lf 1810629) (lf 1810629)) (node (lf 16846332147) (lf 1098983324385181746) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 3457393) (lf 1044942872669356068) (lf 12013756563)) (node (lf 64324987412501) (lf 83567715876888) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846287716380) (lf 74773166325768) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136905641238713) (lf 1062964968028889170) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715631349897) (lf 981891931351760920) (lf 8707854088174666743850) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 9150449837458353291292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 1062954524816015372) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 7305676339897124077576) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 9002812825677532119052) (lf 13355835527)) (node (lf 6510092321) (lf 1116992774085738550) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 105565196386356) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 882796792805621798) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3359055) (lf 8117450179329202356244) (lf 5301723143)) (node (lf 7315169293) (lf 9297843639466133225488) (lf 7315169293) (lf 7315169293)) (node (lf 16577650899) (lf 1008926169741606984) (lf 16577650899) (lf 16577650899)) (node (lf 13724918087124272316468) (lf 134155385372788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516339626131) (lf 3539321) (lf 1044956066809085988) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 8264952076524132401176) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778327) (lf 909801897895477256) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 1099008059235991647) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 963877533110681628) (lf 891820490707484740) (lf 14698111123)) (node (lf 138551351476380) (lf 8043744272225569259548) (lf 138551351476380) (lf 138551351476380)) (node (lf 6912794663) (lf 801722103908155412) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 945857085945036808) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 8560280116893024223240) (lf 1335429)) (node (lf 88521223348365) (lf 123151745310760) (lf 8707755023276515573828) (lf 88521223348365)) (node (lf 565315) (lf 12482723880) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 1062930883168428052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79174032212100) (lf 3309875) (lf 8560235083095773691916) (lf 79174032212100)) (node (lf 3557072901) (lf 113262784528456) (lf 3557072901) (lf 3557072901)) (node (lf 15101190289) (lf 8264979114614571089974) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 122607895920682) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971768328) (lf 3178845) (lf 1044926379994693668) (lf 1224996691971768328)) (node (lf 16174669969) (lf 8043645186436697161744) (lf 16174669969) (lf 16174669969)) (node (lf 51133398278171) (lf 138553498501216) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147479) (lf 1099000917779185732) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 878297594512916496) (lf 8560181054193896308774) (lf 10268893331)) (node (lf 136902151184567) (lf 138548666662936) (lf 136902151184567) (lf 136902151184567)) (node (lf 843843) (lf 860278797688422412) (lf 843843) (lf 843843)) (node (lf 16980599005) (lf 8559955857719852957704) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 747674506507878412) (lf 4630585349)) (node (lf 188431) (lf 878301994975412276) (lf 9003074072938827055186) (lf 188431)) (node (lf 1630279) (lf 13825065000) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 108864469516324) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 3350935) (lf 990873288056274964) (lf 11476770955)) (node (lf 1035927981531652258) (lf 15033172035) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430134419) (lf 981890277923422272) (lf 14430134419) (lf 14430134419)) (node (lf 17248952553) (lf 1099000916034355242) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422724115) (lf 3342691) (lf 1044932977064558628) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 8265105194513416765456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 122608834625599) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 1004423676739420234) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 84122774184073) (lf 89620398538776) (lf 7453367404769078444074) (lf 84122774184073)) (node (lf 11585104751532957909034) (lf 95667980976156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925283) (lf 909832137485139980) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 6567788562548890320904) (lf 974959) (lf 974959)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 8707610877302113878028) (lf 1543577607)) (node (lf 1826967) (lf 837769597188259894) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 102266258800686) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501035) (lf 129755190755364) (lf 8389501035) (lf 8389501035))) (node (node (lf 702640716170477700) (lf 3227975) (lf 7305712375291212873748) (lf 702640716170477700)) (node (lf 7181131819) (lf 1080987068958376032) (lf 7181131819) (lf 7181131819)) (node (lf 1613973) (lf 9298167925027583557696) (lf 1613973) (lf 1613973)) (node (lf 16577880243) (lf 122608701341764) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496403) (lf 3178869) (lf 1044943972181000228) (lf 15944596496403)) (node (lf 12416622771) (lf 1080947480969150488) (lf 12416622771) (lf 12416622771)) (node (lf 123709890977949) (lf 1004393985495842824) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018041) (lf 1099000918718709842) (lf 17249018041) (lf 17249018041))) (node (node (lf 6789122479188201341064) (lf 1135014318682636312) (lf 1044936280565940274) (lf 6789122479188201341064)) (node (lf 12550840477) (lf 1008892084880998428) (lf 12550840477) (lf 12550840477)) (node (lf 15906709733) (lf 1098955282677751820) (lf 15906709733) (lf 15906709733)) (node (lf 1958079) (lf 8707628889501600137224) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 945857086213472268) (lf 7305658333200028598407)) (node (lf 10805780625) (lf 107214866546746) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173196812426) (lf 1008905279020531764) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960495) (lf 945860936248999974) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 3539279) (lf 8560181044298291658772) (lf 11745239183)) (node (lf 164933992218636) (lf 8264843985735028801552) (lf 164933992218636) (lf 164933992218636)) (node (lf 16577650839) (lf 1117015860944044104) (lf 16577650839) (lf 16577650839)) (node (lf 16712114419) (lf 909834889686761540) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537345173) (lf 3416479) (lf 1099005860212703268) (lf 10537345173)) (node (lf 101717107859607) (lf 100065759117336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 990866691188293640) (lf 1827031) (lf 1827031)) (node (lf 16846250171) (lf 6272523563778688778248) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 990900782021443654) (lf 8043618171440365453450)) (node (lf 516151) (lf 11677319208) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 882810540257738772) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 1098979473275912200) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 9003056017858387312648) (lf 1335431)) (node (lf 14832378013) (lf 138551552344104) (lf 9003056050843736145988) (lf 14832378013)) (node (lf 1614019) (lf 927847081589604392) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 105014500835364) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 3359031) (lf 8707854071681992327180) (lf 1138699)) (node (lf 30239724216359) (lf 123158389325896) (lf 30239724216359) (lf 30239724216359)) (node (lf 15034073232) (lf 12214403126) (lf 15034073232) (lf 15034073232)) (node (lf 1657395039200706664) (lf 1004411579963850794) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187983) (lf 3342685) (lf 101166478606372) (lf 1187983)) (node (lf 16107552912) (lf 963849490866438160) (lf 16107552912) (lf 16107552912)) (node (lf 67626072694811) (lf 8265105228598277226574) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130791) (lf 990900776048754758) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 878301992559493136) (lf 828760199379959850) (lf 12282159251)) (node (lf 136901614280857) (lf 9150593950447406153752) (lf 136901614280857) (lf 136901614280857)) (node (lf 106994141370981130044981282) (lf 1004396184787566604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050845) (lf 765686706262540296) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 882782497342259212) (lf 2483200005)) (node (lf 86441664369572614215221262) (lf 107214463893556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 16107044904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 111057050353700) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3473729) (lf 6272640663966070390804) (lf 11476885643)) (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728709) (lf 1135012667535720512) (lf 1728709) (lf 1728709)) (node (lf 7852679251) (lf 1004410480989077554) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570256915) (lf 3342697) (lf 108863999754276) (lf 5570256915)) (node (lf 6863008549520194945170) (lf 7084252369413516525592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810525) (lf 127558314950719) (lf 1810525) (lf 1810525)) (node (lf 1693423836756607080) (lf 1062972121162809418) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10268893321) (lf 878301993096364056) (lf 8560181056392919564330) (lf 10268893321)) (node (lf 12550824091) (lf 7896017197248293535772) (lf 12550824091) (lf 12550824091)) (node (lf 8929278100447367282850) (lf 945832893937762316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 7748380183268449107976) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 7305676342096147333132) (lf 2617434119)) (node (lf 2214830097) (lf 927841589735833654) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 1008901980485648430) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 134148203995172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771370446980) (lf 3457353) (lf 891813891221798932) (lf 85771370446980)) (node (lf 837765199679471754) (lf 1135043458626453624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 14362001480) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 122609640865874) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83417800140907063963435012) (lf 3342709) (lf 990902974870536228) (lf 83417800140907063963435012)) (node (lf 16443154611) (lf 7895990173451506008088) (lf 16443154611) (lf 16443154611)) (node (lf 16980386013) (lf 101164197339144) (lf 16980386013) (lf 16980386013)) (node (lf 8389615707) (lf 1062972122370768988) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644171) (lf 878300893853155356) (lf 8560172053591711318066) (lf 3959644171)) (node (lf 16980123829) (lf 117658213859356) (lf 16980123829) (lf 16980123829)) (node (lf 15906676933) (lf 122605478903828) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 7305712368694143107080) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541666164741) (lf 3506473) (lf 1098979473544347660) (lf 22541666164741)) (node (lf 15101075617) (lf 1008913531397734458) (lf 15101075617) (lf 15101075617)) (node (lf 43435743043599) (lf 119858847760436) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 1004423674323501094) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 3277139) (lf 8707809040083765051412) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 9664004112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2040023) (lf 123159127523406) (lf 2040023) (lf 2040023)) (node (lf 16980582645) (lf 945863680263340100) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339626117) (lf 3359103) (lf 7453250308979743342630) (lf 99516339626117)) (node (lf 135801968418983) (lf 8265006119719660945432) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 1044957718224109576) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727732084845) (lf 7453115184498247565320) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237069837) (lf 98966985670696) (lf 1098989372101787722) (lf 51129237069837)) (node (lf 1564855) (lf 12080021544) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927)) (node (lf 17248952513) (lf 9002893888271801679880) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 9002902895471056437256) (lf 155655)) (node (lf 10478164982626875818004) (lf 13086818344) (lf 1062970470687408220) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 864791188308672552) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66527500754985) (lf 1004418175557320724) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 40134926082057) (lf 3359023) (lf 8560181039900245147660) (lf 40134926082057)) (node (lf 417827) (lf 927847087293972544) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 8265069185507607035956) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 1062940778773078054) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 3473751) (lf 9003074038853966594068) (lf 9346855575561)) (node (lf 11745419407) (lf 8264952072126085890064) (lf 11745419407) (lf 11745419407)) (node (lf 2040033) (lf 138552827412566) (lf 2040033) (lf 2040033)) (node (lf 16980549861) (lf 1044942872669577284) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 3506559) (lf 882806693175001126) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 1116976278525247512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 1099000913752653832) (lf 1843421) (lf 1843421)) (node (lf 14020102025499227619436) (lf 9002641686692668473352) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1335443) (lf 3244301) (lf 828743704692031500) (lf 1335443)) (node (lf 270363) (lf 11678277678) (lf 9003056051943247773766) (lf 270363)) (node (lf 1459221259681833026) (lf 589864) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136355080093924) (lf 105015306240036) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033287691) (lf 3522871) (lf 747678904554389524) (lf 5033287691)) (node (lf 56627600613383) (lf 13825761358) (lf 56627600613383) (lf 56627600613383)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1004423674591936554) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187981) (lf 3473761) (lf 1044928579017981988) (lf 1187981)) (node (lf 32439284441139) (lf 113259361976336) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139083) (lf 105012756471820) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781975) (lf 1062958370959122502) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 10939924496) (lf 909828291207708714) (lf 13745439023113)) (node (lf 1116994424628740248) (lf 864776894657396764) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876131) (lf 122607895674892) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 909801896485879816) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 1044912086343516172) (lf 13221568645)) (node (lf 1826977) (lf 981891933230809140) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 1080981565829988392) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 120959097602084) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957195) (lf 3195205) (lf 828755799856988180) (lf 1140957195)) (node (lf 1333122667058085896) (lf 1008923977362178134) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14832787605) (lf 131954281152576) (lf 14832787605) (lf 14832787605)) (node (lf 8255332403) (lf 1044957721042681906) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161191059) (lf 3375473) (lf 129754720993316) (lf 14161191059)) (node (lf 1482805) (lf 9297861658262689251352) (lf 1482805) (lf 1482805)) (node (lf 1567320846489067610) (lf 666607518017028104) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16712130745) (lf 1004423677276291154) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094446217) (lf 927848735823216664) (lf 8707773023381373927466) (lf 101715094446217)) (node (lf 102816351084699) (lf 864776895194464284) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 1044940126306500620) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 6567806576947399835656) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 828760197366693900) (lf 11208302727)) (node (lf 6509830169) (lf 1008913531129298998) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 6863008549512073887796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554573168874) (lf 1004400584578973734) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 3154255887) (lf 3260747) (lf 7305793440084505690132) (lf 3154255887)) (node (lf 2885984269) (lf 83572547584016) (lf 2885984269) (lf 2885984269)) (node (lf 12618104422856248672278) (lf 16912449608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306044981) (lf 129754720993375) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10182836931263069331460) (lf 3449251) (lf 1044950569250865188) (lf 10182836931263069331460)) (node (lf 1098979476296319124) (lf 810731500642664472) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 891817738707189768) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 1099005860212703327) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 107212853280796) (lf 8560280139982768406578) (lf 12550643867)) (node (lf 1135012671697354908) (lf 138548935098396) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7986815079) (lf 765693306889125908) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 882806691161735176) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8560235080896750436360) (lf 1106053)) (node (lf 10537361549) (lf 117653516083240) (lf 1099008063799459948) (lf 10537361549)) (node (lf 1581217) (lf 1008906378532012072) (lf 1581217) (lf 1581217)) (node (lf 66528037642313) (lf 1044957719029415956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760605869320014209028) (lf 3506479) (lf 8560199054298754662412) (lf 79791760605869320014209028)) (node (lf 3557105701) (lf 589859) (lf 3557105701) (lf 3557105701)) (node (lf 16040714383) (lf 8855446060660679245876) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 1099000915765919782) (lf 1974385) (lf 1974385))) (node (node (lf 1224988445433233416) (lf 3440987) (lf 882796790993436708) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 837748700360425488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354475983000) (lf 138553095848026) (lf 136354475983000) (lf 136354475983000)) (node (lf 2023543) (lf 1062972120760156228) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 138551552344099) (lf 1062950678270148646) (lf 3691175955)) (node (lf 101717107974297) (lf 123155503644696) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 105012755988492) (lf 942181) (lf 942181)) (node (lf 139105067245805) (lf 828743704423596040) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 872488965) (lf 3440913) (lf 8117234002149041668108) (lf 872488965)) (node (lf 221207) (lf 1080971124630487086) (lf 9003074068540780544074) (lf 221207)) (node (lf 1459221259480481796) (lf 131948912115752) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 107764957872164) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 3473723) (lf 891794094777729044) (lf 80396297311661228071944203)) (node (lf 100617059360903) (lf 14631329882) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469747699730) (lf 131953878499386) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952557) (lf 1062972119015325738) (lf 17248952557) (lf 17248952557))) (node (node (lf 1204243) (lf 3162467) (lf 882803388063301668) (lf 1204243)) (node (lf 63225610002451) (lf 131951059927056) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003407855771) (lf 122606687084582) (lf 138003407855771) (lf 138003407855771)) (node (lf 2039929) (lf 945866978798223434) (lf 2039929) (lf 2039929))) (node (node (lf 1261021641035644936) (lf 1080971122617221136) (lf 1062950678538584106) (lf 1261021641035644936)) (node (lf 67623924949035) (lf 1008892084880736284) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 891817738975625228) (lf 1892515) (lf 1892515)) (node (lf 1056831) (lf 1062924286098178056) (lf 1056831) (lf 1056831)))) (node (node (node (lf 882786900221427845) (lf 3391773) (lf 6567788564747913576460) (lf 882786900221427845)) (node (lf 1826971) (lf 1008913530995081268) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 1117024657037197352) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 127550328922148) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3342661) (lf 9002776801278559600660) (lf 9887580933094851559428)) (node (lf 3154468875) (lf 1008926176385433690) (lf 3154468875) (lf 3154468875)) (node (lf 2007261) (lf 9150548936441364922432) (lf 2007261) (lf 2007261)) (node (lf 16443662547) (lf 1099000916571226162) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 3482023) (lf 1062957271447273508) (lf 14161240211)) (node (lf 64324987297813) (lf 10200875032) (lf 64324987297813) (lf 64324987297813)) (node (lf 1567320846489067548) (lf 122604673597448) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16712114361) (lf 1062972121699680338) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780617) (lf 1008913529116033048) (lf 9003001993354556440618) (lf 10805780617)) (node (lf 12953542837) (lf 9298023790048298139676) (lf 12953542837) (lf 12953542837)) (node (lf 7852564549) (lf 1062926485121916940) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 7453250292487068925960) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 882806691430170636) (lf 11208417415)) (node (lf 10805813401) (lf 1135007172595253302) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173398212802) (lf 8265006135112823734324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 1004410480183771174) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3440975) (lf 8560172037099036901396) (lf 5301985295)) (node (lf 164929563033612) (lf 7084252365015470014480) (lf 164929563033612) (lf 164929563033612)) (node (lf 14430134423) (lf 1117012562409111624) (lf 14430134423) (lf 14430134423)) (node (lf 13724936101522781798452) (lf 891820491177246788) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312403) (lf 3187075) (lf 1062970465587003428) (lf 10537312403)) (node (lf 101717107957927) (lf 8855247886883911794712) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1004413776705437704) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 5460866824533992112136) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 981870486713819164) (lf 990899682509815876) (lf 12550627467)) (node (lf 1564735) (lf 9150666010240467468316) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1004400583371014164) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 990893082218823688) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8707854069482969071624) (lf 1597573)) (node (lf 10805813397) (lf 123158389325864) (lf 9002902928456405270596) (lf 10805813397)) (node (lf 581699) (lf 1008908577555300392) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 1062972117538930708) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 83572078723204) (lf 3326259) (lf 8707809035685718540300) (lf 83572078723204)) (node (lf 6778429477) (lf 117660831105096) (lf 6778429477) (lf 6778429477)) (node (lf 16174932113) (lf 105565330604086) (lf 16174932113) (lf 16174932113)) (node (lf 1657386792662171752) (lf 882810541734133802) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 3244381) (lf 1062940778772611108) (lf 9731956877)) (node (lf 16174817425) (lf 8265006115321614434320) (lf 16174817425) (lf 16174817425)) (node (lf 67626206978123) (lf 136355548954736) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 1004413780866187334) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 810737552788455440) (lf 8560280133385698639910) (lf 10268893319)) (node (lf 136901614297241) (lf 8043708241229526974488) (lf 136901614297241) (lf 136901614297241)) (node (lf 843811) (lf 1004393985764278284) (lf 843811) (lf 843811)) (node (lf 141304224719085) (lf 8707529810309797806088) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 765688905285795852) (lf 1409392645)) (node (lf 516119) (lf 837768497676632116) (lf 8707908158857985982556) (lf 516119)) (node (lf 47834058006599) (lf 14362001448) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960491) (lf 108858027065380) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 3375425) (lf 1044916484390027284) (lf 13624254603)) (node (lf 1035923583015338118) (lf 15033983072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309248211) (lf 1008911876090298432) (lf 16309248211) (lf 16309248211)) (node (lf 1974505) (lf 122607895986226) (lf 1974505) (lf 1974505))) (node (node (lf 5570207763) (lf 3178857) (lf 1062947375842476068) (lf 5570207763)) (node (lf 92487031319406406267060242) (lf 8265123208911926280208) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956933029675162) (lf 122609103093823) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693423836756623476) (lf 1044946171204460618) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 101715094462613) (lf 107212584583192) (lf 8560172049193664806954) (lf 101715094462613)) (node (lf 11585104751532957909018) (lf 6862999529118679597084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990851) (lf 909804096918732812) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 828753600028393480) (lf 909407) (lf 909407)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 9002758782482003574796) (lf 2617319431)) (node (lf 1564815) (lf 864791194952532022) (lf 1564815) (lf 1564815)) (node (lf 1477237857281687560) (lf 105564793733166) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8389533805) (lf 129749620613156) (lf 8389533805) (lf 8389533805))) (node (node (lf 702640716170477700) (lf 3260743) (lf 8560090972305744085012) (lf 702640716170477700)) (node (lf 58827026554891) (lf 1117015865977405536) (lf 58827026554891) (lf 58827026554891)) (node (lf 2007189) (lf 9150666030031676768320) (lf 2007189) (lf 2007189)) (node (lf 16846315731) (lf 108863999959110) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496389) (lf 3195253) (lf 1062958370958917668) (lf 15944596496389)) (node (lf 101716973740181) (lf 783709902878392344) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 860280996443275272) (lf 16980353243) (lf 16980353243)) (node (lf 16712016057) (lf 1044956066809110620) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269787) (lf 107212853018652) (lf 1062950679075455026) (lf 1269787)) (node (lf 16980074677) (lf 1080949679992668188) (lf 16980074677) (lf 16980074677)) (node (lf 16443580645) (lf 1099000914021089292) (lf 16443580645) (lf 16443580645)) (node (lf 1827007) (lf 9002776794681489833992) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122313) (lf 3375401) (lf 990893082487259148) (lf 1122313)) (node (lf 12953329817) (lf 13087752250) (lf 12953329817) (lf 12953329817)) (node (lf 8634058124478159274122) (lf 1080962874132201524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 945847187588923430) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3162451) (lf 8707754996888236507156) (lf 13892722831)) (node (lf 1433647) (lf 810727101253877776) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 1135043453861691464) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 909834883244310596) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516071190661) (lf 3441021) (lf 1099008059235991588) (lf 99516071190661)) (node (lf 135802102669479) (lf 102264782405656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1004423672310235144) (lf 1827023) (lf 1827023)) (node (lf 16846119099) (lf 828739306377019400) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1044943977549987910) (lf 1286173)) (node (lf 516143) (lf 819754091852234792) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 882786897200971796) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 8117450172732132589576) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 9003074032256896827400) (lf 1597575)) (node (lf 10537312397) (lf 878300895061114926) (lf 9003074065242245660740) (lf 10537312397)) (node (lf 1630403) (lf 963875879145439272) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 91265840758820) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812045835) (lf 3408183) (lf 9003001976861882023948) (lf 1812045835)) (node (lf 25841275035655) (lf 131954482479176) (lf 25841275035655) (lf 25841275035655)) (node (lf 16107815056) (lf 963870381587365942) (lf 16107815056) (lf 16107815056)) (node (lf 132507192107241) (lf 909820588183773226) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940489) (lf 3318163) (lf 882798990016725028) (lf 9731940489)) (node (lf 131954281660560) (lf 981863889644355600) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 8265123242996786741326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 1004423676470984774) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 837759150552727568) (lf 7453286339975785627690) (lf 12282159239)) (node (lf 136902151184537) (lf 9298167903037351002136) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 860285394758287372) (lf 1892581) (lf 1892581)) (node (lf 16980549869) (lf 801715503818375176) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3326229) (lf 891789696731217932) (lf 4630683653)) (node (lf 1319067) (lf 13087703092) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 16643981352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 122609103093796) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3506497) (lf 828753600833699860) (lf 13624369291)) (node (lf 57727112241189) (lf 1008919577168183374) (lf 57727112241189) (lf 57727112241189)) (node (lf 2007251) (lf 113262583201856) (lf 2007251) (lf 2007251)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3178861) (lf 111063023042596) (lf 5570453523)) (node (lf 8929061901273753084066) (lf 702645109585575960) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 860264503768612872) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130805) (lf 1098989372571549770) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416393367) (lf 837759151089598488) (lf 8707755008982864412714) (lf 12416393367)) (node (lf 16845856947) (lf 8264952078723155656732) (lf 16845856947) (lf 16845856947)) (node (lf 1876069) (lf 1004418175020449804) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 8117315064743311228936) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 7453250294686092181516) (lf 4764917767)) (node (lf 4362346525) (lf 927848737836482614) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 117659421818926) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 134155384815652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771571798148) (lf 3490121) (lf 990893083024130068) (lf 85771571798148)) (node (lf 1053944579064422562) (lf 5756068777307456864272) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426781003847) (lf 14630469704) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 122610311954524) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 1044946171204288548) (lf 10182728842672787832836)) (node (lf 134702322573461) (lf 8855220865286147522584) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101304989) (lf 122607895642120) (lf 15101304989) (lf 15101304989)) (node (lf 8389615675) (lf 1099000919389798492) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127819) (lf 819744752848519196) (lf 9002893911361545863218) (lf 6107127819)) (node (lf 16980123805) (lf 119857237147676) (lf 16980123805) (lf 16980123805)) (node (lf 16443547845) (lf 860278798225293332) (lf 16443547845) (lf 16443547845)) (node (lf 8658067553) (lf 7748434226463977652232) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40134925950981) (lf 3522857) (lf 7305793435686459179020) (lf 40134925950981)) (node (lf 8265006124671490523280) (lf 1135014320964337722) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 61028197556239) (lf 123157382692916) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194319) (lf 1044940128051331110) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3293523) (lf 8560280123490093989908) (lf 13892706439)) (node (lf 11142328850567594819598) (lf 1008885487810969616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761433) (lf 136353267253326) (lf 1761433) (lf 1761433)) (node (lf 139104933028021) (lf 1004418178778546244) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312389) (lf 3383707) (lf 8560054953404329705510) (lf 10537312389)) (node (lf 135801968418967) (lf 10201137176) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457348640) (lf 1062954524547579912) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727732084829) (lf 7748263089678137262088) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 18143888187405) (lf 107214463729704) (lf 1044950574619754578) (lf 18143888187405)) (node (lf 1564847) (lf 927840484519739432) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1004411578487455764) (lf 15503777959) (lf 15503777959)) (node (lf 17248821441) (lf 7453376393276635529224) (lf 17248821441) (lf 17248821441)))))))
set_option maxRecDepth 524288 in
private def p34306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b298cc28926314b762ff92dc8b0709ac2c153698fda48f296cc42125b14b6e21092daa5c71b6c97152c788424b1a941c41525054a061469280a57b0fcc95e52d188424b42219c41d08654b162b992c4a63f012c92a524d8ab64932187c3ff061d12462bb849085bb0a2c16e42e185160b8216fc28b05bd14ce2b9853288ef108423b4471884211c2237c42108dd491e1469246870b0ff41c2438987fa0e221c5c3fd07150f361fd83cc85730a2415c42b585120ad215dc28905750b8e14582e2861702e4185433d851a0cf21a0c28d068112e621184b885670a24159444b883e112a27cc57509f10e0e1fe8382870f0ff41c34345851a0d1219fc28d067d0d0e146834285cb0a2c172444d883e1132224c41f0891111620f8444888f107c2234473884211ca23ac42108e914ee2b9853a8a6f15cc29b45358ae614d229cc5730a714906210924081fb107c07e530b85164c2a2ddc5bb263d4a261fe9288a6cf012c92c5269851249a29b2c0452636060a9b1c5d70e194d8609a833325d605929afc1ad26bb2494422c96710894d6e12e80cd248a08c410242b78bfe0ada9acc03f08594d5e0b292f908594d5609b9324a6a716ac386487992ce21e29a8c8a5121324ac48448a192ce22829a7c6ed085a20f44ad534d826a4c929a5c30301720b829a4c6b512b54d1e2fe85f50eb1197632e865f0b794d160f8926c861b1f64186825881fb01cc2ff844c81f303f407c802a885b105421653438b5a007c96953418ad21fb42c0533f8baa189a99ec261125a081c42ac8c310a94b0613692c0a67709d40ea45858ad2161299cc5f50c4d4cde33e867b0b794cd61fe819907054cce492896592ce2592998c5f50c454cbe033932d808a0242995c30105bd4ca6199889111894c9e3de87c50f494c9620a803f02c64be421649b19436274c04089b0a6471fc495d93170b794b062b487ed0b024b0420453218092026a98fc5ad003e0ae211fc23f0492075298ec017003e024298dc01b01214c6603382b8a62f17f42fc87d886670a1c199531584de075295dc7f125754c4e2f480590c36023449d881f923e207a988c0450392025a987c2890bea0ad2986c0e705fd4c2e32680c105c54c263ed86e50f114c1e2e2861a8d0b1a2434285bca60b2c6c0668bd0a60711542e2842ca603342c68c853f1a214bfe1fd86cd0da20f32466c03b085f172c217483d923e233235ac91f10791a9e35a86a70fb14bf62ed879f0e194bee20a820325064ae497cc8cf107f22d441f52f78b5216ac3bc52498bfe492297ac5d50bea037a979c7cb0f8e1f14158838b04a20c3a978c67107ee039c17e52ef92e625d44a452ed8ce2195c34c44078fc2101a2c1c5690fd2160a975c891106d4ba606f87ef0fb11d4e20f85770aea11323a2c7450ea61f62973c30f01760404239489192de2242972c6571a29487e97285d10b9a487a972d14f0b924542971c15109710dae1fa836a885700d4215808925c3206c463523d87e248f296fc03508550ade144807306120ada96ec36f24914b6e05b8470a5b307a40f28470a5af22dc443c97f110d4b56491884f92ea213a95fc717257d498e93188ec81bf1dac3b485bc81b7036c00880dea5a70a2415b52d1816e11ca924c28924914b3e2eb874d0c454b361188110a597076c29052c98ce21a6a963c0b708e94b163b884b70a6d4b0e2ea86410cc94b0645f8929925624a295fc3f5053a19c417f823506d94af63b381e1076d1dd61fd8775257719ec3ec4433809a10ca95cc34d026a059295bc5c705314ad604592b390c6206e4b8881aa563010c957c12101ad4ab609380d8a557231421652a985ee041418e52a78ede1f62952c22301b94a8e3f887a4a5431db43d2529f920625fc420529d900a231294dc6b125331e8c3334427882a109a94bc7850ddd4a56021928aa52707dc0b25291882a10ba947c0d50416085412c528d919225064af8940a517047c06c480f901e256437752898e5606841c35287825602520e0c0b303812386470896f11894a16093849e8383006400880b10242024c0e081b504b14a0e2e7803f085d4a0636c8777068549fe09b8164a4fb098411e858110ae25fc490527b88361af409b84b0a4f3059493bc8671077251441d5275831a1c540d892738e7649c6424892b12d549be1fa818b0e2e0db439d889d12fe2582936c76d0a6d026e05a80d48133026c0078098a4d718843a8c7430ea21f62933c42124cd49a62fa837500de0ae2933c64d018211ca930c0b506020b820a0c14302820962436d26110d949962bb868b0921490e146835f248521d60cc838f03a9205e40b8874a4c725fc4a348d192de2382402c80511a149864b78936a4bf18cc3189122a4bb102c1d5525b8336096247ec80f11f924e62f4843e9013202449c52598bb24952449c80f1125234e40488d2a4af23944af88fa90df25c44375255883a10ca474c6b70c49204e40988e8a4a725bc4364831924e19ae4a788308ccf19ac2d08666a4a3067c0ce802aa49f065c0ca802aa49b1db40f48536a497039c089524980e60ae2204c3f10811491e1ab814506814916066810a86170a2418582dca48705143688340a48307940f48474a47f0dbc1d24429882a10a27b7d23f1ede00bc01990209edf48fc7c480391edd48fe0188037007a3dc291ec26d080d) (ReplayFast.packedGroup 6 0x974419885325e9519e2258490a8cb05ac0bc802aa833506408853e384d64dde9f18112840b4ddc102532b8ad206349958584a8c7176c386546180ae0ab2a2fc0830361517632582e2a8b7056412d8206a8b3098495b54578eba1e2aa2ac8491149514e689854517c951460f1816f0449513e19392bca89b051419e544b8b0251269b68788a88f12e426d53718fbe4dc2a22c423084214d2a21c6d125f9510611a8112a71b4e3410253f1a7e223ba47ac85711e950fe42a8208a87b2114411543b80ae17ac986543987e622a440a83b7030a0c941c354378c3650d640488c6a6270114989802aa8674c4c0485431a6da1602a17c84511761022a16c5fb089550ae4828924a85320c4a03542784c6020408954258812082442988bea8474f9421654218312061c19988931019507e0f181e5005550760c581b0906b184c0428697106a0452a0dc25906f60c3aa0cc66b10b1505e4a38698a7d34fa408954158a120262a09c7230fb1504636a87d8a81f19dc17e540d8c362024431540ba4821242a04c8db08ad501e0738110a80b1f3418754038fbe1602a00c1d927ff1d7c1dc53fd8c860b7a92dc57524b54fee3f093f988121e2c9fbc9591171237646e8926a7eb0b341dc53f392624fc648284e8a7df020c08953eda7161a629f5c26b01064dbe2c2935d0361160e3f4936f0b054f3e3f593cea7d3211441753e785324f9643588cea7c720c42c253e184a207529efc40927bb4e240d853db81de120a9cfc545273d4f663bb853aa73f09840668583273e249c118866b02214f5e21b93d58e32064c27453d383320e1a9cec66f27394f4602480d6a75b10249d68110a79f4ecc4bdd3910d31215642a897aa79b07843b383b8a79706641c453c980ce4b4a97dc26b0fbe15142c08923124e213c33592faa78f089c1dc53c58bea4b4a9e1c1d301314f069d6840890a306340d8410b90a2042a9dfc1e90a714ef60428112a77717fc225539f84c24e7a9dcc26f02ea08929dbc231276b0b9c1dc53878ebe260c33882cd128e221c454938705f91a760f987770a711a5e34e87ab0d2d4ece12f93b18fd610229d7c2cd05f94eb641988bea75709b49d4c7ed274f102445f93a5925216129d1c575096649329d0c40905ea221445e539f8b064b54104539d81d212029cdc66b02254e662eb8626a72f253434d539583b208229c9c0b701b94e464608952a71f200c462538d909e210a9c5d37d0b094e2642488bea70f08c41dc5385a62602529c1c613270319bc34d537f8b024df64948950a6f720d408953798256026217fc67705fd4dde08a88518cd621429bac8fd11954dce3ae851ea6e316049b7c78b26db2564491536b88160fb2998c92f12414cae40a8920a64702040668114a627018c0328258a61b204442d53038baa188a97dc0cd25eb4b3410452ed847a24ca973c1110d3220d641a8952a5bf006404852cb8b9e4d3a95dc5d526614ae60748112a56f1f7c2a28580a5570ee494bc8b312594a3e0a886db068525de4bb8845036149f61449322a4c3173c955430d87fe0c32922c049251d26262b4927c930f114c989442b882a10aa4c2c42125cd260e3ee92ec9303172494b497f84ba49124bec035260525d63b592ba92e70a24995497187ee4c324b7c28925e9101e1f88406885f10542174967882a4b7a4afc03f25f5253e2b592ca9273105c49c492b85024ada48fc03f25712446145926085fb0fdc17e4469883211a2461c269249510ee20b843a8883105c220436d87ea0db2156c28305590aae14182aa85ff0fdc17f4465883211921dac3f307690bee1fb82fa85330a0414c4337850e0cda19ac287066910161f8840488070fc420144af883612ba21ec417087910fe20b843e8887105c22144ab883612aa256c41b095914862b58520890315bc24048579186215a460c8c3118122ce46188b2914f230c453487f918621fa425c8c3109520d64618834847b24ac11e48539256214a479c92b11e5237e4958910906724ac41948b59256237a424c92b1091003645a800c90d722d4435482b916a20aa410c8b51041225e45a88969023247c408491b923e246a414c91f105123fe48f88fe815f253c057494d929e2532478c94f11e123764a788dc911b253c4464885929e221243dc94f10f5226e4b3889a920b259c48248db92ce236a4acc97512e522ae4ba88aa913325d444c488392ea220a497c97f125d20564bf8814921b25fc486490392fe240a476c97f11d922a64bf88a8913b25fc44e4945928a256248cc9451231245e4af891691cb257c472482792be209a33cc9710cf1217e4b7885e900725bc40148f792de23da3dcc9850f71250e4c487b8926b26043dc4933930e1ee2498c9830f7124be4be87b88cf3250c33c459d9262167242fc92f0b39217649a859c90b724cc2ce423d90ba08f242cc85b0479215e42f823c9047216411e481590ae08f2057c823015d003640a800c90232044006480d901a0032405c80b0019201e403800c9007200c00643b387e60eca1dbc3f3076d0ee61f983b88a4715ac291451f8ad6147a271c56d09c5139e2b684e689cb15b427244e98ada13a2241c56f0905118e20c846288cf1064233446188321182258c41b096116062b485808afb15a42be457f8ad215fa9a5c28b26954d162b99344a68309b49a0526d8ae6)) (q (ReplayFast.packedGroup 6 0xd54768550b914220baa7dc51308cd36d66cc94fb1b6954262f48618aa0f019c9384e8b8e5e0ea24c3c34f1be10c864c38e8b0641541610f80dcaa071d2c3104f5187f60ff4a7283450da23d42a80c135026e389ca728e40a9ff4b8421654fd806a10b4970808aa9f316a43344e8585be3a1416e54d7903e36ba190d4d7064253e42e385c51c5d53e678285d31c990c86a6b898706420ffc1fc89078d620c6a478c8f1120d53662cf85a90cc952c61fd83fd028a0d12987c12124e301140e480929ec30634a3e8f25a4e206b2777c7c30fa238d638287589a5b010469682989b5f01640464d6b8b621c326b3c1a5299d34b64318809298d1b0e020942305310c861fd83fd07fe0c843618d2d00360d142d582b49a5b0ff41ff82b28d870ff41ff8e271d920acc36185a907f60ffc00c82e519270ba474846c387fa0ffc15a433187f60ff478894d31d710c861908e4d1ec253641768dc6865f02d4172432186420cbc19894b11ac10cc619894b11afd0cc61988041261e52c43618d67100a113c462842c8d874c3c1fe83ff05660ad4a588051003216a46b38d6b08e6113c23c89388663116c3e583fb0faa0ff41ff83310b52193c15d801905b90cc61fd83ff05d20b7ca588d56865f0c84a588d4a86434c3c1fd83fd07fe0c8416182b3056a38bc71a8e5500a200642d485e3006a11541728e23065e38ec2398479127220144628966865f18cc20a828707f60ff4056842d118a217c4018331065e324a190d30f07f60fe41908eef1c6a3c940208455085a233c435892b068e0d241768dfb29aa36ba190c3ef064238bc6968e5529f21b0c71d54f9806a17a42298059082e0a1c318842d118a233c463880510be2084a7c46c3806a34b42f4845300b2105c14383ef29f6388c31994fd1276216c30c861b0d921b1c36187e30d2224cc484842d118a233c40288210882523404654fd806a114c41e842c864317a42298059261e1f5412b803306423c2ca7e82e910d2218c74b881f101253ec045861909220414347849ea9fb0fec1fc892b068e0d246fa83e305da087c6d443218642114c4b34321806617a4229805907fe0fe446788c71042202404583210c3153ee1fd83ff0c9a030417254f9901224e422086c90d8e1b0c04686190c3619bca4687e329ef242449954f580660d2c49554d7930e535c1ff83fd0b3e0ad2a79c63310bd53c60079254a9df16a423953a5a74a2292a6bc98729ae4952a76c4af29d723f446b540d8b8e503449554e98ade03bc11e54d787fa0ffc00782b2a9872044434530f87fa0ffc2ff807305753a2e1fe83ff261d3a162d48019057539fe32092c69ceb024c734c01901ad377e1ff83f9063135461ff83f90d62049c18f49879aa2377ca6b89869ccb1214933443b8bd210ea730c06908953876056863b08cd365611183e89aa3387401e8987068e0ffc1fc8e691d16174473282992986398417482e706320c6c7428d950d5a047c6a88e7e9ccb39a47458e651c3a174473a803d130e0d1ca6fc86910ce1ad44a294de9cd3261c1b18e68a9bf0594377877b29bd35461618d50a9cf04ac04954d786c239a2a61ce1d29b6535ca6154df83ee0fec1fc83e89ccb1afca6f8e649ceb04dc09a8e751cca53961fd83fd02a3054436d8344a9c7190433054e1808e4952a6fc3fb07fa1aec35e834502a239d2a6ec6ad063552fe1ff83f9297d536e1fd83ff29a153661ff83f9024e0c62a6bc3fb07fe4ff2a6ac21f07c5534e368833ea6a34d44a4854d1816a0b72a67c72f0749533622985e92997016422054c9807a49de0b192770531531e22785e9260d53160209488a9671b2409f84ae96e32db45b5853f16e1319e14c86ed18a3251443349879c3a52cc1fe83ff130e31441fd8c671c3a0b3473082df05ba190c05a94c39d0a0bb46ca5259808e4962a5cc12b063152d63cf83e4864304143478320930f0ff41fc8e690742069470e94b50e5e52e40e5875703a614146ef8e7f1aa200f42e382c3130e300438c8193292253069a884e8a97f1adc19054bd9062524aa5dc50b074152d61fe83f9074639a2a59d4b31cca0ff41fc834b1cd252d474554b9a96639941fd83fd07f238741a4834b1cd2377c74583a1074605d437e83e6a96f072c1d054b58e9e0e8aa59c3fb07fa0cfca2686d11bbe3a2c1a78e1ca9630ff41ff8067056552be1f9875f125d504644e88b6a75b09a49d646d98db25042a56c75f0f1552ae2c3849ca9531c5439a54a78462044aa24c53f0eba4ade3ef826128924adaa52c0e9120e240c478892109061eaca4952b3811a4acc14c54a380ae00d404692e1085152860c687e5293f099ca4ec1ad108a24942c2549b83e61ddc29b544b8fbe512aa4cc0f101e600aaa4bc1d90ebe0edaa4ac7290715524e1358584a9231c640c9836ca91f0b34a00548d831a1c54273548b915624d2a44c5d30859521e0c5871706d952169728d10a907183c62453818c224e023c6c6570f1952060d084f8968f14fc5a3547f84ce06c2a3ec7150e6d51ee0c594768297053c0a58258a8f32e542a28b40a8ef1f949b7c26726dd51d61cc81d4a8e70994203547187f6079c12c541d81065072a37c2cd279951b61dc840928d722ac45c5437a86e10b2a34c64305c14b5e96b82fca82f1d9c0f088a9077118ae49794168c5318a42cf862aa5eb) (ReplayFast.packedGroup 6 0x16a49694df1869e1af409b820324fe20dc47b84b10a22144c173900b1faa37ae32684749ba7161c24d4dcd883604f404f88029b8f07440df82589b6b0eec1a14da9814618c42324da38bd2114c02c843e9b3f0dbc15c4d998bd65182437c5e908a6186a403c86f100d36264808d61907e058a6a8c72b290134fe2d0859f090a1124699c01908e5324e01c80331ef1261e9ba9290844335844c382211a66324c69f8d9f1b1235446e94d3f992637ac69f4c9387f60fe46d194db1a7e0d1ca5a8c929a7f174c0208d3f0ba601046f84d33930e35841108d331b3e36246a88da91ba535461a481350ba6010420a832107f60ffc35f8d511b9a34fc14c82e91b3236d416e8631013a4a4415193289aa31afc1a4813506420ffc1fc8e5b057e53746e34d33930e08846a88d329bcb377c39b4d33a9b634cc6f282e91c2537ee4978df592c21cea699cda91bd6536c6fa8d331d620ba47b54d33826a1afc19083ff07f234cc72d4df59d220ba47644deb9c8237ac1a78ecc9927324c70983491d91324e64982e91bc9324e1a48c929b530d8c1fd83fd07f20f9437e83a29ac3261c1108eb91b5237d476894db1d2e35841748f0a9ac304d41a483211d463c4435f8e5b057e0af47828d61023e37ea751c3fb07f20d8ca5a4e758ba21afc14c83331122218216ac2d505a60a8a72dc03d0ba2537c14c42a385060a8c152930c9cab097ca124e4d824e036a720c34b0692386271dc79f1c4538be09f86c90961389ea7489329c47176c32086689be30c841ff83f9053234ce15f8d330631377e460896c9bb30cd444b885c9b2b09942044d8f8fce1cdc4b688c1081135163f38408930f08847138e2f1c56363c1fd83f9130e3514a6a8dd89a8b261c09a8d9512b6377c72d86bf069a35126efc03f026a0fec1fe83f907ca0f8c6ef81f7119e20fc0af81a50741365601f83fb07f21ad441e8d951cb60f946efc79f085e39526cac3fb07f2247c0fb83e2930f0fec1fc834706c20d8c6ec8e5b026a00fc35f8d4512b61ad40b281f7130e0fa26a2c5cf007e0fec1fc86ef0ef60fa40fb8331866205924c3ce5b0d7e173c01f83470ef61bbc4c3895a80b70a0c052805b0019216628984b0866320ec4659290815f02bc42c42e5902e233a110c3fb07fa0b946c782211cb61b441a2832f80260084956422185ca0cc46c78ddf068e38bc11094b11bb20fec1fe8345002604bc0108d45007e20ec1974d4591964a0a197c16503ee0372110d4e51c821af41a384150b62168c1978e231b2a39541108d450dde255447b84b10a224b1c71d863b1be1391e40188368443365472a94e52a0237642d885a31c821af41a3841504421bbc6a2c77b1a8908864aa8049065e388c3e5824d1be218ec71d80b71cfe14dc11080dc9be30c84141885f0bd639346ddc6ad0cc936566ca835b1bb13656a728e410d7a0d1c6dd895b0dde1dec1fd83f90f0a36547234ddfa9ca0fec1fe944d067e1b441fd83f907c6088c26d4dbb907a4a0a198c2e50662173c717433185ca396c1fd83fd0da20d7419f42e5864a0b942e985d106610b961728dde9af3004c01080d89aaf006406c4d2783ee036a290c0431ce90fbe00980d78042035a172c521008237c417294e51af2049c6938dbb1b12368c1f78d571ba535fe2b684ae87df0d3c1f782989af334cc6e38d791b45355e1fd83fd1aad35e61fd83fd07fe0fe418d86ad1b9a0ba46cc835505ba008419e4d578da20d6419f4d33a9b60c8415e83ff07f2047c18d8d791aae1ab41748d7e8a4337c417294e5064a0c847828d331b523bec6fa803d1d4652fc79f83ef05320af477a43ef8d7a04dc20d832105060fbc430886910ce23dc35a8945095e12c493f81630dda1bbc38a818d0eba150c0ed825b0fb61cec93a896b00ae237c11e8803014e148279fc3250663543c1984ef5823e3582751c347069e0cc26fdc3ff07f21ab418f4df187f60ff41ad944c9a8b168c2d88668865f0fec1ff832e85cb0c841fd83fd057e3bd402082e5289a0d1c4958d3f90d2261e41e929085cb3bd41728d890082105419085eb057e0ff41fc89871a8a015c22a897d119e231c410886b101202344959307034a0d1c39783a51be1261e1fd83fd0086261c70c86d1068a0084945498787f60ff46fd8347130e0cf400d8043024234fa6fdc04300820c8415f892b10d220f4216844f1bf637c409080691a7f074c04942e59dea010419082bf05ca24ac434883d2506010419082bf125621a441e86b5082a53941fd83fd1d4636ec6e981370da225f40b183451a7e0694009801b29cd3a8e0208321057e24ac434883d0d6a3cfca6d841529ca0fec1fe8ea31d6204dc368816512fa0d140fb8d57002600849574f3f80820c8415f892b10d21ad479f8f51025e05940fb950c9e7f21a435a83210bd60fec1fe813702ca07dc79f83452a1b004c010812701ad3cfe35d86d11e7d0b96a7283fb07fa0ffc1fc8347069e0cf419f80210b621b441728eb105d20f947b587a309b53cfe20a83210506218447b885f096218cc31d85111ed639fc79f4ef5864a0fec1fe8ef5068e5134198834f1be93bd6a728efb083636a419085eb057e0a0c1fd83fd07fe543419e944d067e04bc0108df50d7616c401e82e512563a5c43088f710be12c4319863b0a223c2c73f8ef4aa1f3c441ac8ed0aa1b))) (q (q (ReplayFast.packedGroup 6 0x372c0248e7f03063ce40a381451e963b1c289834b16d52cee7728b9b16c639447ac857116762d442a08b6d051e2d4a5a8c57316d60a3c5a84b3b96760d2c1738ec71d56102ca6ac3bb07c52d962a08b8c96c73944a6a8ec7043e372c1ef83d917362d8c1a584d71ed12d8e2b8857316da2dac5b18b6503c21d9c3f6826d05ce51b2a6ac21f1b960f7c1ec8b9b0ef605141a186bb0da23da472885d10072535439786e912b620f494894dd89aa3c22a6ac3ab1dc94d2615e94a297373b945cd83470ef60d543cf83611d8e3da47078e51026a1afc2e8803d02c62e7e9a486ee97371f243e083630f492e6629f8b9496872d0c5cf8b990a8a2e6a5cfc5410a862e7aa63c5730aee4b6c9338fe11b963aac1758f64a81f03bca0754b58aea15cc681853f1a0d52c60208e50a5af4be40af4c5f904e522c35885750aee33e42b88d051eca049c18b83151b96330462f82eb247b1fb491e80ef0cee4b5aa45c5770ae21272413c5710aee126a40ec82710394e5e9cb8408a9034df434d54258ece522ca2753f9845216129cbd39711794fde9fb8788a777111c2229329801e167c92a52ff828e12e2957c36f07414a9e1a48da09f1b3e346e552578aea15cc0978137026a36fc6d086db09713ffe21192e29fa304ac9974f8d9fa217147ff8f8d1b4e364c15f82c31b2e350c20581d324ae0e841d5836f0e5e1d3c6d08dd706961afc9a75257868e0d841b183551b1a375c6d081350d7e10b49a788c50e5e22441d4836906653e367ff8fd10b8a10b446288cf118e23dc43588091f1a1cbc92b92a71b1a4abc6eb8d9325d70d3c14c52af848e093c2b985770f3e4bf426785b10d9e1b446e282251b7e368471785131b7211dc06092ff07d54a9e1a382991b25495e92b83611b4d495e7e88fff0b8a10b446388091f1a1cbc467882124ae49746d3500da01a36ca92bc5750aee06940e48d431b5e02346d98057201b03f46cb4fff8082364a7f0c5730aee3f5e320846e9fa315d42bb8455089e350c6d98fc780d2111a7c6c5c50aea15dca638db301fa365c2f5861b08aa111c0348d429f171c540c687e7081222ec422890512ca06c47a8c4e908a61cea788c7e10eba4fe26a5c6c70ebe0cd25a3c07327752d0e5a18b47168925de3f892a692bb04d435f834d02c64bac19a44738b1604a425142a7a86a18620c4c343068a0e241c783910a1d0176023804d005a004c00884a71e221af40c482a71f12353c6a5813712ba0d1c79f8fa1099a3eac1018977067a0d0c1b78f9b00ba3e9c23984750a2212c4480883f02be069424284871aa21b643aa85890a1d01761418047009a3e242668fab040604dc35e802d0836028c2899425120223ec41f800d122e057c02e8df18a9a15243c1936e92ef3eac25383bb29363e7423a8fa70a2618ec258925728992576023804d1f1200b44ae86b524fe080c7a8495d808e25747d786bd12b626047a8495d808e01347c481370d7a10c4016801112ba3e9c23a85110962240441f927f04063eac2ab866892bb011c0268f89005a4032153c2e712ba00b41538f1112ee06242188047002237c47648fd692bb00b41538f110ba225dc1a781890d7a10c4023801105da0b9c4ae8df185da0d3c2e886bd040637c40b286690d6a1dec4ad86ee9d730eb4171495d9d723f5c17183ad066a22444aa86ef0ef619a44ae4f0580c20aaa75cc4cd1fc125de0c48431008e01341768e5b1f2d0a9e0c48047009a004409f81371f1a0b9c7648f8a8313011c0268189026e0a9a0c4c047009a0624153cf8905da3e5c17386431f1506267888f05008e00b40c4834d054e40347d342a785da00b47888189069a011c00882e7054e37c44aec4cd202d0a9e7828047005a190c7e7928b25363f420ffc6b10ccd06260c494810ba20d3c02392af265216a431686bd0862106c480895d10ba12bc376872f03fe17a417386272036190c7e941ff801e16a426e844b069e3c14023802d1ffe4a2ca584189805a52042e8834f008e4abc994862d0d7a106c41f886b24fe058c14c81ff04060b9c064800d03120a9c2ce894511fa1bbc37684b10eba1f6c4bb878a854f16a42188047001e0a9ca5a8fc70c863ae480b4fc79f8e367c7d94eb99d723f0ca5fc30125a552d67f78fc91d723fcaa58c4cd200152060238f050c5a1af47d3942511f623947a8944d814653eaa12c0470962144c7a8532985020a147d786431f394abe175802d1e0a16c4023801305da3e9c7ce8f9f07760d0c1a3900da5163d427eac8ab076d3c1678280470c8219347ea4fd7899a3f427eac2ed1ed70b9c7ea4f05808e19343208f049ea313347d54f3f9e7e0d2c1a68f889e7f3e341a78f9e9e0b3c147d74f11808e3ec478882ed203d3c460238f3f201a3ec4008864108ea14447a888f71c5e3c427a8c011008e3ec40268f99026e00b47b588371ea2059279fc047009a3e640168fd71e7e4a2e05181370406144c0b2883711a223dc23390198b3212c2805c6c50d920eda7ebc0471f6201347cc80111ed70d24788cf111fc93d461018f3f899a4062788c2ed05ce407c7eb86431d913c2e47b88369e0b0bac7ce48ff91fe225277dc4af000e110277ad4eb09553b4620583e49d930eec1714eb98f463a8a758c76d0a653a8e32186689d2f190c3324e91860251a272dc6b10cc9390632084729c27) (ReplayFast.packedGroup 6 0x383c0fd814709a23d6428994c71e7107ee0a38f690b9e4a444658945118a224446780011a7a15d42b385731e96108c9718ec703f6130470741fb8d7e20fc2e78415069a247c09a86ef0dda096c0ed8d4b066a0ccc2a1851f0316243c48988a11166215ca43805b2801051e7b485cf2522232c4a288cf107e23144488415000234f42ba8573028e3d2c21192e31d8e0a1c35f84bb1eb21304707834d123e04d4376825b03f60ccc26285450ddd13162b885750ace15cc2bb8d211a3e064ca4680ed02bb241441141479ed2173c94888c511ee1af425881371c1e051c2688f58828f00047b485cf2522232c4a286bd118a23dc25584b1026e383c097818d1c5e3b1c48c81a5028e01dc022815d068e060c0fb8df082bb00042b885730dde1bb43c1835b1916099c93a41478b9e4a4446288f70d7a12c409b8e0f1c5e3b1c25588cb128a00042b88573028e1bb41ad94a11915051e6be85cf2522231447b86bd096204dc0978001095606344658919028e1e0c1a38e0f000206942b885750ae615dca4f854919da07dc22881831e46003c2234147923225142e7854729421ba2000d4c71e72057431894ab1e1213147ac8a9b1e96144c00081471ed21af425880090006119c550c8e1085d051e54d8f4b098a3d64a638f390a2652ac784815d000238bc76381471c1e0d7c5508e50800318c447d88fd11ca232c2338001085d2a860a38e0f29563c242628f5915363d2ca638f390a2605743188041085e231446888f708ce38bc0568ec71d561b440a28db4828f52ac78484c51eb22a6c7a594c71e72144c0ae8631028e00fc09b842f118a233c46888f7107e119c71784b102be058c0568ec70d7607dc1a38eab07760f8c19f83931dc92a6e0ae94ab1e1215d42b9842325c63b1c2608e0f007e04d421788cf107e058c1a48e50898b540426280090002544c467883f02c6133c5b88f68898b544c467883f29563c242688e0f007e317ca638f3902ba18c446288d108ce13147a584a902be146c232853d0832051c69e85710a1653746be928b1e46138421b805908fa003454d8aa10fca2622945c5750aee03f42238e8300a20a0c00644c5a9563c2401f9513119e20fc2ba857308464b8c2628ec725163da2a8ac0690ea5544e0ae94ab1e1210bc01f950189a2383aa7cc057100552ae25e8f4b09a63da4a638f3902ba19443e487c10ae613347ac87a50a261e146874f658c62144c230480f8aea15dc7e3415d82ba203c2698f08901f057426b8e0f007e203c94885d31ca1203e0ae84bf1e96531c79c84cf1eb2144c26b8e0f007e04dc0a3850b1eca231446788f7107e12c40b186bb068e4bf20aed5011eb213440ae44c7901e232a0aed5011eb212ec7b284c71b963da47078b712a023d642668f090b9e15d42bb8f4b026e52ac0908d7d264a0574228877b1e4611142cf94f8aa03131c6e58f652a023c24a87c5dd263d540629e8147084a5404a87551198fe2eec2a08c7caa1f3c247b485750ae6383c26d803f2506108c97188cf1d8e20fc945c135069a058a263c4c7251612fc7a5528b899e134c26b8f59298e3ce42898147018a093c9dc8f090076028c20c8c5f0aea15cc2bb8e0f040604dc4f78beb02be2f4c41b843710063c8c0288446898f4a2c7ac84d11ed215d42b98e0f006e543c21192e30986131c7638f09026a3584941550f9ed2383c01b8f4b026e13347849283119e20fc5b88162a9bb051c0e98ee4a5174a2c01b803b29ba383a945cf692516051ca80c1cb1dc94a2e29e80c5298e3ce42ba8247049e15cc707822504065404784841d1ca217441a7928b02ce3d2c35a92e312b63b1c35f895d0dde0eb4772877b08160fa2a80c20312be4a0c76388cf16a220fc7a5813702bd53ee2ba85730aee11c4237802129d716c425c4d619ac2233aa6fc5730aee03043268476a5af1b441a14b9b8f4a1e145f34b638ef61592263c5750ae64b8c2638ec7069a383a0a3cb630ef6051c2b885730aca07dc26884cd0976133c7078f091e963da401f9283026e4b5a5b1c571171e051c5ca8563168209842b98b8d03b62e6c7b2853d0f423da4268857f1c1e24844918b631152213c1a682091d8e4af45bb82eb07763aaa076c0eb01da200a5cdcb950f46051a5b1cf69028e05760ae8b43899a3c220aec5750ae600fc2e79283119e232c41f894502c61bbc09781370d7612e47a5414782ba3d642b88573028e2d0c772836316c62e6ca6f8f6529d6087c7078e5105d20d2475583bb1d8d53ae6e582ed1ca1537e0a3815d0bb63944a6f8dcb05ce3a8c75554e58d62198aa6fcf590ae215cc0a38b431dca05741b18e5116c6087c73f8e0f1e720d247638b511e96144c5c64b9b86c63b420aecf590ae215cc0a38b431dca3da40ae8e0f17362d8c10f8dcb1ca20d2c76382e71d563a2e20583bb07c92e6e0ae8e0f1eb215c42b9814703022d0a0aecf691eb215c42b98147168607dc7728b9b068e0d541ed8ec71ca204d435f803d0ba2057441b86b51122256c19986ed06d23a2a5cdcf59028e3da45b18b71869e39425b1c5710ae62dc20a3ce5116c6051a5b6c5710aea2dae397850e828f051c7078b9b1ed20d3c5b44b638aea15c437e850e96a315d42b98ffe967715d42b98577088a111c2d4801908ed051e26b8b9b16c639447ac87c90f8215cc7b487a51676)) (q (ReplayFast.packedGroup 6 0x11ee2f4805908f6204c22048f5807651344709290903b13046b981fd83924de209ecbed1686062401d80010b8a10542608591027a3cc47aa80a30c6218d431c8f4f2522231446788cb1056251448c81fd1ae6203c78d844f11ea018440e8e7891eb13044078f1b100a3cc40518f550b3616644018939025e11746be41fd898215c42bb81fd020a1ac425148138c360234398873329ee52320fec7630076171494888cf10562e5c22a88c7101234e42b380cf03fa39141618e0f29fa1cc4399805525d91d8e22a85c500a6041ca7e81ab8586391209ec59917da2d0c0c4803b000217142b39291118a233c47b882b102634dc7a181ab1ade11543b184b10012001c09c813d16da19cc5cb88f5020e53f41618e3e91eb23d42404b978076080408480ce96db15cc2bb8ce88ec7115469b803b0b8a4a444638809118a494c40285910aea159c2bb87630a2a2db46d18f1701fa39cc02b82c11b320aaca51861b29fa186438b867103161ccc083810925d92db622a8d370ace2db433987630076171494888cb128a166429f86e90e621ccc497893312422e5c115858483572d0c4098f4317da062401d80010b8a4a4446589450b3215c42ba81c90356203c78b844f16da14fc5b586e8972f23cc2404b6d8ae23382425c84b1285216e2548439100520760e487c10ae215d43e7850f1a961d620d5c1c900ee00ec2e29291119624644a288cf1056231447b85710ae615dc25584b1001204bc0c88b6d1a3e2e5c13381ab108221146748903124a113c2c287a909d1204e5f68b43031200ec00085c52522231447b92530b3216443e085710aea1f3c051863b0a262cec25584b1000e04bc4098eb51d9e397c40e8d870392143c3ac83571a963a3c15f82ad07760da419e481d918e202446788210076171422a82c31c1e186440e808d0fc63d82409c59916862fb40c4803b0002171494888c511ee144c25884ab025e001c46880a308c62cec31d88c71012232c48c8945119e20ac3168591102635f46e58df11c1e356c6ac885b077600441714e0f8b8a1154161861a9be300043e087cf0ae6072c3ac8d5f08aa33ba6e5c5c52522233c4108dcb034a072c6af8455058602326e5c5710ae63424a508b8c9afb028c5b6c5710aea01dc02281c916d6216e37486ed0f060d1c0c181f7019e152407493e2902716645a18bed031200ec00085c52522231447b8513096204f42558191025e23440518463119624644a288cf1056159c40980450392216c37486ed0f060d1c0c181f7019e1524074826b0b0a2484695881490b707245b6481396862fb40c480010a2615cc6a7845519bd06262b885751df206243978d7c8017144c20c944d11ce204c47e885b001612c2698c5750aee17ac2f489579cde03f4779481d8402042440e80ce83133c542608eff0d7a00042e18d310ace06246e58ebd1c660a046f885910c763a6c70789571012186c15f82c31cde359476a806706de0c041594e0f8dd21bb43bd83471d163b526f8c5130d7a170c20c944d11ce204c4a288fd10b61ba425584b10bca179c2f4877f0f0606449f94dcb8d7a2cec47b89550dda0d2c719418989823bfc00080a30f821f3c6e5875903123bcc22985e91aca352c737828300c237c475e8e511bd137c66a58e6f008a072c051814506ae060c0fb8df1067a383c728c0391c65383e1b48099020a38cc06782bf104a494c156418989823bfc05182550ae215d43e7857701fa11142238e6f0b56014400d8069050635940178de91d7a06246f8c3bb1c660b9c74d4de988322cec09f880a9b9715c42ba8d7d8a1e072c76a45198a32145c9764d4b808a071c69ec067012d34862ba85771d1e03f47964c8b828a0d0a5f6cb4300023d7c5f684d51e06170c94888c710122fac690872f1a7a35dc22a8c8b0c3534f678185710aee34f4347812b094534f65f58617089e3c7c03493109a4315c42ba8edf0396143a676c5710aee53f430c81050d1e1282645c2c31c95317e6bb880f1e3d2fb601d84d51e052fae2ba85770bd617a473e80fd1e3d2f4e3cf8ea296e3190c3314b4389ae2a6c70b85db0f3e37741738ea31bd12cee2898e2e95370bb46ee435f8da205141af8342828f004c98d4001828e00042b88575034a143c3a78ee493df15cc2bb92da8e6b1cd44b28930921f0484048481d903a022a459c6bd173e49fa262c1210939051e0a3846f8ae215dc093849c828f051c78484c5101e3c8c6e58575048e093c2b98577099a12f426a8f591e96383c112820308de3ce42898beb17da10dc5e9446f8ae615dc23785a129c113160a38f09098a3ce42668f591b96091c12784d51c1e089410185750aee2f6c5ee8b3b17a210dc79144c59b9635f401781471e123da40008247049e15cc20c80a3098a3d6425e84d51e96383c11286bd0a2604dc10189ef17a612c403d880b91fa2032262c147168507ee40588e51b51051ea588f690b9e4a44465894503f61af4262814716e21bb20a3c0011ed207ec35e85cf2522231447b84c5026e12bc0a984a7028e10942b8871509b614f445986e502b2243c13387e50b02244e999873a921f34542b18be0916714f400086bd0b9e4a4446288f7026e12bc38a818d11962514467883f11a234f42b3927f0dde096c3ae87db0e76076c4b5896111be08f4497894f014e11fc31a8464898b) (q (ReplayFast.packedGroup 6 0x178c73885170692023c41c8e8a80ab03ac1a385e90bd6180c75a80551a42057402f8be91b96145c0e580490696023c0a28d2882bb17a42f5805502c63482047c5750aee3b1a02ac5e90bd622946988455006a34bc2f3858d0b2616542cb85750ace15dc26b8813099e12fc2168beb1d5e231409b88f7095e12c4289851508f6537c02a81a9034e13a4485885700a6200c052885a80ab023c2f585e9097e3abc2678beb0b263ad426b8813026e22946988455006a163421688c511ee12c428a84af119e208441f874f1a5e179c2b8856702be150402a86071739023e2f585e9097e3abc2678beb0b263ad426b8813026e22946988455006a163421688c511ee12c428a84af119e208441f874f1a5e179c2b88567034a057c0fb80550c0e06aa02ac08f011a097402a805302ba13a2452c603114a17a42f5816309a634820b1c0eb069e145a075c5e90bd6178c3018eb501d634c46338e710e6635540b188a589aa2fa2399c1d3008e34f20b1c5e90bd6229469080eb1a6234bc2f385e50b1a164c2b380310a2e1824430886910ce23dc35a894502c612f47574163826e12bc0b184b10dda1bbc0c687330eba4fca633c5750aee1112452c0eb09a634c2304c2c3053103ae633803f0bd217ac75a8d2f0bce16342c985950b2e178c2ba85670aee1824690874f1e4610b446288cf11ee20fc75f80fd0ea6203c0288d55114a399c5a883591d5e04dc25884af264a059440181db031a13a40d48c8701d6057275fcc67007e163475a85e90bd61824690874f1e4610b446288910bce164c2f18e711e624c646aa88a51d7e1b441ac834100360ae2452c03f085a231447b8891026a4c9419981a706da229425f89091d5e13a42574f3186d20dbc75f813506653c8e2f485eb1d6a11541008d548c13319c01f86090a2d34d601f842d118a224409a8333290e4c92697c5750aee34d407e8d2e8c1316342c9860898cf17a42f5858d0b26180c5f4851709ae010469086098c124d3c216860727cd18262c685930c0a18246334c5198a20a6241cc0671b3d206e40d88389e1300f40b14ee5919225064a0865a9d8f3afc07e8e669d6b17ac2f48e8a9d5f15d42bb8e7901fa3c6a6b4c60319d9321e2b88577190e133c2a08bea9aab15d42bb8d6901fa3552755cbe900be372c1a38e8b1d5639c41b7840b296d3aae024875300325412745c5750aee3b6407e8e6a9ca302d4a824df1858653d26e5c5750aee40326dcc01901b934e65f481cb1a71367692988189afb0afc1618d549a970eec16f4d3997d2017c69c8f8d09aa36b269cc357028a34de0248d29843e060a28bc5750aee145a68fc6b1063933b626b8be891b3208446c4ceb80ae4aca31acbe900be2db431a41c7838e047c9974ce986de0cfa5b6c5710aee1ac45b64bed8ef6199a5f4c05f08de36325cbc5730aee02dc23b4b6d824e12825b1cd9d29be36e25a1c2850b8253ca547d42f0359207679e85131e9d18d67c684d91b59017e02f8fe1103a18d402f94df12630bac71248f5a86a4c1a42dce9d01fa398a374c7850dd1212ea1a842c903b18d472c47638042060a31ac05f0c6a537c31cc2ed05ce3aba31acfe100bd166e22a89668af707dc5b1413d8bd6015c16082aa80bf017c268813c8a33190c17145178bd617a4233ce2101fa38e209ec05f1c06119c09e44e388160c8a233c4cd1bf200ec00085c5089e10b4463880911962514467882b0146204c2b885730aee133c25d8e1b1c0e1af423386170dd21a3c3bd84a10aca04140fb80ce88cf37e401d85c5089e10b446288050146106440985730e5e37cc1008d4900b2368c2208cdf151e216a100c5710aea074c287413d9bfe04f46fc8a9b1c2e06462ee81898aea15dca788446827b00046ff8189007617142bb857501fa378c4099291118e202409e880f1a92015c67641898aea15dc22a844700d2352209ec2bf1bb9017e06280010aea091c12785670aee2d0c09e8e0b1c0634a41128e1b0832028c2e181891bf200ec94888c5119e231c92988d1104220ac404881300be119c2cd86350c7206446ff80fd101e378c6a4805708aa2e5c1608803260e0234156818f0e621ccc42581ac8323386c7058df90b8600ec94888c511a2028c0628247049e089402f84670c7218d42cd859908c610642ba8573089e11f41008ceb0b8600ec94888c5087206444014201894e136a0c8c1910b8600ec94888cb1232251469485750ace15cc703842325c637bc09d82010e2a1462100c4e71216241442b8931040215ec2a4405f9026170c01d9291119625144628805083234a42ba85670ae6144c28b8e0708464b8c6f782870d7e1d8c398873310be18d422e89331212207427184e7089e017c21f481d8ae215d42bb8d1d0a822fa2409c5750aee17ac2f48de301fa37fa3b1c6bf0a331bb41a58ddc83572f642a08cf4831315d42b98577097a381c28981891bfe340c67d843719bd06262ba8577277504f626a8bed168600042608189082a171401d813d03563cc47a186bd2522231423d885f050238fa23dc5750aee17ac2f48e7301fa3c5a0d5c03b0002171420a84c10aea159c2bb80a311ea34e47aa881d08aa25f43b188c5119e231c402925311a22084415880908ce11945cb8517035611ec78d80fd1cf217ac02b8d990556528c30d86190e2e19c40c587330a31) (ReplayFast.packedGroup 6 0xa0417682e91b5a3a6c05a830112220b7431683ad07763af436483491bb11b1610184cf1e0518d605784d31c663b54161874f0c6a3592057c813015e023c22785c50b2a180c36288390e9e135c5f4803f026e10b4467883f06c6133c4858957075606940e9932502be243c16183491ab5255e2058838921f364c1018e4a92170d8c23d48399c5a02bc6d3883905da3ba241cc5db0f3e539432182e71d291b16057808f089e171402a86c5008220e46d3842d118e202417682e70c323ba474a868f10b7176c321851690731b1402080af011e113c2e285950c061d3c26b8be9085a233c4358299068e0d2441c885b05da242c6ad94431b05242e1a381d324b9216e23d8da090731b1402085c5011e113c30184d717d210b4467886b05320d1c46388091042231440280af10711b160578d931c5a023c22780550b8a180c02f8037085a231c404861b0c321f8c39788cf1042231447b8805102604dc36f85671a5608046a780591b4636bc22094fd0cde069c0d484df28fa03a44b0896d10ae24bc28e86c5096120e602a861b0c321f8c0a986df0ae2091c12780591b5e11040d4947d12d6133c49482250b0a2ebc0ac8c02902702bc047844f0b8a12fc2ca86031b7e017c01b842d119e21ac76e874f10723914301805f006e204c14c48398e9e12fc72282c31ae618d60e9845c815f023c0578d69007e113c2e2842d119e21ac2ca84bf1dba1d3c31a8e450c12204e1a3834908f63b0a31acedd107235ca057c60319da18d4057808f089e17142ca8603007e10b446288cf11ee20fc48588131cb20b0c42d8ee89027023c227890f1026133c72548138ae639fc4098e3e921f02bc31a890b007e023c22785c5085a233c41f88c511ee243c16185950c06216c6af490f81d61652485c03f011e113c2e2842d118e202402a861b0c321cbc34788a5011e113c02a85c5007e10b446388090c361cbc467886b0b2a396414c83491dd211ec76548a58bb64bf43cf85b10cc518d63018ced068e02bc047844f0b8a165401f8137085a4c9446781a510d62db472c86091b06181e0218634815f180c30384d717d200fc047844f0b8a10b4467883f118a23dc3a780c50b2a216c05781a508bb0d8c92e40af811e015401f844f0b8a10b4462880500b211042708da3119e208441f88f7026e165420b85671b5e4c940af808905860d1c12e80e91a5611ec71482870d9238bc401885f168611740ed80ae90b720e426b8be9026e1d3c6a7885b034a3c241a3834908f6356a42dc8390e9e133c6bb89ef1ade2cec6ad836f06b20e9a41cc04303a618d6033890e8c0f181c2ca8e2d0586357c075c04300ce03aa303c08f089e17142ca860309ae2fa401f842d119e21ac716829906920ba475b8e95077602d42ddc30105b9165630185bb17d2017c6cb8e21098239e42e38281011e105c02a86071d1e1af473584d51cde113c2ca842d118a134447b885f1cfa18b431a8b971d1239cc69c8b3b1ccd181e3018ced0b77023c3038e6f089e16542e2842d11962514467883f0b7639e441c8e7d099e3a3c42d834f1c41216e35e85710ae649fc2bd86ee9073023c3038e6f089e16ec73c85730aee204c73994df1fc24b6c7318e8905d6365a409c5730a26337a3a9c51320325132303c153048e093c26984cd1cfa11bc6cb8225040639f474787c90f8215c42bb849b0d622e6c74445bb811e12f473785c50b2a113c25e8e6f0aea15cc21192e31cce16ec2b884bf1d1e0d3435f9325269e06945b545bb8aea15cc09b81351cf23ffc73345958082388223dc36f08cf102c1d1408f811e058a0e3c40b0741064620592ae82c715d42bb8466811f180c23d8be9011e1304757408f8c0611ec02f8dcb17d2165c6aa80330b8e0a0402a841b0c0e348435e81911ce2071c42f88610c1237c40b1808f0b563aaa0e3c62d172e071c78b41918c0e348435e841b08f6180c5f4805f1b9601242e382810b2e355402a85750ae615dc07e85bb1cfe39cc0c8885f0c5a18ec73180b505c61d4c434883d12fa16542ee866907b203723a9c5971aaa37c41dd808e8323165c6aa88c512fa06442ca46358c5a18c45cb8e728c0f11ec301805f1b962fa42ba85770c6a16ec07e8f2905d2087c74e8127264116ee301847b17d2017c6e580491d120ba47288e628b2b15d42bb895688f716542cb8d5500660b0c2e385750aee181c14c886110d2219c44888f70d6a20f44a2927702ca1d4c74581a701fa11ec04785bb1d5e20e44098e75097e348241cc575141e25f425e8ef290274d4427245bb8d920ccc25794910e32530223dc5770aea03f42cb8d5516a20dbc75785bb083625f477984d31a4211ec37784b10a86133478f4595826e04d42ca8eaf0db6023a3a9ce71083e165c6aa82c30066171c14c8867128a15c42ba92771d160694287872f0e9e348423d86ec8c0f0d1c1a783491a423a2c04786d10e9e102c97e86071d1239c417682e91b96398c05a83bb05c60d0c2d4801b0ea5181e1b783a28b2f04aca4545958aea15cc097813709723aba28bc79f0cc5145610f93d088f715d42b986bd0d7e3abc971808e838f18ec4888e9c82c70d2c0478e8b06de491a0aec891050e217c19a862d1d7103ae08f809480ab180c2f185eb0bd201546aa95151ce203ac02f8be91b96071c74540eb8bd617a402a8d5501d6))))) (q (q (q (ReplayFast.packedGroup 6 0x67c96954c18fbe05642a2954e904753044115555aaaa0e2aaabd4730dca3792984c7db04c24c22aaac2490799554e0248182aaa318f433150078e12401aaa7c25b0b0224944918845109e4db69b681aca613151437293090b01553631e866499db1a1c676553d84c654f225bc4b71c41552e0c992148e7b1cf4a914df584ca37d28aac60f1e9537d60ac8a8e9b3b36747a547a9a2aa11448a6473d8e2a240c6fa47398e7a1ea439c554983d20892aa3c26115dd49363f2924ca6132494491896512b21cdc3d8930896d72dac2bf4df1831637c2a9cc267031654e29f8c0ef03264fc242ac855040d52b60c69158876b1d7c1da5431a86252b2a9ac96512b21b94a9a53f1886e1c649f8553faa7e143a8c9cd3d2325551609b890aaa8712f427c55418c2a1162a9fc4b31aa1156e2ad93beaa7b020ca954f259e4a1cda9f9c56b27e554ee3f28584aa734d7c2bf553783420e2aa99c4bb0a7550966aa8d5b08a63cfa3c6c6e50f1936766ce949ca7e70fd4a12533da67a160296ac3950eb142be133826315fd35566aa90af2a6645d25b5d2d516d5236602c94cd11b2022a79fcf3f27e554d63c387b10e6d3c8e3078f22aa670d341a79134aa630f4c1ee8342a7e34fc4241552f8f524852a96c2711a5554ae0c69523253e06c2a94c54525811a563f18694aa4f062c9b75523831a548aa92c18b1ca14e561309394aa4710dca90c71509d1547e4ac8962aa3b099c9d2551b8fd21612a8cc7e90af942be6aa90b69ab7356c857538d84b64e340d65517846a120a9d2d3a5290d452e22a8453229554560209290aa2705040d1543da87a06b2a82c7ed26dd5406259850e973b169c2d28b9ca9ef17b422154f583420e22a79c8451cfd53a60208298a9cb42847c284532111489680d921b08a24892782c5ed1e09537644e836ca75305349d45457a1ee114c88153318eae4cc2a1fc1db287e515aa63c7570c513cfe79f8f9906923f920d9c3bb06cd06be0d98229035d4db611782068f1b1514a2c936d0f1953064508e50a97f143c25d84f8a96f01bc15c4db586ba36d2a58d13b1f4211548a254aba35a3f2422a91a2a947482c7f9845523e54f7e314839f0131456613293dea2630d3485450afa2b242bc1a69130a65702cc99554a18fca244aa3ac6571995510e32b8ce6a86b07cc1e6542f80e64b4aa0ec3630e9e0eaa990c06f2641504632b8c40a4e71c5c9398e7ea813015ca7e486d8bd604f44368618a7e73cfc7d852e38fce099497150198812377c39d50078f8e1efc80c4ffda00e40742278ffca7cf01c4279844aa7530ef41a1535184ce1c5c0c587e50b0a249442288a112ca4d426cec0311b394d4672881ad069a1cda991c60f0e2e4c8a9a7c7db0dca1cda999c71703164bb2998c74f0bc14cbe3f282670b0939a60078e68a5c344ec9708fa0a657083c06a40d78092035a991c26712254c861ba82b8a63702cc10780dca4f345cc93c8faea5bf004496f5319a81223ba97ec05929f94b8ea43941108114b86228913ca56712f46a848dd91ba1612791c7e31e454abe0188fa2a5170f04171527988a6455a93bc265275149861368912a49b098448952478e32485621b84e8a32b05141a050f98446036a86bc141030543562298455242940662ae87a4a01b141c2514fe18dca483a7c6c76726613da62af84a081af087c06b81829eb3052c25c4913922616127a5c7170e753cf609b88029e734b844b34f31a6661612791c7170d2b1a5478bc73b1e1325944a54ef3907a166a774c0b501b13b860518de89d97391c0b24ec782920d0275fc03508aa367602b813d1b3a022a75ec48725a13ae60c6936e9d6f0bdc09e4eb580d21122757c6bf026a0cd2153c2a708593aae09a89ee9d2b00641704e8b882a49826f4c2871bd13a26133932a9d07097499146e98b921ba273ac34b1ce934b62e28d2c8f1b1f743c64e7f84c650724c2c3ff130934c60a68d30939709844e54b9b8a822e6a304c5c70c11145e2ed851692af17144ab497787f625da73cc03b252139ce1fb94e89ce309dca3a4d9985823662649c0411925233620a88cc9cdf15cc92645958b2a3a0a2cdc5c50b3539ae02593929ccf175c3a593388be317bc2f887d89cc717d4a5f4e518e2e0daa710c1e90a6d37c6043947e9b9716b42d286209b4f01c42234da1849209041124d978bee11226b9c06d04b135be13880f304b135a62f582aa9ab7356c1a5834921f1356e86a834f23c535566aa91e9069e435a6aac34b0692441269ec45508a2465269cc321057e3b82698c24f049a34be36c83429a5715dc07b82589a5309940d649cb8a8216024e4c9c9139616f256fc25f04d2099456f4d21922e23ea676c6830b79321e32b87dd0d31319e05a82e297d71efc3e387a4973b493c0ea4b9b83b62daa5cbc261040d2dae130820896871f94a3e4a0f91824da24f7c6bf066525f61a7834d1c51255e227935890b3144c5ef46c58aea15cc36248398aea2f72409c13710b11b3e47b84ae86b30d641a046c58a82340a31ac5750ae61b3c25c40af8c0633b426980af10263c3c2ed8e330b8e12fc77f8635026e20e46d6879f0d8a242c1a383491daa3af43a7890f8da21c32485c03d24f20a6241cc0af09a6204c5b68f0e898b15c42bb84c4902702bc2698e330b8e12fc77f8595011e105c02a8d69026e) (ReplayFast.packedGroup 6 0x198aac7c8bb116e2284454958f06d5566e3f1959aa74f1f9c30fc26d274d187630f861d01bd51b60cc83aa92f70b343f5867112f60bf4115823128d925ee4448887115622dc1dc8227276102be057800082cf1fac4bd840482c3059c0018160a7bf4f7c19155038be618922f7c5ef2a05579e3f487df19b1578e3098696abbf1a84af355cf8ba6573aad1c6512b4533563f28cd4ab13098cac44cd38fc6334a9edc67727b518260198608896f1dc425b455b8eda156aa7ac72b29e950be2ff942e9d7b191475e4dd9850e3762a0dc3ff283550860c59420abbb1a2c33f831aab3f567ca8d4d978916365aaddc79f06cd1a7e34f95baabaf0bb488e55cd8fca16028c5d18b240a0afc8a1511f8bde1764312505ba0b60bb4175911ea0b7416c174903ca3a345cc8e890a0ab631fb461255ab83624e24201559580ce573239ec12b0e794f3e2a388c9922e23229bfc0bf0a5a07d2361c5d30d854ad610181650012033a39ec6a90e793dee7bd8f74a32f3c8c4af46958c221a527cfcf9f2bbe0b0c15e91968bf317e415a52278fd24dfc34c51afa28a0ba48d650078c6218cc8d34f7ba23a0bac81d473d87ba1cf48038f7a9e472ce45d68f2322fd466e2e3845300b24ad27e1d1471fe60af48c74f75a28e41ec17391ae975b0bb45d64f2385d6578259ccb391ee92eb615e95aa974b306c9608c3a96730bac1768f9c92bf257c8cd9173057a406a4afc95f1f5e0afc7e1495f8586575a39ed5bb12be56541ee95b10ca20f8491384952baa309c3368bad0e7a2ce412f8c25180e3c8c6114b39974a2ecc7918bb08e7b19b43e694f527961cf459c8265174d2eb63368bad279e30f2ae5cf7708aa41ba9e7cf8b184a3c8c6034f8babba100a5d6c66d0f9a53d49e5873d16722e9c5d98f8b1759489e1ee8f7aa21f09b41308ba69ef7572c24d4c4f810e06c260ecf7b089e3e0a5d0c45508a2489a4afc12707ba1e7c1f087a32b6256ec32881052a9a177418d868b060a126c284834706aa0d842df910f183a141c1b083550f9a56dcab8895f010e313c30a86131741313e8299193057a57acaef4c1d8a0e19b43e695b70e7a2ce45d38bb3175a2d561328f8a8e7b1cf46278c2316aa311c12f8f8a8e7b4f3c5a58c25183a307c30787e30e79443e613910f12bd57769c892969f7f4d14720495f9f3e578c4af4f9f9f7e3eac15f901492bf3ec47d18f711f12257c7cf510fabd2443c82995dd2bd745d48a690b712be44d2887c2c1058644648539035221e257c88555e9abbe56a41619196a0a7411c15e9052abcf1774aa655e580c24c32af1cf7305ce3eca7b9cf73057e3e0aaf0d047058240d2aefd16d0582444aaeed17f052656a416182e720a5508e2e980412845576e2e79174abb3457c1609110abaf445c1609172abab574c7d095c7ab8e3fc2ae9d5d1221a0b048a255d185860af48c655cf8b9617148b9521b8b8e17342e9921aab9b17e496955cb8d160c6aae4c5f906124b4aae3c2bf1f6d57162f582bf28194b2e01a92ca9d7f0b0475f4fdf8d7a1afc7ef55c3a31e0ba48bd442b80b210aaad4c2bd2b51570635f86eeab7f453488782c11f453ece7e982bf1f6556f635e86ee96d709845b555bb8bde56e62ea8624ab6f0ea41aa9536ab6b45148c682bd1fe156ce60c93ab185956c618495af87ba0c6aad6c6150c26345a8bfd17f05820b0c884517fa24e0af48bf4f759eea0ba47b855ab85d241328e8c2e723a13dae7c28f6b1f5d56a602b92b580664ad414c55a7807e4b2aad2c03d1f21568e2e5921eab433f241748fa0aadf468c174913a90ab2154ab7559f8fd25202aa1d5430a1d567690582ed228955ce3f4826727d955beab9956eab37546c3079480ab33183c34d551983b615045cb537daa324df434b42fb859a0bea843c451210d565e3f493ecab2b1efc3e694018dfe1d6294bc7eb0d312d1665682cd18c12156ab9826504be2d1225ac4b50a1d1e2e42a878a9e63516494b9400891f1f947988b428207123c081559384920944061924eab233944ac7c22f076d56362ab87a4ab1707a49dc4fd5a51e3542156c0610559227e7ea889e99ab1f9c66a48a3911a228aac4c26504b62bbaac3c26d0b0956163f287151225154e2a987a4ab0705cc98a55818e2e4062a7bc06129ed55fe0218092aafb09aca5052618fce4982a18c44f1ab533563ed8cd4a3cf1514a1850ffa1fe45b41a491e691bb237422b557b8a82330aabcc5f7089944de85c834d226d55de368834099a71f943f38cd2aaeb0d2c86c50198fce4062079c0f300e955ce136826104ce2cf2ab8c5f70889327e0c6818b193d55be5be825b179555b60c68df4a7f3150c68452238b9653f290cd22308a248623eac437090623bc476890512424fe490a47d38faa1f4cab5c0b301620962ab4c04b01a9545e38a84372a2e13a2ab3c4a709cd191e32382e0aacb02f412c4db9801e36e2ab1c01105c1558600c84489f1b15a47c689caaabf14fc63e555d8c8e0b7aaadc909117d556603281a2a74b195c6424d9d84ce54ec49289650fca062c9d28d9d28f512de2ac84b6a6db14f426d535da6ba15fa8acc15926d93d460c6871504ca1f9c2039159117624144b28f50a6db096c20488bb117e2114429936caaab062c38b8f24a4fb1f543e387d30f9a4cdc93e828b051a5552aa7c387070a)) (q (ReplayFast.packedGroup 6 0x16ee3f28615053a3d2c48989610452537214cc2850142200a055c2832bc9029e725828105321ccc78184150082174c44a8b711aee388c79a85bb014e37144b9805f014659bc4b38e91271d029e2dd8e231e6a2dc46bb88950e663c0c2e98041082a0a641408d3b0ace03145b68f5d12ce231446788211d22049c73e86c3011a488c1a381a504c6035c705966f034e200c05580a7283139f65b88d7705320af40578e7d1dbe17d435b92ce9d23014402b80af1cc639f2711c29929be3a9c17496731c463d725b8c57716e23c7c2ba8fc696e30a645b880af00020afc02a88950e663c0c2e994c5118a231c92988091e0a186417b868f02560c725b8c5710aee25cc6e281210d6e128a4b9c2990bae0bb41738f5d1d4e1e7c3558b70912b1ccc781829912e635dc40788951e3e371422782ed00023d7462fc74b17a71aac31449738aea15dc22a8451000207c478f48958e663c0c2b88577101e048478f84a3089e204635b80008e670a642ef87331b8a0bb41738f5d17a63a9a399c2990bc7177c98f4299853216ee75382e905ce59da14ccf5f2ce21744a6f8f352b7a59bc01e834f0b76371417680a31eba190c3998f031cf2231446788cb112221ac4a285e305321bbc4b9877b1cfa59d415f80008e67190c1a7803d2cde537c79a84192ce2174414082550aea1f3c2bb8c5f10c20a647628e7d01fa25cc1808e911e3e0eec2f18019112a0acc408838700b21ccc6bb4ec5857e0af400092591aed317ea6f8f350832224440185e312e639f4030805718bd178e1d683bb066a3b122ddcf5f2b7a0d3cb3794df1e6a1064b3885d1016a3d1c76292931122057419a85e32cf60eb42dd8e7ca52702d41a7803d0ba220dc430829925624a4c4888e7ca56317441a7803d10c20a6441b8f47016a09543e785a90b424a4c73e830127920ad46bb8387058600043ab9338a52700f4b3782bd1aee4a4c9584f47816a0d3c01e94df1e6a1064b3885d105022d441dd8f4705c60b7431685a9060239f4b3d885f106e218493f829903ee0af4b3c567b8aea15dc2f684451e3d56f6b3e80012cf617543218dba98a3174462895bcacf7382c7ae82ed2cf559f6705860300be59ee6e280b5043e049c9e85679a56235dab3bcdc516da3d72b3ac5d50d5a198ab39c2e90f3e3d72b37c137026a59bab38c6bf0d7a59be7628b511e8d54d63f08407117654d445c55918bba538aa95c313093d4ade19387170ebe4adc4b0934ea56f227445495908f5f151495b47018e02306c3f687e71876141c61f47018e0230fc3f287e3187630f4613850909322d3c2498afd186a13ec13180832a5630da380c50718761fa461e870118821f7c2838c3a8e031ebc3d681850a0e30ec18b8afd07a60f7c189826b182a2eac5fa81d9019a039ca0c46f58e021bd42de41f18be611120f6c1f103d959160219644acdb58d477e41ed83da00aab35c25109f114ee125853aa7b307cc9ec47718ee21dcc2de44b389663422b34c5cf1cf1599e180942eaccb58fc10188e72cc724642a45661ac9a3922b2fc4b319f5597625d8f5aacb71a8c3ec56598ade15ac056863b08d11a7634e8c66ac5f5904b179642acaf12f46b85655816e4a52b29d6471df9594605b8514ac9f02dc06c4e8b88762014745564d869e1822b1fc56f0ad658fab25cdbd0982362ab24c34f02c13c2e785927eac8f1af42b5856d095534862b5856d0d7a590c69084aaac8715ac2b49642ac8b02dc01553758ad615b435e9375085d590e3c28546a6eb4dd425556418ade15ac3188460887715bc2b6843aac7f028c231563d807e10a4b1dd3752c6958e610196351a421522b1bc2030a9158d62b5856d026e12b2b19c4632c5f234448a43338d920ccaa15c02f0115208ea8d942b09d104c60998131026a208ab16c3fd0e421f6293ac263010249d26f5c0c11bd546de039962ea3671c7c3ac512f802a008c06c50d3a25e0d3c1a590d2a297543c26a82249f9746cc8db84531f952d2611a810c8f5358b48a587a895ef2bdc0418b48ac632d9c0408b02ac5f17fc224562d9f5a3e8c2278fa495c3021c0428ae0a8bb0f0ca2e512fa15a0d34897562b8db20cfa36bcba901022cfa369c6d70da61f62b14c34f1215589e2ee9254ac4b096c12e8ae68d9b2dfc58d8081184d1b2e36686cb0fb1082612e80cd0411588e3b783cca77b09a49de562182de05fc07c42ff81de0bfa4b8c677053a25c2b0fc8bf1252524ab0ec71d0e3616f2b0dc409046a22ec422945eac33190c63353c184d24f02b0bc657241558561ce8628872f0e5c9e5561384d202049e0d3c1022554860c69520a7174e2c964545f84c6517a9c4d389276158463f49492ac1f1fbc3d2560d8f6a1a6a28ec67707ee15ac45d88bf116e2414739892f0a3a139a898d021069a40e288dd131223538ae1fe83a91a7334e4715560b851e0bd2110c225018a0882b04d283119215325cfc5cf123e1afc5cf5607888a55c4b02c5fb0fb1580e2f88620ac03183c60255ff85120c3aafed30b061d5016a02838aabf701b422355f984d21022accc7e32b31252e5128a75270e2a92479c66f0fc6183c34d894b12a2241447955f783320752479c8f32a2d57d6307873a9bbf377c20255f39192153aaf8c30f063d57be9e08114abdb01a404a55eb84ba0334a1f53f78fc24fdca3955e98c7e) (q (ReplayFast.packedGroup 6 0x248449682ab0266059441b8891131629940f081df15322634401807b14b12a6638b95252bea1cda4c5c4130842108c9ec855913ca262c4f081dd29f2521a155c90d0a7a00c4210842326e629949ec855913ca26cc4f094af0e76549442b948705f2179409a805305820aac0b286b510e5299620e841f084629947a58a9908a611549084959868e107420f842313aa2b7413387e514f2379429e8581124a211445089651c4e51146a88a71154a5494ae78f4b2cf225640d68b9f08a64842b3cca790fca099cae78f4b12b206b401885c31165389e21084231c4e076c0ec8ad327b229fa713c9d504ce2b743f28de50a7a16044928965114221141a3841d083e108c7138155288a13746a88a71154a5494ae78f4b0c16256435f845308aa1bbc90886cf12a951162bc850ea6bf4da45424e2784ce1f9429e933c9bcb275453c8add04ce1e2420e842309b6054c9af932e94f3107c211818d03165a723c4c78915ba275436f8a7912d6256253cc929265d25663f2841f08461cdc5a187172d391e263c484cf12b126ce20f84230e2a1c5cb4549598dbe25643ef85790ad2107c21084230a8a5a044d989f727b25114299826713ca075c124824b0f8a1d6c3e383f3092213e44f589ed031a1c544e689d9150a379420349cd8cee389a4acc9591506108421196d30eb61d7c3ae8533079e29e24acc26d268224b446084068f131b7c26787892cf25b523c4c7df0afa1f7c491892d12b223043c48267080e5b5a3c4d679139a1d743c456d787b62a0ab6ac53f155d5b4e3d7944b04ce26cab68c41f08425b3e24d84a52d9b03dc24856cb8fc24f02b64c75f0eba29e2b63c3f107ee2a1451656c5886e4f6ab61c66f0ce25b0656094a514595afe2af89f6ad7b27a42b18abcad7745248d882e720f95ae61c98401150a4d0c99a56b784be076c10356b58eba1f843c456b38f4659d2b58c31501295abe12787d8930f01042e9898716755ab63588322a9d3174ca7456ab8e420e12b54c8d1118a39e2b53c01f002e4a1ab52ca11086e28324b3c5cb12cd5a8e338866f145252945544f399e720232b50c26527615a7e2898e1c855b17b4156569d94e235445664983943a27ec4c18a18ad3728744ff9309143528861fa83f714415a1e2ab9686acd759ac248568984d6044273ec6b11cf95a0eb40968913f12a16b41831115095a662ac9678abc30a3c2058fa094eb10842118a7527b22a627eaca53148e1f7432b8fd4a0a757841619052ad2f107c211818b031a5a565338d51158d5a4e55588571aa2296a806d4a520195a4620e841f14322944b468a9ead1f5a3c56b87e915b55a3e3f187e515a92a8e20e841f1906286c551968d851e1ea2b41d68315095a26b448ad8ad1727846a889ecad13150456952758fc6184493a56878842108c75856858cde565ab41d4a52a555a06b4085430a8a2b3ab40c9f30a7e27c2b3fc21f09b559f60c084da8aab1554b3c4a838052007c01280171505584633589272c215296345967ca7af10dca5293d6acfb107c2108101092126664cc808113fd59ee20f84210cfe1242b3cc1e92889484e2299212a4cb040493255c9a5ae4a3c0a6926c833f0e5439083fd070e0e1412a819f2b921f62a3ec721070a4d1caa749cb83b209843f289cb124a248449189651152213c95e8207069a51f2a38c26f28e155261379548acef004c008821303e959ce2428e40a6334c649ed567187264cd22ddc7170b7559be13085412679237630a88dcac3f15141309370a1a714ac26d4ea7a1a63a9ab06c63d0c7e1f62ae7c18b28fd486e37c86689ad716846b5514fa436573c8a785c1229957fe37986fb0b794a7e0c681b1253e1392afac6bf066957be2e285eb054d57968238203216d55e633f9578aa7717d4aed538b8c261fa49c544e784d654ea240c715031a19bc074848111e2139aaedc199296d54de395953691eb115447a859a9d4f3a9c8a855bd84ee57da77acef529995656096840f064555962428da6aa2719242938474a9df12148db464d8182193417044718176122423854dd8d6e18a2a6bcd3f090a4954007801129de1122a40c485089150fe48084aea833535c4345413900a368a1cbc721072d4e6613480cd2bdd4e3e38a95f49fab150ca1f49ef9faa4a221d9c1d91242248c454884f272a0bac1d942a991220a0c35f813510be200c15489eea67315d4a0952cf8db20d12330c5a30cc14ac61d592889c270ef41a249118ba639e208ac3011c262442087c10f04560452949c7e3117622f44b2894d2c1a1cea42bc3f50316215a911c7e103b6150c72a433b8e4a0e241c5833b075546e6160873a9e8f0b7416f80211e8d420e15a82b30b523a5282dc2dd017255927afc38d29e93d763f494812c213d1e2d485b10686553a541ca85150600aa4e2c9c5138600aa79ac7e10fce346a199c13f066539d609f8e749e3f1f34aca83889e07190423a4edfaa260962762c5b50b4e19a2685c6571a153a9e86991df069243c2748c5c52bb539f62d985a50cc1392e2cf844a9c4716a42d086209c170a2caff4dc587fe1fec34087d89aef1c841c34d3ba0b646e48a782e72105201e40382aa96e31adc18d4b6d8e964e624b9c26504d22ba2489c7e52c3d0f260cc83fd0fb20f249e5489583320ff439594f50fb20f261c5838f079234c2399c67727e1) (ReplayFast.packedGroup 6 0x3c940d686df108a136c492853d2b99056e0ac89e880f701ec0c38a5315ba101c4ea8a790b6e1694386841d0846056c54187e70e2209944fc8409151e22fc0a9892909b614f42af934115b10a7e85490c50696433a0adc40b004a16cc2008a8505c2061c51885a500f6294c56e840713aa263c2db870d0826107c2108423268628741479149227e44748a0910d0dce1b8c16682d1059e0a7c150829d14fe217453893d91aa22b4c56685130952450c00684d102b642aa203c07b030e2b742db85a50e1a13fc5668715083a108c2848ad9154a1f9432a898d0e7627e4203896a8cab185450e462794b2183c5354407925205d49b6857c87cf19c433b8a51092e290a0c3c07b07ce189c5418187190626ec1328407117e24a432a8a4f09f628f47a88a448cab4d0429f9529148e5a644ee418780f60f9c3138a830fc216942db870d030e274ca3988bb117e2114494871113ee1954b4c8ad715a214fc9a047118052107400b842303ee45640c1936c8cab107421196bf09b613ec0a98acb066f063469441878fc2061c19b8ddf269d0cde2db85a50b6616b420f84230e2a1c5c4e48d511379061e37287e108261074211947304ca555c45d88b72a6a1ec438887130e2e211444d88a90caa568c9fb853d09b6054c694835306a208bc0c3828105d216741dc8893066d189e205841d0b6e169403d870d0846005c1f380290c4e060c26d853d004a16cc2008a8505c210841f593d90e6a198c4cc875d13a63f844dd475d8b6e1694386878b0eb9266632b8ab88f173f8452889dd04b63f540628f748ebb273464189f715a22b6c12d81590eba076c32b878a8e6b189c01285b308022a1417083e70b4a005c03d85b70e1a0c5c06a8e7d263a1cd47ba899913622ce24ccd6bb1eea1b944cc8b388e6b274c4dd86e52d75189e20585a500f600942d98401150a0b842db870d0c4e5aec51f86e51575189e20e8423044659fa1f3d6a713c20f9c5418a8500f616dc2d2870d0a12189c20589c509a226cc210842326862a8c9e595d50f8a27fc50b85330dca1cd24d9c01f0b5a0aecaea89b293c30f9c541807b0b6e169438681750c4e5a9c20589c595062a142db8029003e16b420f95bd05760d04aea89c48c4f16942d68626938b27fca128a069367275cb4d8a168e6b284ca2489d687cf100403d85090842108c39a93d92d320f9a39ac5b70b4a01ec386841d08461cd429e968302ea136a39ad2c115ae293c56785550dca5ad4a8f934e80f701ec284873492b30b3479847358e6a2a9439a8add00f62adc2d285ad0c4e25624c6c2612b09256650e861509fe2b3438a87e512b21cec5418a0f12d91cd655b807b09fe05ec3ef873504de5a644c68a111436284c38a875d0a7e26cc5038a110e2a09bc4f089c5124215f24e2ca0714221c542b4801f002e23b448189c5140606641c789e7141a5a94a8b93db0cde27ecb588a1893cf529424b8f1f2da12716481841f08420fd44e249e18ad2107c2108875140615f41fa8925124224144e2c92f2a9619b4b668a0c9367281c3ef8569003e005c20f8421012a264c43a94931406248449683f527ae24bc4608a0d0cda57e42488a8304a239c24c6d699131a2b4429f83db25822a0a4c6c07b0b4a16b454986150c4e07dc27f817b034a0d1c4ac8a83131a0e3c13692612b0a1c5c530498d84da108c8ff90e1026e05849309585106e1c443674959803e107400b841f073247c48fb8451250e3fc239acab700f61cd44f389d713ee26cc27f89ed0fbe16942d686150c4e263478b8958931b1854136958492b3275c00f8017150a2a0c4ec934307324b244fa8317012a575239ac41d00f605ec21184ff156e1cd426d8565084615143ef82610b022484454842127b20fa42058367064a525c53b47358a8a1f7c1308581124a259421084230dbe133ca25875b0ebe1d742998a75158a2b445098615295119d618b8a828aab107c21187150e2e5a5203dc07b156e19d455e895909f627a44e6841d084615540c0855f09b627141ea86df2d922ae4549898d15762aacb51860f0e2a1cd24e6c7dd0fb62b6a086c82d021927161f896d6931b15b42b58ac49317183c939495992b212644d549598052007c0128017138a124c5548a930f1254f455d478989f62aaa33acabd00f619d455b46e181d2039cb6046c1803e005c04b467589f600a400f8025002e2aec4e28a9315561f6c12d856d031a1c547a88a85150628a41fb83cf14ee1d7c0ec948f139a22ac554893509265a8c55c407b92b201ec2a287df04c2160449088a90f12108421186752a522a145148aaf27b2523c53b467583ee15e420e84230a2219d40a9856509b519d62a287df04c21604491884f2a310aae014801f004a005c4e2407b8052007c0128017138a2aec03d8845124a4cba03dc9590f12107c211807b1aa251120efc18d155501ee13387df083a108c0ef84db0a7a1604492896500f6573c52d41df82a606040d6818b13c101ee13387df0ad20d1c209841d0846228403d81df14b6062c38b95251e96521c0d68737050e04d42e182c10bd6015c0a9803124fe136c41b853d24a6224442f85811ad22a644908675295d077e36086e10e6d01ee4508267068e107420f842300f606b40c589e1030243ac879845114b101ee13387df0ad2104c20e842302a600c426d853d0b02)))) (q (q (ReplayFast.packedGroup 6 0x4d0c13284210846281c54b8a25152a45fc0c6828f059a100c53a88bf116e39cc44382ff0582459c28d915e909b09944268a97031a56aa426c41d083e1ea424c93ab051e285a3c5ca8304ca107420f878b117621143ae81b1035e063454b87a9069e3ff23aec75d13460204503478b95060994201475d810e020c4c9471383be01ec00b8555003e025c3ab8391083a107c4db89c12d1a26ea388c8bd0805077e2aa81df0c3f28644e8801f0b4a10742d68017083e2a7c04b8625010e1b9c7f341df83be155430f807b0e220a5c9a194a5263a107c2118d510e261d7439b80870f1302144c84737883a107c7f387371fd11d764e08a97031a1d72388d31d083e108c6a885b70b4a16cc2d6818504a259ec389875d139226444e389c1010a1c423aec2650eba021c04089a28ebb107420f8fe71fd206c4423866b0e6e2a5495c89a28e6f113c35b8ff08e274c7420f89b71326281cb5287128c3f01ec39087f5083e108c6a885550c3e005c00f8097083e125c03d80250b6610743a5831505c24d0caea8a072d4a1ea409391a505ce41c239ac50713591c4e0418fe88e2310dc7f446e79fd2113c7f846e3883e1b06228845523ed077e03d8a830ff22a142aa8721083e108c6a885b7005216b421096a72686553ca9886c1062e1adc3ac95d506ba26dc5088a1d068627fc2b693d907a2284c0ef89d68d834d0c2d285ad14321894aea4655ab423fca313c7f50c3f1adc3ac460b8a0e273a2ddc50d00f51556285807a880f268c13487ed0b0a101c4938a950cd652944618a2489531fbca00440781d24dda1fbc6b72ba90f9e283807a874f2ce47b542cf88aa46f215dc50715390a5e390838883bf096c0ed854328b6213442789232806077c03d8507052d0a8601a8f38852b231494142578ad2107c2118e892d25061e50f8a35053a27fa0adc7e3131504c67fb9001089e405203dc07b157503be0ac951880f7056c0c380ef026201ec9d385b700522a0c1ee96b907a60d0a0adc15b030e03bc09884ff152e298438b8a110c2a16ec5159261150904c60c380ef02b601ec3bd841f08460a546a882a105560e9c0988105092e0aec52d932f124a259445087e5083a107c211871726a23d2ca9287370c16114c22a86bf0dde48444aa88f7296504c6997892512ca228449682670fe2107c2118d510fca15a43bd83e7031654749a8949f0506015c018849d2a4a3d2c20f84231aa215d420994a52cf619fc1678a2101c2095c3ec870f10ae1cdc09886bf0b861bbc4aa88911006077454c43e794b2020c4ce43a7830e03bc20f8423052a3544155947b14b50d4630a957c85772704997892111da24944b287e51382296454a818b0e2e54747a5947b293e46e40188d9d11b24f6a150c2a1150a0aec18e42cf883e108421187c50f8e59aa150c2a1052a061c077841f084635443f2841d2b0e24944b282cf0dbe136c0a98351137a27448aa89c086a309b420f84231aa21f94a4e8185031613e4313870f24c10b3e39b87390e2e189a15dc18701de1f9415d861f15050aee00b801f29ce372c20f8423052a35440c380ef0b5a0c4415d82cf05a3102caea42cf8fca280c4db8a0726462862150cdcb083e108c14a8d51030e03bc3f2807b003e16b429e8dd30afa1294b6894a5124e19b439e82bb129a1b04b4883a72b325754503429582b62aaa0c3c15b0f1103be0ad807b083e108c2aa8ac71aa213fc53389cf059e03bcb478ad52d86061c4f98295109225ac39d8611142d0a5627f89cf04b6107c2118d5114ce062c03d841d035a054c0ac8a4f0e121cf426d82a11ba5061e5339687159e15acb638555030e293c1ec8a7d0ece0c9c4a188a72a4903be07782650ce903be24b8ac103165a1c567856b2d8e0b4418a8a2d01de20540ed81e1052a27ca168c8b7062e351454142cf89fe273c20f84231aa2299c0c59687159e26b413182cf108239fc54e42cf935a1b842b596c7102a0a5c0f0829587b229f20adc15b059e1f9414a9493125a2304493866b00f60d444f483df05a10d4613580cd280e4d7c51442d1a6d22a0a14ac9ab052a056c167c509156d0a560ad807b059e4eac3f2871500f65a1c5428a8307a60a541ef82d1148e277451c8a1f07ce3e32168c2950fca1c542b682d113e227944ec81e10ece0b341dc88ab126a19b433b82a113d50b4653b8aaf0a82272a167c7e507ba05ec39e8a8304da561c492890505421f9413a871515522a4c21b954b14b621d403b88dd14150a8620f84212d99056e0ad82aa852f27ccb6389ad03b61b8440a415b82b60a8442288bb052e1f9c6ca42a1859e01ec0ad8709031a107421182971a52054c15084da852f0a5c03d42cf89ba511214bc3dd15050a561f983f71445056e0ad8a3e830f158c20e84230e1259f20adc2ab031a1c5403d815b15061f9cab682650fce10742118409151e22ec45f815312ca24a439b86df09b614f42b1855d268227ca0adc07b07be01ec0ad818704b627a20c3c715031a0d1c00b80290306061c20e8423035a21044218849120622644b5948d2a420a8426d86df1ec21ce43f182cf06a6007c20e8017052e0a3c14a835105a2114c22794e71f210b4620e84212a1224dc49d88f7107a2cec21690e8859f17a420e90ed216a113c2e28041085a231c404828f0c310a862ae8ab6830f107421187e504ce) (ReplayFast.packedGroup 6 0x24de38882cd146d22261ef871105ee0c641ef83d90932125c1f0893711121c44144828b051e442414e893a91131c4453d8a8b157e503c4448887115622dc20284030f4e4f1a49dc49707be0a3400e82890b5e0a2c49d8a57150e54dc2268a89224210dc540493b8e224da445b8887281e2a9a49bc711149628ec91e8a4091d3530c30448dd8e220bdc18c48af851a0a24b3848a793c603344cf48998fbe1612449c9b5266a2802168c28905a121d63f095f8909b03a49e0484783020892421d18f24160afc8a3478b8cda4a5a3c4c28b074d1e1e13493b08ebb414c7b98f708e6f414481d82bd1eed1cd6128830e8e27141c0ba83aa8e23289c2d385b5051216bc1458711062a19945048127025618948cb4711944e44bc54889a7003a0a2c00a87112d6228240428b390d623daa388c49f0dc704043458e0a8dc3169c2da8e5a8ceb056404081ae8c3f1f7432b87868c17210c423884f0cd64d6a2ddc28d0b6705ec1b3409783e6025a2d6c7e72781169621b88ed1206120c3da92148aab1f947a542f385e6146e44288ae884713ac5a3441f86020c6a20ec73f0e921f621f3c0b727a107069878121038201940319244873f17ac2e382bf0c350e5e38e86008577011c04a42379fbe3f943649012815717b4055416784c2097c12e8b16812f0a341458777079901ee08080f7063100a60d0872b297d009656f8402803f1fac9cb4017802e059c012823700f64eac541801f073627fc0438a3c803f00940b382670052546c493894d27562a149a18a83002e16942d6868f0c4a08dcae989ff07ba260a00bc025034a08dc014868f00f61cbc00f85a5083a16b400b841f05762a149a183970c4a025c7f38fe91f4257546968ff0872f0aec541802502ce00a43f4823700f60e6c1ca952714690aee9d58166830f09949c48d2882cf01ec15d8025034a005c00f80970b4a16b4014868f0c4a08dc03d841d083e1ea41f38a17149e5b0c28d80870c26049c7f88f8307360bb40b38a82804b01ec01285550c15009611b80290d1e01ec2d285ad084618949d58a8515064d0c1cf8397004a27fc0c38a3d0c264632012c0290d1e01ec18e839f004a16cc17085a50b5a189420e83dd079e198c4a58127025634ec3718654884708dc014868f00f6007c2d285ad002e26dc4dd8625012e4eac4e08a851506184c9a1839b2b690aae2e7842c84af04ac19142378aaa0aac1f3802908462a142dd82672a3624b43f4861f046a08bc11b82568c3f4dbc3ae934300ee099c01285b305c200a434785a50b5a049c312861f144a021c4fd461f805219c49f68f23141516ee1f385a5002e00a4347801f083a16b420f8a9d012e285c312968c884700a403d841d08461fac9d582652d865a5c5478f8b1bea054c32b8ad92d7a1bf426d45b78fd2527a28dd697153a26b4370808304c6104e9f4945e880f114c8f641df9d4e50c46aa40e1889e41c2014c4070052038428d81df00f6104c2db93ab0e6916de24b8315093216dc9d58a668b6f16ec14e85b68b774eac51645b7a75628b403d841f08462b0417f888b108a2284a488ac70a0a1c7c27c89cf030a09940d844139506104c18b89a288272a0c542801f0b5a0ae403d841d002e107c18b899d012a265439b829d0eae3eec7e0844f1f71101e01480e1003e077c2d682b900f616944d78625080e104c541839f084304acaea441380f614349d58ad4880f2a7c01489af03be29ac28d807b003e005c04b89d10c3e062c2038a832a0a099456a81b10a0212544208ac91586240c92344078b4a16b4312807b07365a42014c1050a36007c0ef8017012a00a452c8a6b0e6e101c209840b1505104e08284010631101ea528a8514be09a495c866b0e2100a600b801f020a0254070851b03be16b415c841300523edc14e8a25080e2a12014c017003e041404a85ad057201ec2db80290e9e101c5428a83144a0e6c14e8341147a3f147cd834b1f69101e082807b080e0aea209c017003e041404a80e10a36077c2d682b900f6107420f85bb0e9e1d5c7fe84210826400c7dd82bf1f49108603d8757083a3fe47dc82bf1f45104e28d80e1003e077c2d682b900f6113c7e08283054a0a74209901b0d62403451744138846403c35e84212012173c03d872f082618c442f88c512aa4a0c3748f9509a240522ddc51b002e007c08280950b5a169420e841f1fce3fa422788e91fe1038628d801f03be005c50c8a030cea264c04a8a0700f603844db85bb142e4eac541839f0e6d03860c5945f04c6211c335811325720384b3d8a0c8ceb0c544fd8499140e1c4c4db818b142e541433a4713892e283433b807b0a0a4fc4508451b80f6142c03b801f03be16b415c851b0e26187c18a8789109a1e2c505484d883a107c8c48451230d1e2600f85ad05720c5401285b3140e2964512829d05c2575488686ad2b851c4e28d8a9300f61d5c00f81df0b5a0ae420e841f0e26125c18a87890f16283450189fb0e6613f4508478b810e26e414e89bc8f13464c69e845323211c4e4e880871431146e3ae89b70f1227020efc07b03be0e441ca8a830aaa107c2118d510e9e1d5c38982650a362b2450c8a9f031a021cad5451b9506005c00f809700f6146c4ff8a45147a063404395050a0e293a28dca830f16125c18a884d0a36021c24c93ab142d146e01285b305c2)) (q (ReplayFast.packedGroup 6 0x332a262c53d049e05d49dc840b0989281e620853f1871131612a8247098926e600c8094898b13140ea48398d8a20e4508850b17ca1c543f2857317be4eac5e483dd140e2eac14783d3178a4fcc5e183931c591b162b985410d8a142c6868c390e2a26e466f4a1f8a1618a250ecb991719286e0c6949e94334eac5e44a178a162f92247c267091d284e1478c3a942315c42b98a0f941e3454684854317c1283e5058be70a7e2f7a506ca9b1c2d282e2a085451a1d28262b8857313cb27946424a078ae215cca884a039eaa0d3c722497d92fa386c6ee834b1bdd25f64be8ecf0692397a500c5b10b4619924ffc5710ae615dc67d8cfd0a822f6a047c05700b2023a4fdc00f1aad27e62e185c71cbd27de3628838821b098c08649f58a4e434a4f9c7df27d527c6357965a93db44dc1a79574915f40c41a790488e07429417391d28def010ca1940ff8e061bdc085409b8432026a07dc0fb01fe22ba4f4c5cf0f0a131c21749e5aabe31fa4f1c2fd0f664fd24efd46d0715277681d907d0696419a4edc34f21a1276617591769127007414682891125275e4048d9906d2186a4eac18d151d186e30d8d670119274600e8a08844309341228220939b01c46b949c98a8657aa4e3c0cd275927164cb8224937f0a6c98b85f5015d26f602c930c912b093c44a47bf8f9a1efc3ac410d81d2063404185a5021926ee131808326f656624d9c5f72c09005e00b95fe8deb005c37a499f802e59123b8c0170ee107b600b81ec9337005cb104997802e507a30ec0170c3925be00b961c92bb005cac94937802e33b2483c017293122be00b94648d0b005c34248a7802e4c4a32ec0170cb9222600b93368f13005c4b74623802e4ba206fc01701bd16f600b92508b6b005c927402b802e00aa085c0170b79025e898904a812333146598cc116f232fc1338437253d008e87082bf2155007638882f7004600542da809108160c6c44480dd0e220bdc048840b063616d4085801d05120a2c3118097053a24dc144828b075a275a04bc38f073a1c4404b8a6d14ae1f9c20288b7110e503c24b8a5c8c471c44048801d02160e3c4ee8623053a025c0e989cc8c471c44048810b13ba16d41b18361003a069431182910f120b344e847898c460a34144828b0f120b9c8bc90bd12ba460a3c4c28d0512408c827895d20ad188e388828d05120a2c884910b214e40d488c82cd006e2572048c0910b69025e38882cd14aa27941ea8097079e277c53189c514ad16d6085801d0e220bdc011828b002a0c641e7840b07b622bc06a85b5053a266c52a89df059a033482c45b580460054085871105ee0c641ed80d508160f3c144828b0b6a27744d99109206a0b3445345b585120a2c49b8289051627641d6c2e905da4132085c01d0e220bdc146802305120a2c00a85b5120e4cd44cf831902160a741d6878907a20354311899713b6033481a904d05d241523c4ca370c470a3c31143ad875a1e22085c711051628cc147810b13ce2952085c7111336039c0118015012e0f441e98a6301aa277c53789bb04ba03340ed854300ee042c104499f920e02462da812b012124de81a89e9222d241e205871105ee0c6c35b840b0e220bdc18c8127138d16d638882f70b6a102c48345b58e220bdc2da8d1e8f131c44144828b053a188c147893722f5188e388829d13c516d609585a70b6a0a246dd95d4803b169c2da89bd1b760074095801d0c462724048c1271375007631189c9137a1c4417b801d0046005418c8091063a1ab44ea89bb01aa0f443c482cd126e267c4df80812bc126ee4ea89ba93d740d44f4c2eb2211279e166911c8c4726f438882f70c462dc24f2ca5507ae29ba4f0c1350d7e37623c4c28b2239188e00e801529ce0f6c20583dd0f1226f44ee8711051a169c14485af1f86278418b86232d56278c14e8a690cae29ba4f1c28922192786011801501aa26ea3c4c9bd13ba1c4417b801d002a1e2418c8091081627523c4c1270f112756144828b1f860ba44ea82bd2b8527561458fc88f1326f44ee89d502561e224eec71105ee16d435695af2ce927661458f7493af0a2414589d293ab0a2414582bd175a274e8c082e720a9272638882f708160c6438882f708162724444831a93a304ac4e649cf840658224e6c2890516272e8bf8fb31f39272600b871105ee102c18d85b9051a169c14481c707560f8c1f6872124fa0e2c12a8976937b1c4417b89bd08160c6409389bd138f1c4417b840b06360a2414589c71e461ac44af49c78e220bdc20594b8938b097c2a1922305d63c424e0c2652b5526f6144801d002a539caea49bb85163dea4dcc615249926deae1910c936b54dc1d449b385120a2c4d982e722f60afc8d649b3a0a20afc83c49b1849a5aba4aac26112a90d4638b8350833f1fe40cf49af8fc64e3a4d6c267271526ae3b6958c934f03a49de45ef8bae17ba4d1d5d12b8d26760a68e129333174c7484995872656f24b9c26d12e5264e05b9568932315c46e247ed8fda579a4c7c0b528b903e600b82f70e2203e24c6c3f52665262e01b92b49307098499e49558fbe479a4a5c2872841236622988d892870b0c8cd48dd8fce3d2a444c12711111c363a6870c91132224144828b1d8a1adc095919691131c4444482cd11ba12641ec83df14e64eac53d48dd87be237249dc5cb0cb5) (q (ReplayFast.packedGroup 6 0x58c3ab863911be207402c842d118a200c0c894fd020a031c87c8dd683231f5c41c8347057a11ec74741638fae22e470d80fd12fa20e41a3800112ae231446788c7104220240b18d8703a6080415f81910b2908063eb88b9000203f470d8957118a233c41088c71012058c6c3844f00aa20e4983872f0401058e07e844f00aa174c3eb8e1b007a18d409b82810836017c053857700b20b0c04588030c320414063868f1bae3da406d40fd90720d1c2ba857702c6240c07e8567101e165400088df00aa0b5c45c859b08aa4d2446288c7034a494c4048d991c1e244e2058369299d0b5e02f84cd014d058e3eb86350836017c0538e5f099238e40b18ddd0ace203c09b80011a9e27e4160808f00620b5c462859b09cb133471942d78506200c04e80550506494c42f88031ad2139416b82f71cb251a471249038fae37fc1a78f2c91bf1f5c6c3834f1a9122e63eb8f15069e37e241cc7d71dda38b41a78827902237ca40ecd871e2a1144796481180be134405347d780be133c05347d58392181a3e4c34d26991d4e46888f70ea51c660d2850e8e1b1c3401f80351a911c366fc80311ac91b161ef83228d3317d4312465fa9d611da0d5c1ab19dd18e60e9860c8c6b15cc2ba897d1ffe280c703460d8ae215d43ab850e8acf15d42bb81f08a4717441a595c089931af435f84c91c89139631886331c7e537c71244c996a238a2253c34d173d123e3078613176511fea5d83a288bf171401f9290849f4a0c01f8d60845753a42e993e52a29062633787e9273a498c34c40af8c8659d2048c26513a901f638c83272b1e102202fc53d0f921f042b88573104e01f468480af18fe017c253824f07ae0f841ee8709045632b45f08cc50f4a097c2b885731a121d9c1f987c10f9e0244689860d0ae215cc684857719fa15d46828567073a2e3c0c681890805024612f85710ae634243b383f30aee33f42ba8d050ace1c543f38d45117e22dc46f88a9125e148ca37847f18c2271c0484189917622fc48288df047a139423e852280bf093c03e8571015e31fc2b98d090aea3414413853d0f921f0411583e117c21c243d2818902a605ec02f8b8f031a4e320c4c57100fa093c3e087c90a7a02bc63f83e10e121e94413865f17c2136c23785710aee33f42ba8d0519c2062421b8dff040636ca127c07d0ae202bc63f853d048e093c508818108de0892057c5730aea117c7ff80af0ae201f468485770c724b6c408445f815e15c42b9807d1a1215dc22f84c9091e4b6c31c44c988be53ec247445f815e15c403e85731a122ad4558857719fa15d468286c5099653ec31a84c9025e006c50985750aee39647198ddd1c7e00fc217845f118a200c21c84471c711b1605785710ae601f468486c50c731c343ea94df0c7224c472c47d5903a0bb43ea46c58d8a15c42b9807d1a1215dc96d87d50fae144c761821f0692381a3ebcec1043e0d24701470d9ba2364c6df82e90a262d8a362c57100fa1f245f08347104e093c2b985770e1a1b14a6f92db079a0f8c18b8c3b165a0a3c0668d928e1b01f42b88be1015e132c31a950d0fae1c346c947d784062832386d2a71b191b162b88573107102be03e88270d8a176c45c89030e1a02bc2d8921a815f0d1c2b88ab3015e244c651470d8f92093c1ec8ea3079902be2ed87d70f9209543e087cf070e0e2c14d89bf015e197438649138ae232b41938a131c51240e362879f142122e62b985751ffe15dc7eb8571107301f4684881194261f5671f85131c89123e2b8857300fa123c68446c580fa15c42b985771fae1b1461d448f891e25f426087d50a263d0c1a58ec08fab3d541a58ec28d8b15c42b9807d1a120a3c247ce3f0a2639145a884c112f908ae0ed81e117c20f646564091862a2cb202fc6ad00bd01f603e8a110ae6209c4fb822b012214f436287c90f8215cc24786b10f49123e36f86fd091e3432362c57300fa209c50889f7045602449d5851d031a14f43e487c10a820c5c3588af317561e9404086fd28ee2f9228ed57b179102465b28b4080fb01f41f0857307b6147203ec07d14120f7c9d58c6c80fb08ac413853d048e093c2b9857700fa52d450e86c50a7e340467380912756054c5108225018a043418b8b328d8b01f42b9822b143a52d40c68d0f19be1f7c9b78087187119de6f9875717d102466808267031a06b4420890319ce54bc50d407d80fa08ac29e87c90f8215cc2bb83df2756332437e87a51fae306c5bc8573198615c42ba8577051e38fc2898091010e32ca306c6ad0eb114769d58a2080fb01f42b98a0707be13169d58c1a80fb01f41ed807d07be2824147840b1c590cde599853f165501f629e882704561cbc262851d068e09b43f281f7048e093c2b9818107c20894a5a8a1d018a52b49b4871500fa22ec45c9019108a24144b288830c1a0b0c19b948d16860bd43c288b28a3b1cbc1d58e2d04da15d43f285730aee0a3c9b48c7b18fa31e45b48715031a244c28e8a22898b08ac2b98a2107c231b41d5828f1c5908ae413822b098a142c9d58c1b199232cc30a8810845708ac3d586c5104e27fc33b8bb50faa0c4c5e447d5a6d222fc4949493062a2bca115c839098a15d42bb850b2756330465f8c1b1966332430a87e50e2a561411587d4944b047c04ac0431aae0252511cc53062a2c12510ccc30a7e) (ReplayFast.packedGroup 6 0x2c949848b2294c732dc0418b7c94c3099c5714a5f8b16161c27d870c8c47188c26d4017802e1efa52ec5a914891e763ce81f894b7296c8778f9508a243d252dca5b08aa113c7c94a5b9f22114c8734a598e521c940854a5785ee1c441ff82d9078216d40b14a5583da14e2529c5b1068929466bc80d9034618d2527c64903f1292e1a491d6948f03fc1b34a458b621cb2521c7e30fca33ca520d13b228a113c89e4a3f968e509251ecea71e7e11546aa4a3b8042068a386c1630e1a068c0a584da947313d42874a3789ea07e251ac3c107c528ce1e080bd0a3128c61e08162945f1e4c3cd81f8945b1b4c1d28a2b8e8e1d540fc4a2989e207e227bc3ff0b6a147a0b4c24304a205a40ea44b58e7a5542038c07109ed05c638484b502e2136a513c48525b1288e91290d51ff6113c80242cf9f96288c1678fcc9447113c2288fd2838b06e40e2816281ab572c83c40b381660352510c7210eb115962b287712a65286e27e8b4694271f143dd87588423086c10881629423012c7744a0d826e58a2504c26f24b5281e2ee94e092df25bc1274a038bba1992153c4f3088d07362e282a6837707340dd863493ff06f40e7816293f318d406c41178246045c0b149f793ee41242e0904693ef171c2e690a093e309c40f3822493ab1fbc06fc0df0f4927363b885328d9f1b3c41b49c78ba200f497548af915e42924dfc4e5068126ce2d984e507760d12423c3e5108e0fa223bc53108ed243648689b321120b9c8df49b385d20bb482e44778c9211da4c4c3cb05c525f63b681f482cb04dc10180370ea620dc0b2411b8236058a4a7c3c502c5252e81d9143040642aa486d03f22ae0bac8904897a24a4114175916e89ef13dca16453b84864f8217dc3fd0332058a0bbc67105f505a60b4817701f1147e13a80f502c5055e23587730a7612420aac38f2b05016e3b382612b9a2484486894f0832076c28f8923109e22a449288a107e61f945cd8b9707720edc805945b0146055c0aa894b29662624480805b112e521c19949778d5625d62ea950292630eec947492f83f200046cb491f8ba65452481c0f9061d23a6180864c91bf01bc0358162917300dc101927e914f1adc09593de90730f1c0b148278b9e4d6240ec34d1d55204648f92f9055501561ff83fd00aa0c82407c0bd02c51f6639092d48f5f1d7c3d747d7a886338a3e7c5d50f1257a2000c00113991bde00086f68f9300044d947c1800227c20e0c00103811076000841c8eeb0004b1547518002435a3a2c0012c191c6600094708e1b000476f46d980021d42369c0011b8d1b2e000905a8d4f000496743c980020f2233bc0011a5d18e600096028c6b0004ab5462380021b4a2f8c0010d95165e00096068af700049c24577800258b22bac0011add15ce00085f08ae300043534567800225da272c0010db1052e000814a89930004453446f8002506a186c00106191126000897485af000498b425980021d12127c0010c45091e0008774840300049354141800205020fcc0010fb1058e000825881fb00043698f58819300044e68448815f00e401b90aa814f04cc0fc8164811f1b446da405f8d6e5852000c59700010156650829d18b9000602f80a700aa139402a8d4f040203f4047872f0eae1d3c0008e5f08aa1324965408f80aa353c2378d93011e00042b38e3908a220446ee80fd00be029c2b88575099e12ec72f8e450b9e1c649aa408f90223774212802f0af5015610080fd0cee023c02a80af1022093c31a805510221054019828101fa017c0538567048e016425d94890d86231446782ed057a20fc16b81630e1a3d3c0648f3c85af378c31c8e16849f109407e805f014e15c42ba845508a2143c00084cf097606942b3881d1e3637fc09b824e815f023c33b846f015e115422880010ace36ca057c46f040219dc04788111b1a495c02a85d301fa15c42ba87192649015601980fd0e5e1d5c000805505861154a06408f811e0b5c4088df8811f19dc019828108de03f402f80a70ae615dc3e08fd705ae36b477c8419014612ec77f8137015e000404788e8815f017c05387a305ce02bc74d47c180be029c2668dad05da3c3a386c0fd24fe3d3a33bc05f014e19dc2668d648cef11bc6a1820101fa017c0538911119e21ac17694e91b060b9c6ac864308161e8cb3a80011afa1ac420f460d88aa18322bdc0fd00be029c2b885731c66171426784bb0b36397c72288cf1196132409b883f128a1bbc2bd81648c7317d499f41638baa1d5c0b1425583b659ba123c05f014e0b9c1768e9d1e52190cb594201848e0954413815303aa357c02f80a7099e080231ac0010c1b0b0c361459580660af4675447b8b9e1f22100ceed01fa017c05387c10ae215d43e784bb09a2143c76e8df3099a1cbc3ac86bd1daa159cad384511db10646397925c82c71ab4711866481fb017c05384d10fae20e402f80a701fa058c6ee81910e5e1d5c00089f909ca015402f80a70aee255c22788c71012185c3478dd283231f5c0b18e5f01fa20e402f80a70ae215d428784cd034a074c3868e331a9e173c02c8451085a233c4108089020a522a0b1c0fd0fae25f441c834702c60d3c5f486770c720b5c46f88b908a218340d2934908f6378a0b1c05f014e13343eb8e1b007a18d409b828101fa10d420d897d1072017c05388b90ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f60f5811698f3344c9d58cc898bb097cac090190e2a3032626cc0f189a300c62592b7182d30be3838888957f222455f4c1d84ce2de2094c15914b5016e2a0805a823704a408d47278e4e07e2600c36707ae0d125ffc8df25a52fde3908e3482fb05b40be802a97e31f9c20246f58cfa1bd25f4c2fb27524cd207fc67b0cfa03fc3df4bdf85360ad416bc32105ad2ece1078116975b1f245434b9f8b52112a5cdc9f107c92e6612480c30b7914be29784da972f2ea45a68c3317f653046164b719fde4814161914290971714425861696cb062c4e04b638a823382026c6b100990f2e61383cb18b52b6601f902095a3468c83782e722752a7e1fd8162951f1bf4b0749d385a64c32487c9d3222d1cce02085eb0e6520e617482ed20c51cce15f81cc805300a42874567abb23e9a24cc35d121d125e2e982bd28110f2e14e8c9c878f192c16f4317a3e641bc17591a28157105c05543158c9607e202acf771f420bb47f9404d824e0c5435b804d00aa126424b812b062e1aa40968acd0fea15dc1e3872115b213542b383e307ca0f2c3ca8d310449159e2b383c507da133411243cb89a61c841f183e50f2a36841c591b716c50f1e1c8870514250c5602a804d0fea0c543548a8b0aed0156093883900aa0c5c23f89b280ab126418b8acd107204ac35b812d0d520c5c08e8315009a1fd424b8ad107f601541d086d3079628aa02acad1078e01545478adb09aa134c8d994250e650f1e1fd83c7153d2b465688aab15b51cce6008bf717e21ccc5ff4b2ba08e0bac89348399072126418b8acc95bb0b7451d86ca9073013424c849710720c5409586b7062e2b6456b919709fa302c61a8bf50e6630da56ccadb236e2b6241cc04d0fea125c18a812b0d6e1aa40968838951f2b441fd82a70796165c20e8a2b23650a9e00082a702c5225650991b30b2d20e65458add15b62aac26a870507f60eec51583668793004c0d1408994d20b3c1758a22809b04b435c86a9062e1adc08e812b062a049c24c8497009a0ff441c89b316560bec04491b7112a2a3c1e440898256049c082849709320c5408e86b7062e1aa435c812d009a20e44d98b2b05f6072c7b7838f0332069404484d3099a2d9438c83c50f4a4daa5b2c38f1a622b345b1d42516a331b49d58c7e81130e9c4868059229e34ec56d808896570eac28781a10e562cac5a895429657143c39583ab16562d468db95b696572b6c5664a8f8f8a165a41cc839151e0ff454583c115212b061fe81a10e56058c1e581f8951f0ff416f86cb0c962a3a41cc3fd10720bec0cc83c10d9520e61fe8ac10a1e068441c928895830ff436581a10a1d013618b86b702560c540938499092e04140268aaf15822b5c56cd19709892b5e15a932905652b0669d83a7006a453c1d481a5098a465c8db82b315b60144044d4ff011113162628c3a955f049c4d9cf7513660bacaeb49b3a0760ba482c404d825a1ae435483170d6e04740958315024e126424b804d074601545608ad9155e2aac1fd89b315a9013609686b90d520c5c35b811d02560c540938499092e0132560c05516562b441fd8ad5158216a43e482e10796006492d844695830fec22280c9079613c44d84055abaa34e456b8e8507962a12026cadd009a0ea402a8ad9155e26cc1fd8aab85be0b742d08aaa93672a2c4d981f8955f167c2d48ac093672abc4d94ad98b62168c560405587522b6c6138ad900aa4eac6594ad995b216a456486d2968733846738bd10a8a2ce667092c119652b6654581f913660f0436949b385be1b2c2d8870b83361cb2026cadd15162b6456b8b2b0e16004c026824509a626ca385d25502f616843858d4b06cd2cae56d8c2695af575469c8ad695bb2a2c56883fb0f922b441e080c895b71ea451182ed14d12b665458ad52baa38ac56bc2d705692b565a78c3b24ee306a19cc1a10e560ce41c54ad3855e00aa568c2df05ba16a4ab04acf8f2618fc3344acd99662b2e9d58ce0930707644c14ac9817a4a2a532ca6516412b1e1b080d6958b0eec19f85b118cd0b6e16d83bb14b20e2a561c4ff0e5a188e2f886229583558c92a4abf8c9e042a122c24504a607521e6c3ed079a0fa255ec0bd05c52aee2ea866495731f8c39d4ab78b9e174cad191768c73175c3c88638956b02dc2484ab19ab63a9c79f92fd1ab63a9c2288f3e955f0f0492d872c9557004492a4aa38f8a2a8a554d1f31fe611448fc4a3194621b2a32ec7f10cba07e2553c9ff25bd14a61e285292ced0f361aa83cc954b1e7c2ed87450cc52a2e3258a8a9547193c52c4a9f82c62a760a489be95371ddca1a4a518432294237bc04326561bda54cc63501b92a5e2f89462952b0dc41a04a3b803228ea549c9991d4d2a460b18a8f86f207e2391c00f01b119763e4844b0e461972545c3c305bd07460e881cb04492a264d584748fb31fe43ec4a878002112a542c8df05652a0e08b863503e92a0613882248f3b1e543ce4a7f94b207e253ec7c5077e0e1a53dc3e90e7a0f8a53ccb4f175605645fe4a77a29244b41a690aa8f1b30bc6198c3117f62ea43c68c2c94d329a460e8455210d29d600084469497451c52590e294e71c841c884a894e31fbc2bb4a6faa1a554a536c2d7057129ae0fc82d714b20ae2534d07f2102114c7bc4a6786ee07e2393d3390e4e042a532cb0315e2) (ReplayFast.packedGroup 6 0x9bc11f853b24b61adc0868a870b524c546d38493032e55e41ed8a23044a0f546338def168a52aa511c017039a0a5c13786b7262a091411f853b24b604340cb855907aa1ae46b042978d6e0a5a1fbcb2d019a2f820e6cdf30d6e013434783f718ae03540e649b7863607124a0c3190d520c3a064c48d019121966af8b6c901f4f5460f46f58b6a4c52373c0b9101d05a60b4830e8d832504432467d8c6a4f4233dc1450ced101e2258a87003207d218bc445088e16a469940178d62005a086c4070d821b9a00bc6b7009a005c14b94a301aa575457e8b4f0106378a00bc6b7018a005c24995d502190a5eaea8c26821b013457e8b4f184e30d427d810d186d091e51182cf05d21ea200bc3170d6e26dc3fa89d1002e5aac14b8721033a1d6496b8247077e1bd42bb40178d621adcaea8317136e19ec3fa8017063619f43ac93270a7a302c5a78c3b098a54e41ef8a788cfb1e4420e467b809a1adcaea8c0b169e2bf461d8c41031627cc613401793a219ec33e8016862f1adc4db87f517ee1adc4db8eef062d0f2e06d80d90032294218bc3170d6e397a18bc6b1081e0f3c4db83db06261adc3fa8e1723662b746f9804d062e0f2a70bc04d13a203fc20e8a8b01b626ca6d9cccb2756345262bcbab019a2bf25cbc645258d2d360418b4a8c4713f43119446956b02c455a493b927610ba51ccaf927562bfa18ad4db062a319a0e6c1cd20f1101e8f884071fcd0c5e06a831714720bac90584551fe528e68d684551f9126de35889b70d6e57543548a3905ee0c4c70b95b301aa0bb4a584a399366143c18d83191c26103c62b8a3909e202e43658db307a60f445cb80d515520bb497049b78d62031435b95d5009a1a3c8a78e450caa38fc72c8455136e0bdc5a64e59a35e482a5a6cb4d185a2bec6188bf3215e50a42734e458d521ae4287831b009a391418c8e5901b5391602683131c89315e189840f1c2628e45184b9984a22e620e6cf7720de00d40e690509337090c4cd8224839b17ac83c81cd20dd2d1662b93ab1689315e62b82cd194939c63b783e29cbf575426249b78caa21b44db4e59931e0c0c0fc84f51ab53916a6883d101b524ee946893a9c7f55bc8f94e39849601d271ad1f11fce0b0c89d4e338df21c1c0854e2f96fe327465992e319c938b67fa834f1f1d0f2e36683cb1f6d38ae00d8dd88de31ac43784e298e0a0faa713c2d717fd389669e8e1bab3a41e270bd1f32416463c4398ff28bf746dc2fd449d809a1272709c411151607e2707c5f3150d10ce2ee84329c0f3ddc83c82c32075380e3459265020257f26ffc21f01b537e63218a028bf753d42228da70bf60e22439c13d1de621ca6fac68b1bdd1c8e22580190e4536ce1898db29be7013406d45278a4e4bda6f7c101061d1c8e0268723089533be1808319079e0b7c67782dc9bcb02045964de385da3e826efc301210537760fc87c90e59376600c81f511bd296652c83849baf398c1808e9493b3412c4ec912a9ba3049c5084dcb8b8a172c9054dc7a1c247c4906847b23a9360e6c18b909b8b41e47bb82c120a136fe10f8e4c9b7751d4663430b8822103c5458e852aba0c2c0fc8381146136d60a483449b3b0c8c6ce83189b670f3c16e4dad8f3e199a6cec11d061d365609390f88de3049c19146eb8de2163c375481b903605824e4c6570fba27226c9c31316b129be10f8a6e9b1b483c8a3834f0696438c8ca91d69b0f02d4323c3050c8d360e32b8b94990f22f44a68d8286370fe418d461f8c3e321a6c1c6570d2d187e3d9861e9afb195c30f92ef0d2d35ce33895969adf1fe43fa83229a7305241a14cbba82230f218dc3ff06330c6c18c429f853e34e41a4834f234132e665d8611197135a6a418c4a9ac33584225431b809a0c6a6b3d46b2799359616c85bc9ac34bdc3e4421d843a084c0b14d5f8f2215ca6adc219041e058a551c7cd154535662cf935299d700fc9ab4149829233aa3cbc7970ccd1f0e3e887c30eb1355e0f48d569a73446c8954c239a72308a6abc55915011e3e870914506924752331c5db0e8a1e3c331439785620e5a63ad0b122c60d348994bf997f24eac6014c6b98ea4eac6354d4f98fe32045b489ad18a52a7eabb86d1029b05340a48a9f067d31de6418d4f17f6184463b4d4f8c2a580269ecd3d2b5a30f43078c3e949f11d4322c645149d06be0ac81ae9a9319143248a2a94e329c41d04d438aee29b2300c0410c0134e630a8d3919ad308e69c8c2298671ecc9fd4c1397de2aea53fc3fd14fd1ca639493c88f5f30cc6098c2d0f5e2ea25f7c5a90b42189256cc03b15b1180601c803d2051093e39e8601049d0f363e3873d07992ec63389572891f123c5f78615176134f66138ce50c22338a69cc6130c1e3092697cbe30c222f923cbc5db0f2e1d143324d2da5ee0b5a330c5b10cc134a639e8a2e909b1f844264a9d83924d92389c1810e25094e1298a9c896b013425a4811807e2042053c037014d347e3f5938282af1a0c0ab43598da20d6228fc3ff0a3d05560cc815485af0a6c16b4d0d8bfa07e2403c283100d34063f1938090db0b044364abf906621f24dcc9d1157d26764ce83668d6700444dc46a58d4a1acc4d848ff9c5e23fc1994cfb999615145e4412996f231b46598129179133be2d4801925a533b68f791f508a23fba675c14d02c5)) (q (ReplayFast.packedGroup 6 0x16a42d883e90e5a1dec3ce8f9f05da45348ba90b7226a579425340d3829e034a0f7c40b037e0344027847f063203d428f81eb87c60f040f581ef077a2b4ca0241d18f8a1eec3314169855e525460640d3817e14b432f40d182d20d1406880d302ea074413a931f023e2e721a2c27503a205a40958175068a13346d043eba40a4384101907882d304ac0b4401d851a16ec00e8a05284a27f20b4c12702d10d1626a81d482d3135402681d109fe14ec284849b0cca4cec0cb8195097a142c26682752bee08fc12284d30c5205a41f583dd06ce0f3c1a292c5141e34f454d43eb809a18a41888ad72baa30041f5949b141e211c3c68c2514a6509460f4c2590720e9c229890c908f104402686291b2e0fec4238c1f98ee2a6a600c4110c522fac99383fb1c2625f64238c771071211e31487d39a7a35520b4c4bd0a16142427f84cd2bee08fc12283192bba25f460088470366526c3e981689803065460083d724da16ac20387d324ca37ac6fa497d8c520fb4936897d0fa65752529c3bb14a6352a5cfd2051fde114c8fa4a3f88160c624f8c31b02c5074609381d08fa7576c6af859f0b52385c92a41d18fa605d46ab84cd09fe142428581d10816092c026849b037e09d433289f1137e28fc5648b9f0b4253c251fc9e1107127c602681d10496126c332840b13c207940df827513e2003c5cf8a3f2b652e7e126824b14622b246f58b9f24c927c6205804d093627c492a85a105c656cc0268a3f947e37d418c48af85ce0ba44574c0d888a03ca5fcc71105ee0c6251fc41f147e20e49d58c22975f17048b985c922e917062e385c30b8245da3e9c1cb0fa52a6e54d909a8ee7526c98582e30ee614ca3e9c40b0fa526fe5d793ab18b91f4e4df87d308fe0ff40df8275023a058c093804d0a16074c28484ff0936199431484bd099a0f8ca4d83c1181a4eac28e8c5d1a3a2a6e8b682ed246d25f6ad9897d147f312c6108c4917e227363079292937f0134a63811d0fa6074c0df850b0a1213fc26989be8ccb1774332954d29b2589c320800f28cd26fe13a831b02c6119c1c98bf92b660c641f183bd078228fca02497da21e4eac60f8c25184656123e9c1bf0a1213fc13a897d1cd6012c026931f0232167c06e849b1b721f4ca33497d837e142c28484ff139a04740269615071e0e6413a831b02c6155418c831b093657744be8df515360fa465c85dd137d32e660693ab107231766118cb8981b20e45d7cbaf181a335a5d7c6150c2233ca54dc0bf06aa0f5c1e28a9b081a0b5c0fc8a4508e91556ad98555175e334cad849cd873212f426689cd01ea0c624e6c1bf04ea0a2c18d816307822b2405e930b0b5216844e681f5002649522aad5b3175e443c9d58c230aaa30925d7cc4b175e3084624860f18b92cae9d58d6890734744595883923a13916101854e99eb147c18c4c0d8c2633d24b9c2fb07451d164b987448aab1614ac28925181a25942aa4a6192e629841318b1694bb07949208a5d149d38e6174906494c325cc3a28b7c8a7f2c5458b853f16311cd62d482b1292a0b8c39a421b81b6086c4fc44278b8a109a4dfd4d9140255343968a2e8e8b09ac53043fb87f626fa190c0db00920c82085c7450215060e10681829a3b426c7c082c32089343635884e29667013c6d082251c72271256fcadf16792b0e2b4856d0ade3472541d4531a3517e62a28b32856b0ad42fc92f71a190cde19b8b2c87df39a41f74a0b941639121cbc689072d278635b94c688ef02fc23b48958f7a2b0a154c34d055104960928a828f871f0c44a46398f3218e216dc28b05b51d8e1a689e08c8f00443b1417f8c8e07e2015c17f02de00aa744c64326953a16250831e9a4b1464af84cd79a4a4eac66b4e7da8262312393c7bd0e4d39ce135954680bb011c02e900f1f520afc7de4e45a7f23452061c1e50185385e00884749be7019c15d427984f205226afd24924ca357a6f7d3a9044934b62c48800933334b44cc91510b8645324cfc373077e07e21fdc3fb06790fbe4e883ef133d29d66958a7498fb0fec63e440d881a20025fbc00117ed378e2278fdc9b4f13eca23481b855e0e82046c81b011932263d9922698e30abc1d14b6f806a00fc7c44a9395262ac2172c2e51b311a5e34b8c7116de2d5464446978c1e1a5c7848ab89abf50bc15985f900d61242346c68d03f11b760a486a686af13041ab86dc93bf277c1d14d339f7e3f5a346c2d70d1934b64cc85d10b8e4872605cd2d25a52fde28084469743556ca9047d18fa24ec25a2cc0f16a63124610818b030d07b60f4853480eb1db493693450a6607b4125967300e912866fa84a094a3053c9bf4a3d9f6245d416091188fa34e4434b47278f8a1f343e88726829b05341a04a23968e37d24c4c38f26f125f66fa924924c9042e3e4810a8e0305d498a4321842a27e214bc2b505ae1dbc14d8321056a0acc54282d70032006c4be41cd9ffa2e8490b8453243901f605e8988802f01f4285801680fb073400b8175009a005c0e69315048a09bc11f853b24b657dc511829707be1adcaea83d9147a156c3808c1b186e2bf461c8bfd182a302c134876700f928f69858940944707341f08297802e07340ba8017052e0734122826f047e14ec92d9315032a57dc35b810d150e16ac5118d590682575451e8bfc9447005c14b81cd048a) (ReplayFast.packedGroup 6 0x13456a848f12bd05a614a83e107b601740938a8103d200740268ad5085633bc7cf895f2602195c6d9405d852a28fc1ed801d0752049c1aa84950abe0f841ed8a8103d2078c6d082f70e2209c400e804d1a7a20e46779537067652540b4844d048a12e43ae895f0fae13e404389c500ba2cca14ac35505b60f7414a801d0752198c0268127083e1a3214ac01d05b60f741d483d7078a26641aa804d092a049c7b7842b19de4c2ca9b82450eba257c17695bf147a159c69e84150c62028c89a90b7222a0aa414a42db878a178400e804d0d0610342058a3f024e047409683a907d20bdc02787110d0e0cf46b282da867b28fc205835506791a1e1ba894f01e10f161aa801d078a0f741d486870d2a33bc331d5370cc51a5634383c5024e0f74346c04d038a20e2343c127003a0f141ee83a907ae0d5424a842b19de4c2ca9b855d0fe61e943b684bd009a34f41228a9b0eba257c176915f2bca21648b3442b809a10aa1e2c01d009a102c51f811d025a0ea41f48683081a0f1418283c107862a421e2c04d081a102c1f4812d093637d41ba80f1078a34aa341c40b07d200741d4812d023a28fc341830507820f0c0b183790b1207e2341c01d08160ea408e8a3f06aa1a0c19ec33d04925012341c40b07d200741d4812d023a28fc1ba83770612058c1e285891361198e00e850e8cbf3e0484d8453210916ee0c38ce281231fac04845b38f6a52822bace4b24a9155600e804d19061a5c639453189f64eea28fcd1b0cae345a27cc01d009a360a27bc589146d123ea4292c11b7511fe64f8b8103262dca203c79b0ccd0ff66388318838b26fc0e295b2879b0e0c39493d2867b01341e68d9c85a31f242254275aa6e52542264245848a309a129c49102d702fc0b589b0848b30fc61e8c3711e630d20a7c7550e8e124451580bf029d071661189bf165506e62478ba917b218445eb4195956e487a0bdcd8924f505e68d5914305d2481a0b5c53108e905563cd8793145e0c243464151874e34ec22a8838829f14c452740f397aa4eac5e340f18612299a068c72709f100760958127003a013450f401d803a05d4078899502aa06641fe850b0a123dbc068804f1aae13fc026831905ee03d428f87110e3207940f1899700a20abc0798345144e146417185b109720d0c10e8d3d098a1d744af8f9f05da159c89a8ee122cd03c62858509003a05d46ab827509fe0344026810501e207541228195032e368429e8563099e26640a783d106220f6c2088d61067a0accaea8c4d1562301463b93a526f9053e00e817504ea03c40ea8509009a126c6d084cf0ac6091429d850b1002053c1ea83672bba1b720a7c01d02ea09d407881d50a12013424d8da1099e158c28584ff01a2200429d81d5009e069418c95dd07ca094c52b865f068a0b3a078c1bf01a200740ba804f04ea04740a7801901e1053e205831b0632058c17b8711132d03c62058509009a126c00e81bf023a1c6428580d102ea013c6ab84ff08fe013418d83192bba15d40a78d5f01e229720a7c01b009a240c07982e30b62192c6ee80f187c234b203ac393266a4f2c36a8be8803b049c095850900ea053c0688275009a13fc285801d01e24cec12295f7032a199ca6c8a0109364a643cf879b0f261cb426d81f90972121c29c40f1809a142c31484ff00ea034413a817902d606e4203851f07f2071453a80f1120e51a416882cf1409007603a831b003a05e40b581c513a2241a00ec17b003a053c13a95f726760c44026849b08f214ec285862909fe034402781512aca19342534151879e0f740cb82b3063616ec27b8491099e55740a8401d829e09d4afb933b032e05ec18882b3009a142c31484ff01a2575400e95650c9a0b3c613401d829e09d4afb933b032e05ec18882b3009a142c31495d501a2013c24d81950a760c6c03a810509ee12443418687003a133c25f95770a6a274469e8bfd175638cc50590fe803b065c15995d5009e065400e895d14a62a4c5fe44f780e24f9c24585af1c2625720bdc0d1029e13fc285933b009a126c18c86e32bba14ec3148075009e13dc0bd8555092105ee24d84790c52559406084a682a357540a886df059e1eba0a8c17b09b605442d945bb8b7606540bd804f0b66294c4ae465f8c5256cc4df8dc6880f06e467a4255874e34ec228890c80eb142403a41eb851e451203ac12b029e08fc268850b09fe05e40bd84c102d6054c126824b0492034413a804d03d60c4420894dd146210ac328866729b21b8450083d31916101c03a954f0e1e0b3c6728c5b19c6309c338869480eb1b84026866729ba092412a829700e9101e1268249168e01d4203442b9a7a20e212ac24d0496092451882cf04aa57541598bdf078a376212acc31175230ac12a8c2c83d7142c0268629029e08fc28584d709fe05e40bd824b049203440d2899903d610aa2aacb471cbd07ae1b4889303d60c62215c04d020a155471a95d5137e2d1c7f891f7021a10aa167c7a9059e0b9c534414f8256053a263cb3917a22d8c66f425594860952253cd3b10720e9c4868e7d0b35053e0e5814e868b2d1c1878df52ae107be2e784c6829f102c5fc81ef07320134b0a838f037e142c28484ff01a20c6428f849b2bba0c6c026836306aa053c50094d90cce1cb4694414f8aaa26fc18d8cb91bbe2b241e0895f0eba))) (q (q (ReplayFast.packedGroup 6 0x44e20efc1df23d244e427b906d05da47ac2ea86b71d2e0ff227bc1df23d21adc09384e323b1007e27b801f07be3a120efd1390aaa477ca74834703be41b430d86f10be23f92378c1271d9a47640ddc1bb2529186e093844f08aa478c7f280692afe074c8ec41df8aaa477c89c82ed23d6186c22a81de8c3715548ef913905da47aca7483470be2077e7f281df23b117c689c80410b8e10b44638809119e20844629253055e46142f580571b3247641b4840b0c35155689c855520da0b9c17691a123d615863588df88aab44e4093804b13a228444fd80db2342265c17491eb21f208648a544f7ac32036c1ec8666884f0164228942a855f47641578301234244e4213906d05d247ac20586f0884f44e4157830107fb0b9c8d042af947e47620ddc1bb25bd077e0958d0c838702fc55340c9843203246ad41b7958e087c0e181b70cf9068e00b84a4832b53d4a1789ee81bf4de400b409198224eac60b406d87ae0eaa027c507009d019e0418afc809f1a0c1f0801f0122134c027804d012a124ca958067060e206c00b4067803e02443c88991009e013404a89fb0ac2162c03680df09a61a04249952b07fe356c27b8509034650741c08016809f0244269806d00ce013c0b1c50926f1019e048856100da007c02689d10b162714249822525b2134c0b181e504961e4434087f307fe17c4a958865032a0c3c14d91b705ae0abc03383fd13720b3c5ce8e2e832b158403683d9003e2744249858b0aaa0c042d484fb0a1211149bc8b3281bf2744009801b1af2271206acdef1af20d0a048c01f0d0201340b1806d0b161fcc2b083e10f4a0f643b48091068634c43da409182c615841ec801f07fe4c9c224855507c21a0402684932a5601b42c587c901220c3c4ef824b002e1f4c112409182c61f240ca856107b2007c1ff9327089215543f987a50b1601b4249876d01aa1da41f0804d2a562744347877b236e1adc2f080df25e60e8c0488ea71aaa36340ef8427200e3b92048c50901211f2600f84930a620ffc2c5806d07c20134a9586b71062083c3e48509012250943668f3e9063007c24981630ac20f641ff9327089215541f0804d2a5626cc40dc509075520061a29264886313c45d6401f803e1254362401fa50a0f7c18c801f093e2004218480f8bb21a62218c56102c62fac1ec87f30f4a1dac2aa806d0b16089400e83e11a6207941ef84310e6a0e844d944318ac2058c5f583d90fe61e943b58555003a0f841ef806d0b1608941258e0b061e037c218881b136510c621889969003134c00f455580da162c2b0820198ce080223bc56d0ad6340a110cb6116ba2d7c4798b5a81ab11dc5cb8224803f127c1f083df003a007c28383aa803f0f841ef83d900da162c2b080d5044208946d081d703d21b1400e8c73195632cc6718cdb16fe337c33782652d421d9c00f88b71152513c1db8c9d064a35dc69e4221824e1b1208cc5070c5103561ef806d0b16158406a82250442155408c47d38b161f2208cc6290f920434153811906451f2602181210af5155603685610b160354112822107b2058c3f985790ef607dc28685010aaa4de4554810d19da4b845f78c670a9e2464465891f05d2468a06ac50701a915560f885970f221f0a06ac163041e0f7c03685610ef607dc31483230af204ac69e80d523e2438490280371b961f22110c06d0ac20882100cac90449058e2b0806d04021ac43cf85bb02c6156c500849f0442162c6d384db28a204640a542018b761ac424f858b0ac2452c3f995df0f2626c438785dd049a5364100850709f60f841ec8d310f3e0f7c328806d0fa615522ddc4950926058c03687f30ac20f641ef87930b760934519831f0f9749946fa868b14522d1a2ddc4950b1608948a5961904420c7c932892f09e2288a0b1c06d0b161fcc2b08641248208948a58ebd016e4b441ec83df1c761e4c28c8493092a12244fd822102c607e428485bb14bd1c4e46492908b770e044c2831e88ff2dfc2dd8cb280db01b41ef871280db01b423f83df003a5ab2036c06d0d6211fa048cc8318da2da4639868d160901b60c0847f14020f6464594d90a0e2f4c1ef806d251202449f38b470705024626a81530f96338c6598cdd01222dfa036c3d908fe141c5e983df09aa054c27d94d9030e1f2c2258445168e00640368495091634923e5d37902191c3650987a488ff060426a858b0fe615841ec821f041a13ec28484d717d61e9499387cb0cf626cca2e8a8b06020c0c00c83850e19061e671847f16fe061c65947c9abe64a423dacd790449081612e80cd04091ebe1e781f48f530b9c8d6478d803a0e823bad45d2c1d12763558aba8937127424d47198fbe1c644f94729924e08d49cd4719846a4f8a371c2650e2a363a370c0e70ce226ea34bc8f12d891a560c68c4e8d1b098c04187e72c364f022d2c0e9257216944164687803a01346a78c72829b0dc40a6417fa8ba05fa341c3df0631198e32085168c03409481882e92041157e3008ad889f313e46628265171d13e61368c1c89731c244d5448f88164392226c831021d10ae2ea896f26050f162f9948086e707e41b98774867b161c24e8dd286770d3475742db83a64de2154c6ab18250a5673f94552a49078e2838509075105a64078c0680bb0a5400e83db07c20ea408e805d02d214f410e8375003a) (ReplayFast.packedGroup 6 0x141c24d472586ba4b5a33ec0b52549157e35484a48307092c0c141b7863606da2a9c101100101d613b807486430c6c19041c18636070219cc7f306710ffe212855e87f329842bc87448033013400c426d84da15e442a801d1ce50d96285889486af0d941ab43c387f2384a1d8c31b0cf90ce63b6855284f71ca4a3b425f89f63ffa08dc25b04ba097c571401980321d343928311003a046c1d583a906020c141ff850f03420ce41e140198e9a1c9400e831102360ea400c8667060a03d41ff827b0fe6125412281a115820ec208dc11b092a1c9400c824509f6046e392874d0602007428794f50e9a0c443928a010c862aeca6c8df90032199c18283ff159228bc39684f509e2046c08695b28e4b1c9433387ef00321d3418883ff10b6190c6fc8abb2366284c3d78643092a04ac09695b315922eb408647af82561fbc3e1810d184d1c96333874d060a0ffc3c98a2a8033199c3a68301060a0ffc09580190f261eba00cc74d02560c043da874d06221ee400e83ff060a0c0498585190022008400c866710b60a2c1d483ab0f261e8c1b08355145e2954a9b87251bf2511a3dcc74d07fe0c14180866702561dbc3d78311003a01b43a683ff060a0c04333812b0ede1ebc3dac6292ba91ebe36c8a2b2ba91ea636c92ba8e9b199c9fe83d306311bc616689ca85e70bcc02686f085e71d3465587a90cce339c328840b0626316c9fe82cd0f5e0f6c5e8930505e6523a3d7cc2718e60a3c88e474d984e0f3c1e88c7301b64c143a647a987be0f7406d930518e6309c3a6c28f081640ea378c66707ba31cc1e98c27051e32ac205831118b64ff44f346ef8f524512349c3db0f5d18660238092826709bc4e240a78266391c05345f18be21fac3f08d188be3331c3ee8cca8b6b52f4b44448193120d9a1fec485067901ae03590ba8543015c01a85cb0b36115416085eb118a57bca7e82a111ea494c34982632aaa3662035c3fd220e1bbc1fe91070be23e642da910500d612022dac9e121c9125e2428eb487fb42ec24b85b521e204ac7cc82a9220a11541fe45bb8cce127c25285bb2609125e24b84e321c916d685d8619220e17742da9033092e0b9c74b90ce8c3318642dad0bb024e2844a8790cf05d2441a24bc6b1220e16d47cc86b7220a125c85d46198c3240ca377c2ed20651b1e06c8ab50d3f142424d461b808657b230cc2ed217517c616d90e48b6b01349e190e48b2b02dc4e8804307de13dc2da8210892f1204176903300d73864174806b219d123e021964e8903430c240903305da0b9c88390cf0d62190c50190f108aa21cc95484968903430c2408555220d120609385c700660b0402b85eb05d2433c50890f108aa166c36188c5119e231c1a390e5091e12022aac6b10cce049c3628e4c89ef55fc290806300ca084226cc24b048608921a2cb471bea57ec1a24481a4a620844eb433192820c8a126c03f0661060e124824d1461050e0a18182884700741d543c3809a367409683b18c861b9c171436b8b9e1bba199c64114050b6615f917a833f1c847a383c30776067a157ca3b0dcd064607387e5010a4dda035c301022a0c64035806f081e28c209dc02100220b64481408b97322a8c1c44073a2460134199917d06d646d48d3812b1f9e00cc27b808b101e471422991bb055e17fc03984232392367c15c91c1233e0da473a408b86d646d4199917d009a203c8e2833322fa022c8dd84f7234e0dac8da92dd0276467c5fd83490696432426c91c8811713dc1d8834700b200cc8d3801d020a022c410893d090247142e3819110dd12064f091a68763469c082894309010e7e023928686d70e7c8dd83b108a20daa1d8c36b076213de16191a7090327848e243b1873e46ec02c85d3020a53f21cfc3b1066645f42ff839f238a04ac7e783fd8586309a1cfc12720be01341cf43b186d60ccc8be85ff024e417c0268455238a0e7e17695b9238d0cd61a3860c866704ac8d3833506650abe02683fd238a175c3a686210be646ec22882ae86670a6c1cf833323890e7e8e48fcf073e11548da84d5024e432482f964d069e21a435a83b0873f3f3c15e803300ae0074082839e866b3f3c15e803300ae00740828335238a0ff41cfc08b027620644109253127a3664489839e87fb11541574335809a1d343144333866a0ccc8da43b1899a470c25e88b923810cd619a836b82563f3a19ad17d024e417c17691c7009a469c2058a3f1b3a0bdc439869f23890cce026840b223e3672157c4d32369077e018834f0586314209dc3470c12218c40488611122494c16180330b8e3a8474f81df055e45f42f5859528c2571409e86190316098c38b87e30ce2039c978888b111e2234450823d0f720dac09d86c707620cd2157c1df068e1824431880910d2207c4308891100a0b0c01985c7055e0da41b7919f066647041fe842323750ff643795091b4653342408dae855f0a6c0ef83470c12218c4048869103e218440282c30066171c92491bb10de54246d18daf273a23bc45094871811077e1a3860910c222442e389432b5246ec8be9249068e0da41b7919f0666108c8e0401f855e461489c801f057a0afc8ec8fe5114e47a200fd1390aaa477c020801f23d6077c434883d085d007e2aa86b1055e0ff483681271c9a007c33343c5ace600641e243fda3be077c434883d1222)) (q (ReplayFast.packedGroup 6 0x10c090898d85d23ba4759498987020de400b496f8ada33042b484fb19891c2e1dd933485bf0b7c11086cb0b5216c40cc870a80e70284051807292bb0b3c60982548ae74e94640442b8d5604ac2ea864129c6127c2528489090e1fcc0e1842b1e061db42b948b1a58e16a49638a451161256640c8016929f336c6598ce7163603a43f093ac90eb321c43a41b18106098c4928927108a19ac0d882350dad18be134862e928f1f0c40049438cae489a153c58b054d2506184831e83eb1dcc0fa493d94fe0fea49ac60105d60bb4854492fa27e450428991429227459410190b2869729dc1a5806b0692007a1a5c34b13b51e9673887a485f33e5c17c8f84920f07641db48f5ad760d3c86382e7204d1ea6304803328311d36358874d2d590c6e18d87a880bb0c6c02e48f3863636d2478c31b2a590abe18d82ae8b2b0c6c2ca44f7863613da064c31b0191070e18d81c28dcf0c6c3734431863610c2477c31b17ed0c2e18d830a8fa70c6c3e947cb86361f2a0bfc31b02fd10ae18d842a86e70c6c1b942d186360b420a7c31b029d055618d815481e30c6c07848df8636267a085c31b0215086e18d821a91930c6c5ff48c786362b721e5c31b07950ad618d82b48dbb0c6c36e467b863619ea311c31b0c4522c618d8b9684230c6c10848af863627e2455c31b1c4d228e18d8d60912b0c6c6ee4893863634e2447c31b1c1d223618d8e2a91170c6c52741498636052210ec31b043921ce18d8d4883a30c6c0e8486f8636356a127c31b049d191618d864490cb0c6c6a1485986362a923cbc31b0f2d215e18d8a2e90930c6c518484786362eb2153c31b054d20f618d8bb28f3b0c6c3ce4639863618e2418c31b150d049618d812486cb0c6c1b2481f86362a5a40dc31b15311bde18d86f690330c6c4ff4811863628b232ec31b0cb9200618d8a6c8fc70c6c51547dd86362a123e4c31b14111f0e18d88de8f830c6c49741178636045a07ec31b01f9000618d80008f730c6c3e0441d863610723a8c31b0ea11b4e18d86d28d970c6c36546a786361a9a33bc31b0ced18d618d86348b2f0c6c2cb457b863615ea3dac31b1a551ebe18d925a8ae70c6c2b94571863615c2272c31b09c9052e18d814a89930c6c26444498636112212cc31b04b1050618d814083f30c6c0fc4733863629aa36cc313285d1b5e13193ee8d8f0c6c36c46c396f2020460d425b84ce096c5f045b3ab36183c2d94653a7624da468845ed99f6331223fd351192d0c5e24283168883126c2af84908377011c0dd4329863600740e7857a855b379461d4193857e17b403080410506172c20a94c50e6611fc36188c50ca60ba4402925310be24e42208f05055a503c19481931146394234bc5d92a05047e18d811e83070c6c1808a8b0632103c20881831c4d1a4618c8177063919e6041884910662d24a2f462f8c2a40622bac203069e20fc415886b1316058404089c684f30c6c13c8146883315d436341fb8832028c0fd411b8236562456f447f8b8a50da0b6d4ed2995008e01190be804f009c00d816d138911ee1ad93a8867711fc0ac8bd085f3080c80b42ab883604dc76542878d9a02140438ae6847b06a40d392ec814b172435f803103de209cad387810efa231405288c681db1214968405d809a18a402e40a5902211ec12d88910676076440e86bf026a0a1c01f841501da0ee4319885f00a60aac2f2898c80a7014c052880281db1c5c1fa818b026a0a1c01f8415115a22c445588a112ca08f449a8d351e9603b42f286910c5e0be433c417b826e05ea338c6bf26c10aae42b896d1e9507be0f782aa85ff1b5c57842c18c82396a14fc1a5288906ee0349286823f047c0dd4221aaba0f0a04bc29f115e276404b82eb13d905de11081770e5108860bb94dd0ce20bfc3d787b504420b04093812b003a01345c980871f061a1c80d80190cce3f4c16683d319610b0634b817729ba19c417f87af0f6a04ac00e82c1171223cc27d8b8a844304ac188801d009a0b0427d82208f6b05dc338804d09f609123d7c04d1a790bfe0268d3d05fd1d361ee866685ff1a5c093812b29ba05dc188874d19b6309c62d8ce51a020bfc4a3474da9ba0bcc3a24697809a1a5c67147458816482a34bc04d1a2e00740268b9106225374338874502ee01343a68c430d2e13ec62346978d2e548a3a6c12b0c2a0b0604382c08e8b0134631468785da3eb217fc88705fe503c14d82eb08163712338c17709350b062058ff082ef12540958311009a05dc328866705e61d14205868307ba1d343438087040f0a3c7d04177840e0c4424a812b009a102c0bb868707ba0f6c1e782c10e9a19c468c8caf1a222f8c4ac8c628ce319c45da8c5518ca318432b89548ce3021c4d694851fe50b0600e804d19c22dfc6718c5b0fae2ec20bbc2070622125400e804d0f5e33845bf8ce318b6099c338959f1ae6546c3eb892512421a0c1e98845110e2f446558177058206ba3d7c12b081612540938311003a01343d78b5917221d341ef83d1172a4e1c5bb47af810e01523a6c01d009a2e3c5ac8b91168219c430982612b3d081e1888495003a013461d8bf5169e30f433882670e8a5044acf951b1a7a248449183dd1152213c34183d3175629e460a81d9040e4fd429e875b151d1d1600e804d18762fd45a78bb118791a1e3438bfc8e53) (q (ReplayFast.packedGroup 6 0x38c41a780431ac600b42b584bb1dfa49ec0bd8901034a21ac4e38127050d086e108825909a237dc05f856b09763bf493d88fb11ca19f474c965927263bda108c4d104b2145410d821107fe070c05f84bb067a11446c093751ae10cf61fe81c3017e3c9c9ba84808423096410d83ff017e084419e84bb26ea3cba19ec3ff04ad084610d8515067a070c6c0845108aa3c9c7b1848d0be64f9c1088e4c8437010c09084f7037a086a28ac5870ad23382240c4bb1e310ffe01a803f1a8d0ce609084f70b2a1424244849a84b3055c6d584d11b16055c0e18dcf007e02fc25d93751b79095e550964082af02fc3d6856d0ad214942e4815700764dd494887b7118a232c40289192c86095c7978f450b0e0ff46828f191aa213f427f855b0b86328c689926f171d095e05f852502ae00ec2e4929105da232c48c964304ae096472442578076172494888cb1232590c3db84bb1e65055e1ff84bd04ae14940ab82ed1c79055e1ff8525017e15b42b494d70902145419c8d050936055c2a8964711f6245cb2184cd0c7d154627f84fd1e32170c73b82890aa23d242ec85f50e4e1dc431084cd0d4a14da2a8c56f0ada17a4a6684431ae201440958618867313ec0e183390a4a02fc2b68d070f0a154431fc2ed1c91145623b84fb0a29120646b88fd1232591cb2182ed09010ffe261852484af02fc292856f1b52239c48c964307fe3c0447e96471dfa095c2b584b30aba15442498d0b1a1d12ce2b5856d0ad212cc68243ff8ade36a447389192c8623f4b2384cd07fd170e2b7856d29ed158640294d7299a3c62296c0a30ade15ac2b045258386149478684d51c2a133401b8f5b040614b22b0d633090d14b60e184d51c2a02fc25e8e571e9a0d3c223cf0b2c8d034e0d29378800313ac24284471586034c2c580008a4b02fc0e185251e9a591c47e88cb2cd114960e1965d038602fc2b585692cd2232c48c85490406130470a44c385da38c2240ce490986390a12cc56b0ad214942c38d0884af15bc2b5856d2cbe33e20e1c257090202fc0e185551b5609646fb963f11ce23f426096528903070c05f85cf0f6e09642aa80bf0902362a24ec12b1a81120624088c511ee591c2608dbc8903247c6c844338d4255320e1c1c3017e15546db82571dee09647009669118a23dcb2384c11e5d096612b81c30aaa02fc2b585690866096477b929b1e661204b344259817e15540e1825708660964473963e84b310cc12c85c30f6e15ac47e891924f63bf424384bb1e01121e2b585692c6d10ce12c8dab0866232c22f44338d6215ac47e927b1b7a2464333877b0a0a12ec6e14259886609641548f368903121c46542598902096478344878406598a12cc6ab0baa1274aa6863f1c46096476944818b9e1eda12bc55504ae10ccaef84811c9e1aac24e8e230c7e1b1a240c2e70552158475444338552372212bc5550866095c6ed8d8b0d620b9c6fc8de684af02fc2aa81c32c4e0054008800f0bba5384aef856b0ad2133412b8487090238f4b328e48890f15ac2b48d6d2cca35d2240c56b2c9a218447b927b090212f4797448190c22344b1f43ff897a3d1212bc56f1b6e36446a0964d10c220144688da32cb236c46cd86431d2e0b8c334876f0cb9070e3208555017e127416085dd0d62199c3bd81c31b923c1c12b92991ead095e2b58569279e59a20e1c0bf0aaa0b042ee8d3f0d6215b41ff8dab1c623bc412b81c31ac5095e01c82c308a6236408285ba838702fc2aa82c11a7e17741ff86b125323c046d58e311de2095c77e86670ada04ac0e184a5093e3c0c2c5804f090e122429684c110ae052c4f888191bee13ecaac834f04060dfc2408bbc84af1ac42b5856d0d7a3bd46b18ed30816095a1ffc3ff12ea36c44718d9092eb00ec2ad8e371e32591c47e88cb12210ffe35886670ef615ac25d84c107fe156c6d88f1d139e37f2471c0410ab51edeb54963e862f13ac18b455b889e3a2a21dd29d087514162b585690a8d0afe06286511c9a0a9e33387b70ad608b411d87ad0ad2013c2ad8d2325ce2cda076c44f087502fe0768f6d017e15546ea40bf81da3db435880bf1e2637e472e8eb30502028415f40bf8ade03b47b680bf054e3d0405d8f2b0d6236142b4845119c2336c24a85ba857f0a9c7a080bf1b0a00bc0768f6d0866535c0358f2b082e01644d69635026e202a153c2a71e2639740768f6d0bba1ac474b82e71d650a9e05f8d8501da3db4b1f88e311a21ac446988c5087a166c79589751ecd02fe095898d017e2d1c0768f6d12ee3d9c35880990a0a34f205fc56d0ad23a3405f812b013230dc2818c3a817f39744c680ed1eda0afc4bb8f66817759cc24280bb017e0a9c24d498d9cba03b47b6898d1ece04ac355899e931b3cac0768f6d140e3c4c227843b0ae320142b84931881625ba324c8d10ae32314a6245158ad615a468440ed9cba26644c68f1313221454430880511a259047a08127087a3cac07684850c9224c422a8317093e3d9c27885709263263478994230a2910f62b7856d00b2114421e45158a2a3d9c35b812709c63baa28ac98d1e26264422a8609068e0ba47598127016a145403583492c7a007c4988f52931b0bb46ea804b024e26324d6c4bd1ea51a5e35b8696933f4de4a6e850d094926464c88d84838702ec0e14991932226661768dd49323) (ReplayFast.packedGroup 6 0xc0ab80bf1dfa05ec79781c1036e390a0e0c001024e03147a68e4d0d620a9a0dbc6492c8105ee00180bf000202dc0bd92951ae105ee0018157017e3bf47218571087905be3a594dc81a3000404981270d62198c15f40bf897e024a001c1570006024c10580032c6a23e446985c31cda15bc0688f07017e368c6b180ed83a63b4a068ce67012502fe2e18e6d000215bc7838da30c0e358a003cd991bc1000e00188c5100a23dcb1a80be800715ac2b680072c6a12b425580030b1e10b422781c11c1a00142178e14800f23e44698007017f03b42e18093017e034473384d71bc103460008e0d0faa3a0205fc43d0382351a003c8f911a6170c21e8093017e001c6bd8e671aa5001e01f80bf11f2234c2e18001000e03ac74040078b8600040758005085e3a1a002cc5f01250006068858702f605bc0e180930ad615a41198005000e080c2a48915123223dc4659635119a117c00080bb036e3c82000c17b1e4e00047a6400781a205ec0e081c301261b7c6fe848529de02ec12b8de11c2a351c1508e0d09f607c2002c16f038605ec0e08093042a001470681b71c2a233410d88c4800b05bc0e1803b0ade15ac1168239047615b42b482030a92245448e8919100a20fc41588cb087a39e4214858d0886001400380cf0826057a119c17b0382070c0b78e090492095c78e80bf1eae08cc4e88805085623144668f5a84af03440bd848509f63f1a124c1c11c1205ec0e1816f012635d425f8f452c6a23e447e88d3119610f42cd88cd1e3a3d5c1e28f5a8467024c2e18e671cf5086e40285c31cce378210ac1c30b8a05bc01d844f087610b20bdc17b038205bc0498215097e086a10ac17b038205bc0e1803b012658fc473891904ae085462f81c302de1edc2e281c11eae121c706417b8b0e03462b585691a1205ec119856901a209641248be084b301342b48b2c849303340b740d18ade15a467e85691a2208cc5f0809301a212cc2998eb103a24b9412c40d18ad208cc5f0809308d612143318259290a15b42b48d051566024c259870724da09240684259838205bc70a82031eb508ce24d81c10ad608b411d87ad0ad205ec6d08d0903d255244788225171e2cb4139896f081222fc41986d719c1088e35c81f8843715ac2b48f331c0258e479741c38126134c0e142159c2a3cec2968f5a84232fbc28b41c382de024c0e18f0d0bb60844473963f05823bda108c8fd0126135c25f966d1bed082e26b8df68387130c0b741c189ae024a09fc6c9027e35fa0b7c09302de135c6c5416f812605bc46288f72c6a12fc6de416f82ae36ac01f842f1b9e05bc6db8e3b012506de320879f2ce905ee267809282df024c0b784cf1b8505be04981571b5600fc12b8dcf0bb61ac474b8d9b2cb2239c48c8bed0a09055e2698092817f113c21d89568127055c0bd8093017e12f46de40bf82ae05ec0b78d8b017e070c6e782330f5a364401e834f1a42111c72a89311b4905ee0499367038602fc2b684cd097a05ec0db81c11e923d347a28e432c5e5934797856110c1070605f9647120221ac10581c12cc23d5a105c1c3017e395cb268f628383348405f41b782f6024c25e84cd02de4d9c0e180bf0ad615b470a8e0d1c0a382435e962f1dea3804a6b8dfc82f7024c25e84cd02de070c05f856b0ad205ec6a38e151c0a382409096470f0a58bc47d81c11c0105ee04984cd036e04840bd8093097a13340e180bf0ad615a47218e571c92591c3c2962f11f638f40e0c917132607dc2a5417b8242024c25e84cd038602fc0bd8f4d03823d120bdc34f007a15ac223817b03ee069429041c18242024c25e804b017e58bc690964f1e5d06de04981c3017e595c6c08d211ae905be26a809381260964108816f006a088c0e081b7042205bc0498035044609640e0804903863d6c12b964f1e6506de05f81c3043606dc77341c1842205bc0498035017e070410a833d11a223dc10596470446070c05f856f0ad60f9c10d8f4d062e13ac79d965908c211dc756862d0d390f9e0e18f5b1e8a095c18b8f32842b05bc0498035017e173c46292908417070c05f8f1d04363c9a0e0c1c3017e382410d8e1482df09641088157038602fc2b585691b563c34780878502de24540e0416f82ae36ac05f81c31e1a0844780878504b215ac2b4816f0383349c2a5416f817e070c78682111e0258bc77b81571b56096448d895b2ca202fc47b96471dfa20140e18f0d04223c04b178ef7012637dc0b783171de105be2b7856d00b2110c2c98981069e38c2049c2590422055c0e180bf012636ac7868f011ac658bc2478ef681270ff412c89d10422070c0498f5b1aea07047048e490082095c79980b707ce082c10a816f099107060e182111eb6096401f8257091e3cca049c3fd038602fc0e0803f043636040e180bf007e086c12c80931ec6229c7734093808602fc01f821b0386156c79380690126074c77341c184b20ff40e081c3017e395c6ed8d4d2c8649c4a83891500d2387c40285c31c6d07060e180bf0082086c70a81c11b010ff605f821102ae070c6e78dc31a42088c01f964a84b30964093815709390966108815704b20ff210dc5cf0435096601a825887fb049c6d5433d88a210f494e882684b3049c111c0bf0b9e055c0e18dcf1b86086e389964284230964111821b042209642688df7017e))))) (q (q (q (ReplayFast.packedGroup 6 0x20b41e98887275e2f1219cc33b009a2bcc493866b0672044a19dc04d15e602145e8433981ce0c4c5da432994320c5a18ec61d0d8d0c5e5f2850717c10a9e095810c851b05dc579424984922f8412d85b283d72f445f1860f0e5e07ac5e88be30c1e0074579839307322f0c5dd8bab010a0d445f0824912da21fc14782c8849326bc27d8bdc83d72f8c3148bab049207ac5dd4249803a0f743a6961717cd06461358313175606445da423f8d620064b56864314064a64333864315923a2420789f10822216c00c831d060a0f7c1e983dd0f26215c28c930b0a7213d400880fd09b626dc3a8417d9242249c454866b294e0ee20b9c17302ee57720b9c72929b9036606c81bf10de03642848115893603fe0808a3e81b309bc28486b90d52001402680ff02ea13fc24d80d90e0208fc29d95f7032e05cc00b8b47022a2ad424882d71162544c29589f524da35620b9c04b08310456aed81d481ff013407f861b09fe1c8c5a3859f263e005a07fc509093605cc1ed86b10d521adc4e88ab501b214ec37a84910096005c47482471599036602680948163113427340078a164de2002c507000e1ac407f804d054e02c499887470eae1fd44e8850b0936157c55a8a3f0626499400282488163012cb2780d90a0e02c422040ff809a0a9c3fa86b701fe012c26980d90a0e0a343ac40ff809a025400b86b10d6e27ec15381150a16091c3668654800f1adc382817d054e1fd402689d101fe141c24d850b156a02644fd80d9000e012c00b417d8a0e1fd402680db13f60e6c15389d10936157c55a831901b205f4932804b0e9e1d1c3f189f511150c363ac8a130e422f7a153c04d13f613f45a3804d0c36112c2cf931f002e1fd41538d9703f20134205898f06620c641258243020223bc24d4303927656fa15fc6a903f10a9e3e2871f05a10a363e68ab5093509fe205835513690966031849084af17344e387850d8109260fc8771111508f666a873a847700ccad2422d807a08b211cd049206242947b7822d212d08ce8b090fb045b271c43486b510c223dc1a78c5124f6150c93f41b795e617e459641a38b9e4a42099c1b70cee00841058148811f380c18e408b809a1a4203dc08b00f61b441ae93a90f321e7c3c881770256068c093812d023a4b5c04789f107b20dfc064804d0bde1f040c2801d009a134c0448c7306762dfa081c7cb093d022e081808b0466134c03d813301920df406f832282671aa41914103846604cc045835d07c61d3c036408b88161b44a98801b0042004c3d0835d07a65724116807b051a103c0a484710416022c1be830702060322045c79f011508ce03d86d106ba4ea411983d32a6209dc1c9835f00260ca4afb408b8e0e022a119c13306ba53541f187070f3e134c03d86d106ba4ea43cc8791051a142424d855f094a032453f88df0c9e0df4244895880f71b441ae834129a63b1c03d8c7d045901ee37e86d106ba0d04a6983d307761e7c0d1807b13661a7c1d241a3825a04740a4407b851a1b44383893701920d74a6983d32486134c9d487a10f321e44099807b153e20442c5827f06ca206416b81a2845b04cc06d421b86fa0cc2099c3e107b21e643c883df02660dcc19186d1051a30ba099c6d107c20f641a18d790265082e18182dc82670f641af86d107c21e841a1801300360a34099833f033a0f7c383820b06fa0c8c0a3821589a6005a105c6d1051a03241c48889128107c61be85fd0572006c35341cbac22043a0e1c48b088900266ce80090631070617b87110d0906de182955c82f70e841588d9c800300046fd4157800208f2052c001014904fe000862a82430004a1e40f1800250e2076c00110290346000893281931e643c881f880cb019499640bf861a22aa049c7c30571002607883a8800f284c432400586320e5c1d04003841e0322000c001000a17cc04985d70c4a1adc0024001800638dc00180930242000c002800126ce3bc4049891f118a23dcb1a813e800b000c0008093000e00142f18ef0800b000c0038e371e4203b400480bf1bfa072c00240bf8006001c79080ed012607c40904009812612fc00180071e4203b471b80011e3200240f88dfd000a012400e964e800f001c7718157017e034400380ed0ade115416181b7001311542b7856b0ada05ec2cd88c511a223dc25684ab001216642348eda836f1214614417b9e5e05ec0e04157817e034407680931c9e390c0f884d71bb503460ab8ed3000f03b40008093000e055c7838e3109ae37dc05f8efd2c6a2404435860906923aec09380d11af23c3404782e91d31001e04984d7000e38340db84bf1e9106de727963511fa232c48f40078126135c07680bf036e07c400341b781da11540008e430aaa3d340db82e91e5e399475240ed812603b40e1820b1a9a135c6a3891f118a23dcb1a84bf1ae1082e08f80008387000c0008d5d03863b5a09fc4d71bf9048625f8f1881db000c00080930416134c778812101da04fa105c09309a6358a0f8d63b0b35070e090861a82f7259c4709640827f01a4abf4007812615ac2b6859b118a494c47b84ad027e04bc6f6835906d20dbc00340058c1a0d1c53780008007024c25f817b02ae000c00080930ad615a477e844f08a23d246b880051cce04847a68e770b86235c46a891911ca590479783ef067207dc2a48f4482f7) (ReplayFast.packedGroup 6 0x126a14cd22d245e0b0c11942579f2e407c1a781370d7a1b3c45c41df8d7a04dc2ba943e82bf3dbc5d7904922e642e47d79177040604dc35e84af120223e447d883f1056202447289171172057c0d481df03f7535c8b041df8146144ca2680cf08c615342a4859101061b94b42861682734294035820302b500e625e809d09a642748b7923924621af426a8697220248dc1a7813700721374257890110d6182480b82db240d00e609b841b22de00e41408b4706be46647cf901700ae271c43088f70532200c93d91cd014614446f5922a813b06ec001809c81a303043b98dea813b095c26a8f6f0d2e133425e84d329ae0e4c23c80d103be027403581370406056c0f681390146144c3a98aad19be0bb441281fb1f6201e4067413985da458a04ec4350b9204e417687850d7a172420d8fa72162457c09b8203227e22cc205834718ea027426e84ff09fa12bc1d2923f12020da488888171b3102762e48b4722220a0c2f58057053e21c42ce880d027a18b492f809d05ee0b8214fc2030f0a251441d89190dd2057c722872f053d077e328843513ee077c82081392095077e0ef90911f0e428c7b288eb11ce205c47e82e91676419400f96670776415c75b8aaa83bf19444fb84350272423c1b9837e82731e1435e86310a263d9447388d1128a23f448c893f0dd212c425585470a9a196c38a813904c2208a068c41b1ede194421a835d13ee3e0484d902f213e370468e9045211a59340ef8137069e1af4140863110c221ac3c0877d2992217447b81a70bca179c25784e9121203421aec41b0ca20bb45d7916d216a3eac8b8915d026e1af431880a31b52239c47e84af09ba2d1c88982832875095e26684bd04ae424c176916484af134c25e84d50d2e0d7412b839729ae0bb48ad439789a612f426a84cd0d2e0d7412b80a30c6219442e08f6f05da45ac4898785072611e423288eb11ce23444158919127e033c2a781050af21294347865a872714c424d4257a08642648168f7f29ae1e141a782c32c9a422c83a88670c62251412b85230dd6183c834838986aa31ca1b9c37304590dfea6b902a86e71d7416191b7090a3df21afd4e10b3e39821aed16705da42521acd23b045a440a19ed0111f2e407c116901686770d6c8ca433994e20eaa17ed0cb216a0ba488042b587ba0c620c9c3f507e20fcc6484117911a0ae2075c24b133503763ee81e9056902ce1d6890e80ef481c1169146808702cc7fa8047229204ac03b8ee9008502ce8a480b3241a4d9c03b40b380ee008c26685c7058603ac8fd845300964c7c2d085a7097a480c09b80b31d7a02dc96392d101ba526c24481f704323884437890b0f7616f436e834a8167480c90491fd0a26337c29a81ed024e02ca075c07700074c7c2cf93e70006393203bd07d2d760bb411f920e808746c4b5d82e92a1e483a011c043204e049c87c8022808742ac17682fd21c5008e02190e32156008c17e9026808742ac01182ed204d008e2aa8023024e0ce486d816f21c2010c03b8f8e8087438402195ed01d64374227819280470ce486d90ab0082437c871806b0f0a068c46788cb10d6251429182e921a2431c1dd811729a253a437583010e5e53740114339aa1e0ca219ac0b700964ab2194d0e30096049c77490c705d242aa18bc72f10950bf6173823f218d064e87190bf21c2064c85542a187760d2a14ac5f317de4d2c56493e72b2a27c203bc6df00ee436c14a90c7030642fc00b885b0542438a14ad0ab05d2438c14a87490e7e1ac442c4295852a0cd445242958f3e1a8c3578335103d045e1a5834701370eec63380b5158a16c410583432752224c009819d022e026a146c74101921bcc37d8684806b00ec01a80411ee1096e7168fa084934f9c00141eb83b20b344f14191831a098c04185a482b72eac12d815b0c2a2f420c5c6b11365056e0c5804d15e606445f0826b04b6056cac28bdc8323062c0268af31756096c0ad8bdd0e2a2f4430a80850c5e2f241898bb503222f6c0ebc43726310646249818b84b61cbc5d58d2f17c6056c5ee8715157225b4460818b17920644579927503d62d020c8cbe304b6056c5ee87150e5e2eac6978ab912da23040c581771791062e3c396a1062e2bca0adc25b03162f840ad93a71791062e12d815b17922f442818b41031601343468af28317056c5e4825b0a062d043f3826508122f444e68be282b7056c5e18bd104b6062c579804d003a2f8c5a0860f049225b443f8bab010e0b24163829b1ebe0a3c5dd418b97a2096c27d8be104d616cc0c88be282b72f4412d815b16820074579818b03ae2f245d583130c2a0d440428bb517c20a7424982c717b621dc443897083af056c5a0825b0a064e9c5f0418b82b62d0412d871717a22f8c0f5860f1792140c9308be082b7096c38b8bd103162f8c307815b15722bcc4b688c12d422f241468bd104b6062c5f187170c1e2ae44b0889d110e4afc5d5418b84b6062c1fa804d15e639fc131829510820c9444383290f561f9c3ed8bc917ce0c4c5da80e705fa03b416582cd03ae588c5e2432984b6013457992730c2a2eaa18bc01d16810a361888bb484b70ca4146831706722f8c2bc8a171682096ca8d89270cd624944228bab0102509c11a947e86730ca45d5833b062e0134579826b0672161444c87ab17ce0c4c5da80e72496)) (q (ReplayFast.packedGroup 6 0x469c0b284bd2351028601189b301c202b456880a10ba60b9c8d582031cf2233c41f80af2d7615d4b2480d31f9102be01182e72356080c35881d10bb6145c3cf863d015e467409a8349019d02864d986b11b5a0282067c24d0b8a084437740af883a1262050cad1015a038488e80a1129602bc4d996bb0346233c41580cf020a1ac433386c502b5048e17382d91255040e20e88a481c34a6c4d940ad93661ac494c89b3027e41bc0a686b1015a0b0496186410b3e168c333907920761dec070810311ea18347bb812b093e129424482792a620c8a070d03b008241f44ee90670c1a1afc7bb81ef092e0382081c14506760d6c23d953106d20d0c1ec810320a2048c7bb812b1539040e358837d06460dec0aa812d0f6902b683b906f20b241cc05680232076247c46288d12d3e130483a40ada0b241cc31d80ad20fa41bc3589283118a23442328479020604ac0b184a2820741bc83e9283119e21ac81d89c71c0e040c39b414d8d6236b209fc6b10cce1e8c3cf903b00a6281c703907720fa135425e8023045a41d2052c34d014904f618983d1032904e65768087164904de0348258825f17cc9f3412385ca166a085c3a902ee3432081c5f50d5a56e206cc26d02ce2f2a037c6b701b21f3c03793c506120c6a06cd53b26f217d4934810301b201bc5b682b906f60d9c731810b0caa2abc02b410b97f62d9c32a89b30102049c58141038d6e18a435b806f278a0c249348e630d8e1f3c6df89b281b301bc93485f50572576c0ce837b01b22db41a38d370695036635b926900de4f1418085f52b7226ca054c20d042e27c204ec04116dd00f601f803d255d02565bf8ce319ca32cc66e93b3031a1c5437188bb0dbe2414ab384da80cf1b341438067169d02363f789aa80ef24d430090b905ce4332029d4dd0d6e176434c869724aa004488f8bef0d221b1c029806b88ea544c29587731309015e5708af680a7141cb67404b869e010a019cc3f169e1a3460d40318eaa1032006c127012a003200fc1f9077e19da006ce4d001a133425e833503d9003600184d309aa133425e8e4d03ee003498f85a10b7e167ca87936700964b1c0188057024e2844019801f00a60ba48e7405380a60ba48e5401f9f56007c85a4053941a0bf2019cf9f26422dc2018d31f0b424b1c00184d309aa133425e8e4d006200342d193670096086402b825100d600cc0938a1100a6102c1e888930695014e0938251018a0f9402987c7077e1244a12894e80d7015c96383d507b6319c3bc805384a2049c220812709f614242c483cb00a607e43548103063d014e1288381066100ce062857313ca01343fd849301b213ec28389fb190600cc205831307a2302caea8bfc806715cc026894f18f631b45aa8b6880634c7c2d0950f00962fac737804f00ae4b1c1288052803f00c48b2917122da4574892925f22a6106c09b86bd0bd202b414289bc801b39340068251263e168425e950f099a134c0018033003e2fac737804f258e014e248849a8067133426a800d03ee4c7c2df859f097a543c26993670006049c508803324f20cf4a2b8053141a4884229923280a748ec22992288067257ca5b93212bb60deca12836715c2195200fc4d5001a07dc98f85a30b7e167c25e950f09a64d9c04e801f1f2e407c7d78a0d12be4c847f9401fa6ce134c26a950f097a4c7c2df85a3001a07dc266809d0b3e007c8b9923706b2257c990920a803f4d9c26984d52a1e12f498f85bf0b4600340fb809d0b3e007c4af82c32642451a00fc41b099a13540fb931f0b4216fca8784d30006007c1a383d518ce00cc85c916f1ca645dc8ab9129026e00c445986bd24fe17a402c82850f061dfc0b68837011a3b2c26f805310be02a431b8156806700cc304886110ce218c4028945101255140358e11220243dc35e8c510dda17a402c843f2a121e0c3bf87310cde04fa00fc4d504a2090498f85a32a1e134c03b917700d631cc9078349029a007a03bc4cd09aa4c7c2d084bd2a1e031408590b922de00c403b840b037e3b44a4d92c70466144c6788b83196a1e0c0d493a0821707dc1288241263e168c2df950f141a31cc4f6814906820dc4194409da46a45a487e923320220d3c1619201121604bc09a91e506aa2a52006c04b001a015e41e8219115d0036025805701b5000e001800c80af048c40d400d899a002c2ee9255001e005400640399a1a0d9a006cacf001a1abc203400d85a213c43dc8a010215002e34b84d5097a02742698039001648d4919800d03764042006d169058645a42e8909721fa080c1a789c7121621a409a86b5105247940b092011316020c1c4400b807212f404e84d309aa1a5c0af8b4706be257c7b78239001642e47d79177222e1af4141805703f604dc20d80a31016204a005c4d5013a134c01c815f06be12f434b8b4712be08e47b7833d06b217041c9847929ae0a64289800b02b607b461c400b83ee080c09c90c100ae17ac35e841b0146144c0058de908c618ec86c88eb219a015c1408817001a366409e812f06d20bdc529415f8d2e135401c84bd013a134c26e81bb02be095c8508f85058608e212bc4d3013a12f401c84d50d2e13740dd815f1ede13fc27d825729ae0a640518513053e01ac09c8137040607b43a98cdf171a209404180ce853f144c05186bd095623ec472846308f2) (q (ReplayFast.packedGroup 6 0x2da45a7828f00960eac0e38721017619443c5885681772da45a7828f008e012c05d89c306320eac146804517222de43f58405117a2534067868b1712347c5bf40cf8756071c39087ef06320c8c07a8d9d02f61e74990836f00a2025c138820d13e102ee02383ab038e1c843f7804517222de43f58405116e22a418c82cb083e0c140bf833902761db45bb93cd1719012e0228323169e012c4d9841f025657540298b7f052a4b82025c0190075011e1ef815b008e03340bb8ae6808f0f7c20580470622036c5b48b4f051e40ea023c691008b0134573804b01762da402383d307be2ddc0ad80cd06262d645a780e7059a0a3c022888105dd011e0678b8f0a0e2e5405d8b6917261b94023804d169e0264033828f1f61011e05d8b69009a011c5a7809900ce081a023c0cf171e1d3c02340cf972a02ec5b4804b019e0f445bb80e10a7a28740f484b701a62d3c147810708164522083c4d700960f445bb82730176013411289fb000a35646b5936304020c4c5a786f716b24b4c37840d599160352069c0bb16d2012c36f86e50f0a2e4c5a7828f020e034c178851b0769041e02580bb16d21ff408340e18ebe0134573826b01762da402587fd28961b7c3728b9301c2041e192832716ea0e54189947c81c30134573826b0fbe160449088a900960ed4069c2cd1b25033e5ca815b28f25164491884f0fbe013457380cd041208c42da40bb809a2b9c025831316b2039c03383db02b60f3c5bb897f008a20b2023cb7f169e2e4c30a804d00ce012c1898b5909f62e2c0eb80468097012c5bc8073a7562e3a025c04d15ce2de4134807317262d3c6a288bf1066012a039c04d09262e245bc8ae701d22dfc5a78067134e4f0441687ab11da120c21b85011715012e5bf89a7008f124c5c44015808e00542498c35184e013457e850909f62d3c0c88c36808f00540269415001e014caea800d0087060c4d940158d52000c0268007001e133402184c500964964023925501324a1c6f985a1039e018c8c5857b09361ae41298137002a1c3c9208a83168606dc31785ec80970034026800f0096019c02a404b8936133426a84bd001a1aa4001800f0a76124406889b28087135426684bd001a000c0268007001e010c189804b187e2bf461d8bf509ce09ac20780e7124e19ac0888c5707a2368436589b280970c4c02995d515ae35444ca850e80870034026800f0626538435985a105c226ca00ad4e1073e126c35985a10bbe2a2409b400780a6001c2698a130a0e003426a8003001e12f4266850b2c1e00540258ce11a2a01cc27c8cc50fc2102445b88a9173e000c006800f008653943c2907c8087000c006800f00861e148a38367064a309417381b3076a32b2025c367064a284cb07804b00e64eac27c8ccb113224844548c2506ce0c9416581b3076a3292039c36714261efc3fc87d907b613944ce815b0a6e282c5b8865f02ee315a025d3ab16fe339c659826711320f6c1e7815b195615141d98954802b141c26a84d30a160054639825b00ce33849d5803982ee32ca00ac00f001a000c2698507099a12f43df8015009a5b3c0688c24802b1354269800f0a0e13f42858a13099a583c00a806704b500566428c7b18fe2da43ef818d002a4fac582401598fe4eac0bb8c6c801f1ac42ee9255002a004400780031bf2012c252849f0b1200e46fa92650d16190423a95910eda1cca01cc5dd00961294284850724aa004c26984d50006014c5038073007228043339531063d01ce18f82f30cce2804a989425160a320c6408b690dc2314a025c177003a37e42ee9255002212f426984cd09aa000c0068053140e02ec24a85890a0e390469e804b075612d4567800880973dbc87091f71fe20fac8d6907923fe45140258059050a01cc15540bb82ee007425e84d3099a1354001800d00a6281c05d8d3d0a1e2b5426e8d510216451402180231c0e2dc47f881df23fd02ee24d811d09fa1992057c021016a240a056d09d05ce4732051c7f7144102862cf85a90562296201ac7c514fa0e1c1ad867a805f00d46498fa3005e40f2032c1b500c901463d283ec808b221c45481ea807726cc35880e1015a028426a8ad1015e0b9c8d5803b2d76176c28b84cb058218b48d491a712222384a26403b9366028426a8ad1015a038405782e7235659a446288d105521bbc01d862d0c82469ca2680ce807759a44658945119e21ac41088c511ee0b9c35880d3008a16ac2d185b90cc21da4160877b0f36469c291836b233a0d1c0a286db127a46a401d8513234a12ac26e81c2808b234417386b1098246a401d91a50176469c0518513130e118c8ce84790bf60cea01dc8f7100a0b9c74982810076054c22785e91df6138402889391b9a11e40228fc90586109c0838daf02120482022c12b039201147e88473028e4b7c4e8812309920d1c0a1405180a201649888fc881a71af4067c4c1235102be07080ad13661ac405084d515a24474333879f2d7659a446288d1015e033c89f8e1d098224ba067c9b30baa1ac433380e1015a135469f8a410b760bcc2608acd092a34ca057c6b10cce28041608433227e215c70e8511125e13b497f40a193661ac407080a12bbe199c500879f10ae02bc4a5815b07be0f841ec804f16a20d2c6f7833f048604b410d40af815a26cc35883330046038417388f52356) (ReplayFast.packedGroup 6 0x25c53d8177003a0134333849b0a0e01b204bc04d0cce05dcaee804f0935015e36286fd13a21adc3588563254603841ef876d07c24c9c3f783d90d52013c341805702a605d433d83f9038e025c15892f307160b2c0c2802b00ce06b44e088411986505c65240978dfa275426a85e080af1ac437e8563012e1adc95180e127860f7c3b4876b07c20f64002804f1bde08042858056812f1bf435b86b10ac64a8c07093c307be1da41f093270fde0f6400286a9009e0904121826f042e071c089838b0306015e04b8c6b00ae0e9a089c67719d20084a2e8330817302e406084908213092ca054107894a157c11140e381c6378c7f140e388a211548f040d7987a1ac461e800501860f4413983130442041c38f88c6819709945d08d44818f020433a81590c1501f6325807c815727641768e388123024400c8555007502561c0894681234c9c38484d309ae05dc02686390e0e042400e87c50f7a024427d804f092a04ac2cb810d012a056a048c01d0a1e13c4153804d18d607143c7407380e6056a03cc07900ff0134a0a407980fe0f4418986b100f22aac00689b280f31ffc13e807f0d6214241e883db009e0c4c0268017030626cc06b820f000a27ec6bc88ab11923564605928100f20a1c32a407987b601e45fe407f809a036c35880150087010c00b407988160d2a02fc4d70449010695883a480030f541c78509003a050c00087e70082101445d896527562bfc585861511b901060008143071e0e641348d4511762594450890527561f9c284807900821c5c46e862f0c0a024450a813b00be114c9ea84ff1889017e38b82691a8a22fc41988bb114216b4461810f046a038c065880706d901061348d45116e22a445f8833117621e49d58c95181e1854042862f0b5a0b2408787b1276d00060a1838f073200740008041180e02145844041803a14240ba871700822be458b8b0d1342185403f87e529423d2c114822712d625844b18929113a22a4441857d02760db4728853d057a0cb41f08b190a7e1d7caa483b9018a0b5432c82f480831c5c284808518421f94a49957d124a114c48284ff02d100060a1838f073214240208c211936185438b8001058e21ec4b480c68003050c1cc8509071e010464d8c210c2a329c000832b06aa017a000c50900820e641c78c9b18422a34653801d162e0004089810b028618540a3813f0e2e0e64284814f0c5a0a8c0ee80aa829f2af436941138a1201041cc838f1936308414e8c5902861854653801d162e09bc35d832d022623cc02fc05f03a63f8a089c10102250006284804107320e3c64d8c21053a316414d801d162e050c30a8147027e329c6fa80010227044c666414781960a440878abf059104fe30a8293059221f443d88b512d255042e78738822703a41968761027e051c0898229113e39420a3c82d11520eda09fc22f044e3944a8592b880031424020839905360e3c64d8c21053a31646fa8ccd02861c5c30a8a8d194e064c09f81dd05461d9433983e119aa000209fc50907320104610838f1936329c00e81430c2a1c5c58b80ab8156031e1f0823c815725ac4b68965116a20cc43f8457021e0b2406380ab0eca04fa020c143071e0e6400e87e5028e2be45868b091342185438b8f4b294225ac4b0896d0452089c45a889d115221fc728836d2a8204ec164832d0ba6010416a801d07c24ffc58c414798360d4464b4143873a0e642848c78827f20bc45693b5021d04ee195818f1ca102b644b80ad05d20bb4830413786c20d8c26d40278f7a07c2009c013004d03963e280e482470c0418541218c8a05aa057c011015d02862d780a0811b1bf404641118bee070a085c0b90415042603d8498814f010411d409f813e029a083c395033d03ae3e6836481cf092c0a740e58f7a10c2070c7ef0e1903560cc83cc81a71a2439a401f87f60df400f40cf803a0ea2061c40b136501ce0668b04809730cc7c54047860a0b8c3b581f8808b015cb188bfa805700ac5bc804b00e500ae0258b8f008e2e540228b910cce195c0bb8ae7273e056c13980d316ee1d7c2c1853d143a0f6c25b8b6901aa00ac0628d79169e582c44288831a6e25e44a489ed0c3d00ae070804b171e011c5ca8045172205dc573939f02b609cc32b80d316ee1d7c2c18a1d0a7a07a40678b5913860894061802b0f861282061c9c300962e3c0bb8ae7008a2e440238b9501a62ddc32b875f0b0614f49cf815b019e2d6407580e1143a030c22d846d03122e22070c04b171e011c5ca8045172205dc573939f02b6195c0698b770ebe160c29e8a1d03d209cc98593bf03da1f143dd87c7062a130411240d380962e3c0238b95008a2e440bb8ae7273e0f440ad40cf80962e3c0238b95008a2e440bb8ae7273e056c9c383d116ed02ee13085450cae250c3d9961e80972dfc0238b95008a2e4405d8ae7019e2de4025887480f301e407293c0819f02ec57380451722011c5ca80cf02b6589432b80cd106a2d3a067c047172a01145c8850707a20f6c5c98b7716d2183c3af86e51af902ee05d817716f102ee0228b91092a2e243378507172656644a988c117e1012e30785071725011e0238b79008a2e44025804f02b64ecc45d896516fe141c27d8b93135e2e2a025cb8f008e4eac5bc404787ba01140238323024e01145c8804716f21fac20288bd129a)))) (q (q (ReplayFast.packedGroup 6 0x10401881770032004c0038105009a31fc68896a1116e22a402e853d17d6583c3d283d90eb61db41388cad12f63424093811d18c2513c9e68ca30596011c01d830f09b60dd4054405d80620074015804d020a3444b5088b71152006c020801900ba0f640938cad0ac6583c3b68d09279a0b2c056405d80620074015804d020a3444b5088bf10a6004c63f801b0032056c0ac96b7011a3422020c01b0dfa041401cc03102ee007402693ab00ba00ac67081571a2500c60bb8105198a00740158177002631b400d806b0ac60064035801b00721bf408e8271008200c413380072c1e1db4023951b124a211426d8153015206140d6406b84ce010401880390e42006c0bb8013000e04ac00e806b0f3a19b4acf860309a213f4088812880d7006c3f781770032004c37e87a4808f1bf45f587ef01fa052c0d080a90c4500e601c804182ee01ba01cc039008e099ca8d89211152249442287e90062006c0bb8013003a16cca3f8eb9035e08d41178ccf179a1cac9d183d919a232a49e692bd075e0c9402080f0808f099c04385b3187d00c60bb803108fe3322018c17700261e3400d86fd00d61fbc27e8019011a05dc0098105003a0134093812d00760abc3ba85631bd65b3c3ca8a35108d006e0bb801307da05dc082801d009a13e400d853d00624b046dd8ccb198e32249b8401b824e004c0bb808b1735006600c800902c1004e02387090026011c39e80090f46215c00d809080bb34449d58cc68027011c09580bb00ba041400e80470256006c026862907ba004c0e28ff1240a155c03e40bb808e006c05e8007008e007429e812b0176006c08281710a1e013431483d707ba004c26d950109d613bc09281c5021a0fac07940bb808e04ac02ec3610036017203ecba50056021c2634047820a01340238d11008e004c0bb8105003a0134a428855187633145a186130fa1011e0bb80470026056c2a292c1017601be0268cc6808f004c0bb804700de4eac5e74047809a011c66c406f802605dc620801d020a215402687ed0b0a249c496894d11824ecc65e8dbb2bc5012e4aa94591246213c2a2939505d63cc2023c047258215140ad4047809a3462009c013020a00740bb8ad48027049c009803b059606040938d5707aa05dc082801d009a00ac27c8047198a34446568d091ace5a82023d3ab198e3294661951b0ece07849554013824e0d8c1388105030204ac0bb849b2bba047400e84f91aae00ac0048007009a01741f085f1002614f410e8b39030a021c9b78031a90a3454662804b1a21004e1f080130062188a010d01b0d0e3e0a00dc12d00de29cc01083dd0fde1cf437f8007003a013400d87c514261dbc00493311b3a1a441458047049e1b9c27982ae80371cf4010806f023a04b41f08a7300361fbc37f87e303f21c6c1eb88f306ce0f5c53983dd0e7a1bfc082801d009a054c61e8d9d168a00643f493ab01c22e9c608853d130501be3f783dd0e7a1b1c3b78743004204b439e8105009a3674348930b008e1b9c09796ce8043008439e801b07ba0414ad986c70ed6375c0938789000e04ac50d825480430a241ee87ef0e7a1bfc0038105025600740268a730042002400c93472366126c5008b4701ee12441eb8641024e04b44798a4702a60b3c0c34021824e006c1ee8007020a04ac539924915b656ca00dc01b09fa0f743f786ff003a013408e812d004229cc2548a130e3a1c6c1f083d711e6108409d8183022e12e4add8153030e049c003812b009a2572010c73d0d8e1dbc09684fd07ba041402680211b3a4c2c03e888f2d9d0086096873d023a1fbc27e86c70eda03f43b787430dfe001c2fa83e10f2a045c26d835b00dd006e39e87e30e8e13f43b6839107ba1fbc39e86ff000e01341b0879d026e188c010801b28ba367415980f5025a03f2045c153023a05dc08280a9030a053a035c1730f7d014e157817e80a30f4c1eb8338800f001c0bb8105003a014403680ce80a3001c3aa84d309aa000c00681770012041424d8053099a57740738a8100a1014e0038391000e000c0bb810509360074026812d0632577493280e70fc621cc3da80531b3a030403540538f86024c2cf925509fa0f22003c10500a60074003850e80a7014c045800d0622003c082804d09fa071470d4157939a5a820aac60f0c2630fa082c177063204142838177003a50740aa8156820b057c2c38507020a0134333809110ad057e02681270a0e537471241058256049c17b804d020a1f340b98309060a057c3cb84d310720e9c69d8ebf0167243c05989ea82bf141c093815f09aa0c140ab803a82bf0c140af850702c2055e0bb812b003a00240ab415f8a0e00740bb817302be0c140b0c1270075057e3e387cd00120eac2f083570381055e02e83aa828300ec1e0930a817b05dc0a98141029e061426880bc828305dc0aa8127092a13ec095804d0c52091469e959d1c0d02f6093817702aa04b408e89f101520504260803b017a0f040fa415586c2108a0a7c01d009a00ac27c81ad108a22ec3298cc50b6e331a0a3caf9169a3062037c06f0709050e22987a8807b00f4856413f82b2008a09dd249056e15da037c06f070d044e3d387b30d3500260048d0c81af0e6c06b409780d20b42036c50f00064aca004c17700da013400c801d0cce1e6c3c988570e8e0022036c1772bba) (ReplayFast.packedGroup 6 0x1a40188085010600e2018c12501c21a5405d4007a756001c0188087010a0262018c03101e5022604480f301224eac018ccb501b200c2048cb85196e2d94650408980d202240488095105e19ac42288bd08062df473f8c9a812b049c08740918122033c5b280ba81134eac08a80eb0152025404480ab0a824d746f84115a756045406680d9021e32645bd94f3105d045659e81b10a3a15fa06cc0cd01b104261ee80468207298c04840f9820603e201ac7bb0069009e3e6802682071ac40e841018c5225f2019c03301dd027e1318678806f00dc04f40358f8e00d207fc6c3011503f6041871881a701e434840938586050a000c50904de102c0008213093619fc069838f07c20f5418c8101043a1f240cb86b901fa124470180930a4e200207ec5591145034e284849b01fe142c0008213081609bc4b9400b8d720afa000c17504de1adc2848001020601f411281e50816142c08a87f1093619fc1d18d310d06034cac584d90d1e027416d84ff01fa045c269800b25461dac084411787461dec04e84db019204747b783770c5a13145a8895f051e0c0a000c50907c2000208ac3d907aa040a000c10308160004566410382ea09bc20583e503ce00b411240f98d62040a06cc1db0a822daa034c11704da01a406c40e7882202be184801e814f056c06680d4813b1ac40204099812a010c073406984d2026201ec09d014e00f2016ce4d041e01a4369802d022901a608280050d7200b451f840b1c9a0eac1d48069060e09fc2874069820a28fc340840b10de0dd41bc8068805b041451f8681065e046c08f840b1c9a087c0fb850909261fec00689e1283a00141d583a9068e0d54025802d10de0dd44c48069826602bc0bf402d86d2094418380f904ea00b452d81cd0ce201a2003c007028d01160038044820f001c083414f800e1b1202bc00700ad036600380d880e7001c039408f800e023a0a5c9d10639050600382ac8277001c4a74139800e35ba09bc9d1148d04ce00383308263001cab4412f800e0c82096c007066d04ae0038c568253001c9824127800e0fda092c007147104764e88e328237001c4fd4117800e059a012c0070049044600396248217274449b4105800e138a07dc007135103de00389a481eb001c58040f1800e2c1a077c00715f903ae0038af881cf001c57640e3800e2c82070c0071669037e0038b2681b7001c59640d5800e2cc2067c0071615031e0038b288183001c59140bd800e2c1205dc00715d102e60038aea8157001c58440a9800e2bba04cc00715e9025e0038b2e812b001c5714091800e2c5a045c007162502260038b1480f7001c24f404d912204d440e86bf054a0572021c313009a102c03d8089008603549bc4043809a102c03e86b109a6010a044c40f0626102c1ef804d0fe20a5c10a840b0021013635b804d0a16013413b83130d620f4c03e82df018501fe4ec80ab0e0501361ee831300fe28fc03c804d0a1e1fc418680de809b0c4c51f83df081e01fc1e987f1009a065414b8099002d01fe358831300fa28fc26692a3151600ea03ec04d01b601f4002804f0d06086410783e107be119c1d582fb0202126a03ec0110fe201346ff80db1af20f6402786830432083c1f083df001a1a0400b8677060e21bc03e834b16a101f63c88095019101a607191dd23b6114c7ed40678d620222025c04b00d2102c03c404b80ce32cc025807d0816018a03ec07d0096102c1ed813d0a1d012e025806900fb0e54002803b0e420c4c35483c280973384034800700962f6403e800715e209ac17f8b3f00b709ec997404b800e01fc03487fd0d62022c57d8ae516464cbc49289231136213c0258a6516060a3c0ac80ef06a62c7c36f89aa8097001c04c8ae516461f949978925108a024457d83cf0a1e2c3c26e804b0272016c25c8b1e8123001c0d78eb916062c741c68f5f1fe633bcad0408b80fe033413080690ffa1ac40458091170e139c493866b280e0c4c5ab4091810230fc99789270cd6501c1898bf281174bec06682610162043c67b8c3f170e19ac0638927190615fc25c81aa80ff01a4003807d881609dc189806f04ee0664205801100760ec44ca406f8332060c38586ca80d332cc033d3ab19c201ac2498401000e01bc03e811b080622fc419806700d101be037807d8a122b2a037d3ab19c2124c027806b000e019c66d884d19cd01ae0038b1a80d34ae466d40638332018a032c00700cd018e008870080bb584c204823527b9011e00383228083001c252403996964eac5a9401b877604ca008ca250072073c023801100fe126c33f801b007201344e886b1037a0104125806302020aec4d9934b02160c6432683c30b5216841e983bb0aca03540754047802201fc24d867f007201344e8806501f60102008c07f0936006c01c86b1008e00444d9848d28ba01740cd87af10922b241e084f1062611241f4405d80d21ae41684047809a57b200dc0470d6226cc03f849b00ba0044a2e867f0d72006a02ec04700d201fc24d803913a2265c2468818808f00e4137817500fe126c0de803b0cfe02e403f804109b2040416e83d107aa2d4426782a0808327c40a084908073013404c4031800e2c4200ec13124321154909401b83f213c404b4019826a4d842c78cea802732ec1ee8bfc800f041401c80312756006c3f7801d0056)) (q (ReplayFast.packedGroup 6 0x510406d401b8072056c9d58c3b01b6021400d400380520b6c358801d000a1adc0018031009600bca6b890d006a52ec3588005074e0e7403240358d62001441c85e9074e016420b800307520e8c0d28001068e0d841b18355012604a47b78077175e01fc81b904920720a1431981350d7e274c3b1402f8d62007400286b70006012c1d3803106320bdc41c868f1a76453c43680b32492243401783a907460694000834706c20d8c1aa8093025201dc03f9049014a40e2017c01d0d62001435b88390006012c018831905ee1a3c1d3914f10da02cc924890d0bd234ec017831680630c4c51f8029803a00140c5401d8c9a0c4c933930b1bd61ddc0f9848909263994474800b003a1b4c3a3953f0751007600a801185b6004200dc0391a26036c3f39398800b006c00880048037047c0024017810e021405c4005805a001400680170d6e01f4062801b00f2124c8db8319060204ec35882468037003400b86b91c9a01f400d831307b60f4413986d9043e03744f795f70a1d006e00680170d6e3934566810d0bfe0922001c1510006309200cc843187d003e00c8fe70036003c7f9401b8ca200647f380551ba2195200cc0191fe64a6c00d801903fe3fca00dc01b1fea3fbc00c8ff3013a15e43bd804f003a3ddcb3488cb128a24642a38e450a22008c7d085231fb20d6c12f8fed0a263fac32085090c8e11d200ec0191fe602740278e4c803700640a68ff2803300643288054803336fc21286510caa060c32880550caa3e844c78d87016a008c7f385cb082a005c7db801902de1b1c7fa825b250608ac462804d1c463b247ec4019abaa3e847f386511b7e008c11583470692195404d8fd88027004c0208035003209dc0cc801103a9006600987fd0032012c189809d26f2006ca178031003a00149bc8ada803b004c00c87fd00620c4c9bc801b285e012c24d867f0086143ca9f80290e5600740fc8a0f007e04f2018c4d30fb201b200dd4f5002e143c2698a2080331adc020801380f2046401a801907b60f7400980791c9a07fc2c3815b0a124de403295d519760be200cc01300f200c4128838304fa1ffc348801b003100c6009807526f209f403c87ff006a1a4428386290032006c1c2838300e2161c03d9265011e03441e883d3097a39340188129008900666fa807a802701e43ff8013003200f41de8d3106121a4201ec27d00f200641bd89f1060e1a4200cc013030601e401a80191c9a0144269880f001e00f200cc0790026060c01a83df03fe018400c84d3001a00f60518100803300d427d807900c20f7c28481f7168e060c1b481ff26f200f412387d7004638fc525801923ad018603c811880a301e408c80511c9a01e43488309002613ec5a38183006a01840b18a691c0e2fea030c34b01f214240304051802613ec5a3803500e604ac094805100c6029c30a878e80c714349bc806280a305bc1a5401389f62d1c03c803507ba0f6c06982b1002606641bd937900a2019c09480630c522fbc09b406787b601e42838045a6f239340ff862900c61f5c83d401381a60c1c1ed8e4d07ba07fc1e7834709f62d1c0c1807904fa00d41b489f1008a0df4390807b0aa629440288067002604ac83d406780f218a472681ff00ce01a467187d7212e428483581b90c2223fc67b89c9018101a60b18a6880cf01e4314812902c6018e726803080a3134c1b3404581a60c1c13e89f1061213ec5a380790ffe0484932807a806b011439581a1251253d40a280510ffe09f401a835b017e039c1de819480a301140d0872b006a041a022c0510d6201e424d831308f2018c287827703320114037812f09aa072435b84a680c7014439084d70c4d0146020850700a101869bc805b80ca0e9a028c0410a12134426b84c109aa36fc9bc802f00a20d1c1ee835b03fe18a49bc80651a7a405480e901b046e27a47fc4051808213442608dbf00a2015e0c1803a80a31ffc13e807b0d2237d4068801b24ca02849f38382808b2d1c13b93cb266a039436a847a807f13f403683db1c9a4de41e78f5f062650bc1e38066807300fc0158509007100fe0238cb3011600e401f8cc10322124c65f403f89f600e200ac015002d00e601f850b007100fe662808b1966332401c8c1b010a0d440588041192e00fc0ad800100c500fe066808a807300ac0458cc504d603fc01c805b199100e6015808b198a32cc00380fd199500de0d38159006e03b2018ca5b14d2161c0ad82030039001e285802b008e001c3f786b10dfa015c1a387a5034a13441f1876f0d52014409f8030800f141c003403180ae056a003c057000e00c401c8bb927562efa01cc7ef013a1bf402b87a50a7a01a401c80f118de033497a88bf080500e62bf92c1124e03d433580cd259a2daa018c00718e6001c02183d300ae02740188bbf01e229345248c691806323c12e80cd03b202143098835040a043c417882d1066236c43c88a912a2116422b8113007e10bc1dc890705d223141698135058a01844014031817a015c1358031176e2e8c5e080852a36184c4938f5d0cd625343d9810f2bc60bac0be403184d603640668031124e19ac087850b008900c637e87ef2a3615fc646853d2541001e15a850b02121a040a58a7307ba015c04e877b09fa023404480070206009445d88bf108a20cc01895b301e62e1474180e28063) (q (ReplayFast.packedGroup 5 0xb400394dd0031001e005800903fe060c01d8013018a00540b7800d1b7e001401c840b024615541978e4d1b2a1c941ef83db000e396471f8179149612fc0f6801f003a04b400d80332885007e2058e4d07be36fc01c832f0e4a15541ed80071496083c0b785070fa635641248247005d00560028003030636fc01c8309060e0094208840f002a009c0fc8149015e1a9c1bd846f041e18d400f81310a5e1a4a00fc529263500561b3834b000d004e01f8003060e001400f816f005a102c01e9655065e39346df803910de0f6c01b8725000e3564009878f001e576c01a80310056020400a403f800a141c09c801f0dfa000c184802d11d2107439f84cf0242103c01f80ad00be283c3bb8e28807f1d3c37e816f005a59541978e4d066a36fc01c872507b6001c525800f1c7e1e3c22a802e803f007c01ec8e9005a00ee0618004805b027400481fe803f02dc19792ad1c9a3af4024802d000a10441ed8007003e0d2a01ac0350c2200c201cc3d11c9900ce22a81ca8027001c26b8a4a800f001c005850909f602f40058507190600ac63d927517f9004630a80388013142400484fb0df21c1c008810b0fe600141e980050dfa1e44064845d0026225439682d700650026284855d0fe6013c7268009264e162c27d80050816004c029803a801300240278e4d047e00ea01cc155007100060008ce28073000461e40378002053a01ac0010a3d00ce000808e8063000465d402f80021f5a012c0010209007600094848037000498040158002025a008c00100f5002e0008040800f000464040058002011a001c691000300440018005073a102c000800707d900160028011081600e400a800b1595005600880010005002e008840b003500162848003802a009400e800302b6002c032804f00564de401c8265000a3cd402e40258a0e002a00ec00302b6002c032804f092600443478c3501de3104074801d01ae5b2c01c401d8022309c205803280170044205802b0072009401c84f9003a00aa001c02b0022044400180150072002c1c88065003a078c008400b8006004400a83a10e4207dc0058e7107d9000e008840b0005001635b80050d6200c4077400380220eac16d80050d62000c677805a804b4eac0a04003805600bc01c801103ee009445f80351176211445b83f107560b6c08886b700060014358875d12be029c06682ed04fe03dc07d80c70ace032c0c68851087211f401b81ac806b07dc077812b013e309a017c1f7002a00e4015802f0926006c56640318042035430a806a805f336c06f868d19fd0056205801180220054002805680531424032401d880622fc41993ab1382) (ReplayFast.packedGroup 3 0x180050816001c0fe800f0002004439794dd000e36fc00980290015001e0058009081e003c3978007001a35ac6ac850926f2134c007872f29ba000427d8015159220c40864015800200b41a28246801b003c00080110e5e53741ed8e4d005a386a003c00f0002004439794dd005a001c70d914500464834512800d13460d3c11591f08003000400a802e8003003c397800529ba00040168c270c221d1200ac009001500463978010801f003c283800a801f003c0024013805a0082007c40b001630fc0098509002e4de40074013801600942838009005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34306 : (runProg 6 (evenMask 217) (s34306,get4 s34306 0) p34306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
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
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h38 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3316,Z6852,(R u1 Z4 1)⟩,⟨Z686,(R Z4202 u84 84),(R Z7676 u28 28),Z686⟩,⟨Z1606,(R Z5229 u84 84),Z1606,Z1606⟩,⟨Z2645,Z6139,Z2645,Z2645⟩⟩,⟨⟨Z158,Z3527,Z6998,Z158⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4514 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),(R (R Z5556 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),Z6283,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3706,Z7168,(R u79 Z346 79)⟩,⟨(R u88 Z1156 88),Z4815,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2274 108),(R (R Z5795 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u106 Z3005 106),Z6555,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z504 106),Z3882,Z7305,(R u106 Z504 106)⟩,⟨Z1387,(R Z5015 u100 100),Z1387,Z1387⟩,⟨(R Z2477 u44 44),Z6023,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3188,Z6727,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R Z6884 u82 82),(R u65 Z28 65)⟩,⟨Z715,Z4320,Z7785,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u100 100),(R Z6172 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,Z7034,(R u1 Z200 1)⟩,⟨Z924,(R Z4581 u100 100),Z924,Z924⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5613 u100 100),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z6319,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3758,(R Z7193 u82 82),(R u104 Z392 104)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4864 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6591,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4007,Z7422,(R u79 Z557 79)⟩,⟨(R Z1441 u84 84),Z5054,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2526 113),Z6052,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3222 94),(R (R Z6752 u28 28) u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R Z6909 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z743 79),Z4390,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2732 113),(R Z6210 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,Z7066,(R u65 Z239 65)⟩,⟨Z980,Z4636,Z980,Z980⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5719 u38 38) u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u49 Z2926 49),Z6420,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R Z7232 u28 28) u82 82),(R u65 Z434 65)⟩,⟨Z1285,(R (R Z4912 u38 38) u102 102),Z1285,Z1285⟩,⟨Z2352,Z5955,Z2352,Z2352⟩,⟨Z3101,Z6627,Z3101,Z3101⟩⟩,⟨⟨Z602,(R Z4084 u100 100),Z7462,Z602⟩,⟨(R u94 Z1481 94),Z5112,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2542 49),Z6085,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),Z6776,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,Z6942,(R u1 Z104 1)⟩,⟨(R u15 Z762 15),Z4448,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),(R (R Z5477 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2800 u102 102),Z6234,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,Z3661,(R Z7115 u28 28),Z300⟩,⟨(R Z1072 u86 86),Z4737,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2204,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2204,Z2204⟩,⟨Z2966,(R Z6482 u28 28),Z2966,Z2966⟩⟩,⟨⟨(R Z482 u42 42),Z3858,(R Z7270 u82 82),(R Z482 u42 42)⟩,⟨(R u94 Z1326 94),Z4964,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2390,Z5990,Z2390,Z2390⟩,⟨(R u63 Z3137 63),Z6702,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4140,Z7602,(R u15 Z634 15)⟩,⟨(R u94 Z1545 94),(R (R Z5161 u38 38) u102 102),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2593 u82 82),Z6107,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3268 63),Z6814,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z6860,(R u1 Z12 1)⟩,⟨(R Z695 u30 30),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z7684 u28 28),(R Z695 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5237 u84 84) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2657,Z6155,Z2657,Z2657⟩⟩,⟨⟨Z163,Z3538,Z7007,Z163⟩,⟨(R u113 (R u65 Z853 65) 113),Z4530,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),Z5574,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),Z6288,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z364,Z3722,(R Z7173 u82 82),Z364⟩,⟨(R u88 Z1162 88),Z4827,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5807 u38 38) u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u106 Z3010 106),Z6560,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z517 15),Z3886,(R Z7334 u28 28),(R u15 Z517 15)⟩,⟨Z1392,(R (R Z5021 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6030,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R Z3200 u30 30),(R Z6731 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,Z6891,(R u65 Z32 65)⟩,⟨(R u15 Z727 15),(R (R Z4336 u38 38) u102 102),Z7796,(R u15 Z727 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5269 u84 84) u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6184 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3589,(R Z7038 u82 82),(R u1 Z211 1)⟩,⟨Z937,(R (R Z4592 u38 38) u102 102),Z937,Z937⟩,⟨Z2096,Z5661,Z2096,Z2096⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6339,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 Z397 104),Z3762,(R Z7200 u82 82),(R u104 Z397 104)⟩,⟨Z1239,(R (R Z4870 u38 38) u102 102),Z1239,Z1239⟩,⟨Z2331,Z5882,Z2331,Z2331⟩,⟨(R u127 Z3062 127),Z6596,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,(R (R Z4015 u38 38) u102 102),(R Z7428 u28 28),Z576⟩,⟨(R Z1445 u84 84),(R (R Z5063 u84 84) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),(R Z6758 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R Z6915 u82 82),(R u65 Z66 65)⟩,⟨(R u79 Z747 79),Z4405,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R Z5307 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6219 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3635,Z7074,(R u22 Z255 22)⟩,⟨(R (R Z996 u24 24) u28 28),Z4684,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u106 Z2170 106),(R (R Z5723 u38 38) u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2932 49),Z6442,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3827,(R (R Z7237 u28 28) u82 82),(R u65 Z446 65)⟩,⟨Z1296,(R Z4923 u84 84),Z1296,Z1296⟩,⟨(R (R Z2370 u38 38) u42 42),Z5960,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u108 Z3109 108),Z6663,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4098,Z7467,(R u108 Z606 108)⟩,⟨Z1492,(R (R Z5139 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z6091,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R Z6781 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z6965,(R u65 Z118 65)⟩,⟨(R u15 Z766 15),Z4458,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,Z5528,Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6246 u28 28),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3668,Z7129,(R u15 Z309 15)⟩,⟨(R u22 Z1083 22),Z4747,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2214 u44 44),(R Z5763 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2986 u42 42),(R Z6488 u28 28),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z488,Z3862,(R Z7281 u82 82),Z488⟩,⟨Z1341,(R (R Z4970 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5996,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),Z6708,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4156 u38 38) u102 102),Z7631,(R u79 Z648 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5166,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2597 49),Z6112,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z6820 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z6872,(R u65 Z20 65)⟩,⟨Z706,(R Z4232 u84 84),Z7735,Z706⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5247 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2665,Z6161,Z2665,Z2665⟩⟩,⟨⟨(R Z188 u84 84),Z3553,Z7015,(R Z188 u84 84)⟩,⟨(R u22 Z876 22),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2029,Z5587,Z2029,Z2029⟩,⟨Z2860,Z6298,Z2860,Z2860⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3739,(R Z7180 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1216 88),(R Z4849 u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2295,(R (R Z5811 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3019 63),Z6566,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z525 15),Z3976,Z7353,(R u15 Z525 15)⟩,⟨Z1424,(R (R Z5026 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u49 Z2514 49),(R Z6035 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3210 94),Z6738,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z6899,(R u1 Z37 1)⟩,⟨(R u15 Z732 15),Z4368,Z7838,(R u15 Z732 15)⟩,⟨(R u106 Z1758 106),(R (R Z5275 u84 84) u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2706 49),(R Z6195 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R Z7045 u82 82),(R u65 Z221 65)⟩,⟨Z961,(R (R Z4605 u38 38) u102 102),Z961,Z961⟩,⟨(R Z2108 u42 42),(R (R Z5678 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6346,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3771,(R Z7218 u82 82),(R u1 Z408 1)⟩,⟨Z1254,(R (R Z4874 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2341,Z5914,Z2341,Z2341⟩,⟨Z3073,Z6608,Z3073,Z3073⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4044,(R Z7433 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨Z1466,(R Z5070 u84 84),Z1466,Z1466⟩,⟨(R u113 Z2534 113),Z6067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),(R Z6763 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R Z6920 u28 28),Z88⟩,⟨(R u79 Z751 79),Z4412,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,Z5418,Z1822,Z1822⟩,⟨Z2753,(R Z6224 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z275,Z3642,(R Z7095 u28 28),Z275⟩,⟨(R u22 Z1027 22),Z4704,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5745,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2947 113),(R Z6454 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R Z7256 u82 82),(R u65 Z452 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4932 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2375 106),Z5966,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u108 Z3114 108),Z6670,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4112,Z7486,(R u108 Z610 108)⟩,⟨(R u94 Z1529 94),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2550 49),Z6096,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3259 127),Z6789,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R Z6973 u28 28),(R u65 Z129 65)⟩,⟨(R u79 Z786 79),Z4468,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),Z5539,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6260,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3684,Z7136,(R u79 Z328 79)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4758 u100 100),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u108 Z2223 108),(R Z5782 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2991 u42 42),Z6535,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z3868,(R Z7289 u82 82),(R u106 Z495 106)⟩,⟨Z1370,Z4978,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6007,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),(R Z6714 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4172,(R Z7649 u28 28),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5208 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6122 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z6826 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6880,(R u65 Z24 65)⟩,⟨(R u94 Z711 94),(R Z4244 u84 84),Z7763,(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5258 u84 84) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2670,Z6166,Z2670,Z2670⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3564,Z7026,(R (R Z192 u84 84) u100 100)⟩,⟨Z888,(R Z4572 u100 100),Z888,Z888⟩,⟨(R u104 Z2076 104),Z5603,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6311,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z383 104),Z3746,(R Z7187 u82 82),(R u104 Z383 104)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4858,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2304,(R (R Z5815 u38 38) u102 102),Z2304,Z2304⟩,⟨(R u63 Z3037 63),Z6579,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3996,Z7393,(R u79 Z544 79)⟩,⟨Z1432,Z5047,Z1432,Z1432⟩,⟨(R u49 Z2518 49),Z6042,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3216 94),Z6747,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R Z6904 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z737 15),Z4376,Z7851,(R u15 Z737 15)⟩,⟨Z1783,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2717 49),(R Z6200 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z7051 u82 82),(R u65 Z232 65)⟩,⟨(R Z967 u84 84),(R (R Z4612 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,(R Z5714 u100 100),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6410,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z421 1),Z3794,(R Z7226 u82 82),(R u1 Z421 1)⟩,⟨Z1262,(R Z4904 u84 84),Z1262,Z1262⟩,⟨Z2345,Z5930,Z2345,Z2345⟩,⟨(R (R Z3095 u28 28) u44 44),Z6620,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4064,Z7451,(R u108 Z595 108)⟩,⟨(R Z1471 u30 30),Z5104,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2538 113),Z6072,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),Z6769,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R Z6934 u28 28),(R u1 Z92 1)⟩,⟨(R u79 Z757 79),(R Z4432 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5460,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u22 Z2771 22),(R Z6228 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3651,Z7105,(R (R Z296 u86 86) u102 102)⟩,⟨Z1063,Z4720,Z1063,Z1063⟩,⟨(R u106 Z2182 106),Z5751,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2956 113),(R Z6460 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z471,Z3847,(R Z7264 u82 82),Z471⟩,⟨Z1318,(R (R Z4957 u38 38) u102 102),Z1318,Z1318⟩,⟨(R u106 Z2381 106),Z5972,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3119,Z6692,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z621 15),Z4132,(R Z7577 u28 28),(R u15 Z621 15)⟩,⟨(R u94 Z1536 94),(R Z5155 u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2570 113),(R Z6102 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3263 127),(R Z6806 u28 28),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z148,Z3510,(R Z6979 u28 28),Z148⟩,⟨(R u79 Z791 79),Z4496,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,(R (R Z5551 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2829,Z6272,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z340 79),Z3699,Z7144,(R u79 Z340 79)⟩,⟨Z1148,(R Z4773 u84 84),Z1148,Z1148⟩,⟨Z2241,(R (R Z5790 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u106 Z2997 106),Z6540,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z500 106),Z3877,Z7294,(R u106 Z500 106)⟩,⟨Z1377,(R (R Z5003 u38 38) u102 102),Z1377,Z1377⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3175,Z6721,Z3175,Z3175⟩⟩,⟨⟨Z676,Z4188,(R Z7658 u28 28),Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5224 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6132,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3297 127),Z6845,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z6853,(R u1 Z5 1)⟩,⟨Z689,(R Z4204 u84 84),(R Z7677 u28 28),Z689⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5231 u84 84),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2647,Z6140,Z2647,Z2647⟩⟩,⟨⟨Z159,Z3528,Z6999,Z159⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4518 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5557 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),Z6284,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z3716,Z7170,Z349⟩,⟨(R u88 Z1158 88),(R Z4816 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2275 108),(R (R Z5802 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3006,Z6556,Z3006,Z3006⟩⟩,⟨⟨Z506,Z3883,Z7306,Z506⟩,⟨Z1388,(R Z5016 u100 100),Z1388,Z1388⟩,⟨(R Z2478 u40 40),Z6024,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3189,Z6728,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3366,Z6885,(R u65 Z29 65)⟩,⟨(R u94 Z717 94),Z4324,Z7791,(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5265 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6174 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3577,Z7035,(R u1 Z201 1)⟩,⟨Z925,(R Z4584 u100 100),Z925,Z925⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5621 u38 38) u102 102),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u88 Z2889 88),Z6326,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3759,(R Z7194 u82 82),(R u88 Z393 88)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4866 u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2321,Z5863,Z2321,Z2321⟩,⟨(R u127 Z3056 127),Z6592,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z562,(R Z4012 u100 100),(R Z7424 u28 28),Z562⟩,⟨(R Z1442 u84 84),(R Z5059 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2527 113),(R Z6054 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u94 Z3223 94),(R Z6754 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R Z6911 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z744 79),Z4392,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R Z5289 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z6211 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3620,Z7067,Z244⟩,⟨Z986,Z4640,Z986,Z986⟩,⟨(R u106 Z2167 106),(R (R Z5720 u38 38) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2927 49),Z6428,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3820,(R (R Z7234 u28 28) u82 82),(R u65 Z437 65)⟩,⟨Z1286,Z4916,Z1286,Z1286⟩,⟨Z2358,Z5956,Z2358,Z2358⟩,⟨(R u108 Z3105 108),Z6628,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z603,(R (R Z4086 u38 38) u102 102),Z7464,Z603⟩,⟨(R u94 Z1482 94),(R (R Z5118 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2543 49),Z6087,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z6777,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z6943,(R u65 Z115 65)⟩,⟨(R u15 Z763 15),Z4450,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),(R (R Z5478 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2801 u86 86),Z6236,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3663,(R Z7116 u28 28),(R u15 Z302 15)⟩,⟨(R Z1074 u86 86),Z4740,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2210 u44 44),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2969,(R Z6483 u28 28),Z2969,Z2969⟩⟩,⟨⟨(R Z483 u42 42),Z3859,(R Z7271 u82 82),(R Z483 u42 42)⟩,⟨(R u94 Z1327 94),Z4967,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u106 Z2393 106),Z5991,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3138 63),Z6703,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4142,Z7604,(R u79 Z645 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5162 u38 38) u102 102),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2594,Z6108,Z2594,Z2594⟩,⟨(R u63 Z3269 63),Z6815,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,Z6861,(R u1 Z15 1)⟩,⟨Z702,(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z7685 u28 28),Z702⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2661,Z6156,Z2661,Z2661⟩⟩,⟨⟨Z164,Z3539,Z7010,Z164⟩,⟨(R u113 (R u65 Z856 65) 113),Z4538,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2009 104),Z5577,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6290,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3724,(R Z7175 u82 82),(R Z374 u24 24)⟩,⟨Z1167,Z4834,Z1167,Z1167⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5808 u38 38) u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u106 Z3011 106),Z6562,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3902,(R Z7339 u28 28),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5023 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6031,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R Z3201 u30 30),Z6733,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,Z6893,(R u65 Z34 65)⟩,⟨(R u15 Z728 15),Z4348,Z7813,(R u15 Z728 15)⟩,⟨(R Z1735 u38 38),(R (R Z5272 u84 84) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6186 u28 28) u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3591,(R (R Z7041 u28 28) u82 82),(R u1 Z212 1)⟩,⟨Z940,(R (R Z4600 u38 38) u102 102),Z940,Z940⟩,⟨(R Z2104 u42 42),(R (R (R Z5663 u38 38) u100 100) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 Z2897 104),Z6340,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3763,(R Z7201 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1247,(R (R Z4871 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2338,(R Z5886 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3063 127),Z6599,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4016 u38 38) u102 102),(R Z7430 u28 28),(R Z587 u44 44)⟩,⟨(R Z1446 u84 84),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2531 113),Z6063,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),(R Z6760 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R Z6916 u82 82),(R u65 Z68 65)⟩,⟨(R u79 Z748 79),Z4406,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R Z5308 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6220 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3637,Z7078,(R u22 Z259 22)⟩,⟨Z1023,Z4688,Z1023,Z1023⟩,⟨(R u106 Z2172 106),(R (R Z5724 u38 38) u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2940 113),Z6444,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3828,(R Z7248 u82 82),(R u65 Z447 65)⟩,⟨Z1297,(R Z4926 u84 84),Z1297,Z1297⟩,⟨(R Z2371 u42 42),(R Z5962 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u108 Z3111 108),Z6664,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4100,Z7475,(R u108 Z607 108)⟩,⟨Z1493,Z5144,Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z6092,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z6783,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z6969,(R u65 Z126 65)⟩,⟨(R u15 Z767 15),Z4460,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z5532 u100 100),Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6248 u28 28),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3670,Z7131,(R u15 Z315 15)⟩,⟨(R u22 Z1086 22),Z4749,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2217 108),(R Z5774 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2988 u42 42),(R Z6491 u28 28),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z489 106),Z3863,(R Z7282 u82 82),(R u106 Z489 106)⟩,⟨(R Z1364 u28 28),Z4974,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5998,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),Z6710,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4160,Z7632,(R u79 Z656 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5167,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2598 49),Z6118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R Z6821 u28 28),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z6873,(R u65 Z21 65)⟩,⟨(R u94 Z707 94),(R Z4236 u84 84),Z7737,(R u94 Z707 94)⟩,⟨Z1659,(R (R Z5248 u84 84) u100 100),Z1659,Z1659⟩,⟨Z2666,Z6162,Z2666,Z2666⟩⟩,⟨⟨(R Z189 u100 100),Z3559,Z7023,(R Z189 u100 100)⟩,⟨(R u22 Z877 22),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u104 Z2064 104),(R (R Z5589 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2870,(R Z6301 u28 28),Z2870,Z2870⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3741,(R Z7184 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1217 88),(R (R Z4850 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2300,(R (R Z5812 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3023 63),Z6567,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3984 u84 84),Z7359,(R u15 Z531 15)⟩,⟨Z1426,(R (R Z5027 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u49 Z2515 49),(R Z6036 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3212 94),Z6739,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3397,Z6900,(R u1 Z38 1)⟩,⟨(R u15 Z734 15),Z4370,Z7840,(R u15 Z734 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5276 u84 84) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),(R Z6196 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3596,(R Z7047 u82 82),(R u65 Z225 65)⟩,⟨(R Z964 u84 84),(R (R Z4606 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2110 106),(R (R (R Z5708 u38 38) u100 100) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 Z2902 104),Z6347,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3773,(R Z7219 u82 82),(R u1 Z411 1)⟩,⟨Z1259,(R (R Z4875 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2342,Z5915,Z2342,Z2342⟩,⟨Z3082,Z6615,Z3082,Z3082⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4052,Z7444,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1468 u30 30),(R Z5071 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2535 113),Z6068,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3238 63),Z6764,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z6929,(R u1 Z89 1)⟩,⟨(R u79 Z752 79),Z4420,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R (R Z5422 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u22 Z2757 22),(R Z6225 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z284,Z3644,Z7097,Z284⟩,⟨(R u22 Z1031 22),Z4708,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5747,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2952 113),(R Z6455 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z3832,(R Z7261 u82 82),Z459⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4933 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2377,Z5967,Z2377,Z2377⟩,⟨Z3115,Z6671,Z3115,Z3115⟩⟩,⟨⟨(R u108 Z611 108),Z4116,Z7488,(R u108 Z611 108)⟩,⟨(R u94 Z1530 94),(R Z5152 u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2551 49),Z6098,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3260 127),Z6790,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R Z6974 u28 28),(R u65 Z130 65)⟩,⟨(R u79 Z787 79),Z4470,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5542 u38 38) u100 100) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6264,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3686,Z7139,(R u79 Z331 79)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R Z4759 u38 38) u102 102),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u108 Z2224 108),(R Z5783 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2992,Z6536,Z2992,Z2992⟩⟩,⟨⟨Z497,Z3874,(R Z7290 u82 82),Z497⟩,⟨Z1371,(R Z4981 u100 100),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6008,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3164 127),Z6715,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4176,(R Z7650 u28 28),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5212 u84 84) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6124 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R Z6827 u28 28),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z6881,(R u65 Z25 65)⟩,⟨Z712,(R Z4248 u84 84),Z7766,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2671,Z6168,Z2671,Z2671⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3566,Z7031,(R (R Z193 u84 84) u100 100)⟩,⟨Z917,(R Z4573 u100 100),Z917,Z917⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5604,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6312,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z385 88),Z3747,(R Z7189 u82 82),(R u88 Z385 88)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2313,(R (R Z5816 u38 38) u102 102),Z2313,Z2313⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3998,Z7395,(R u79 Z545 79)⟩,⟨Z1433,Z5050,Z1433,Z1433⟩,⟨(R u49 Z2520 49),Z6043,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u94 Z3218 94),(R Z6748 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R Z6905 u28 28) u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z739 15),Z4378,Z7852,(R u15 Z739 15)⟩,⟨Z1786,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2719 49),(R Z6202 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z7052 u82 82),(R u65 Z233 65)⟩,⟨Z969,(R (R Z4616 u38 38) u102 102),Z969,Z969⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5715 u100 100),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2912,Z6411,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),Z3799,(R (R Z7228 u28 28) u82 82),(R u1 Z423 1)⟩,⟨Z1265,Z4907,Z1265,Z1265⟩,⟨Z2347,Z5938,Z2347,Z2347⟩,⟨(R (R Z3096 u28 28) u44 44),Z6623,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z599,Z4068,Z7453,Z599⟩,⟨(R u94 Z1478 94),(R (R Z5106 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2539 113),Z6078,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3248 127),Z6770,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,Z6936,(R u1 Z100 1)⟩,⟨(R u15 Z759 15),(R (R Z4436 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R Z6230 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3654,(R Z7108 u28 28),(R (R Z297 u86 86) u102 102)⟩,⟨Z1064,Z4724,Z1064,Z1064⟩,⟨(R u106 Z2187 106),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2958 113),(R Z6463 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z473,Z3848,(R Z7266 u82 82),Z473⟩,⟨(R u94 Z1320 94),Z4958,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2384,Z5980,Z2384,Z2384⟩,⟨Z3124,Z6695,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4134,Z7588,(R u15 Z622 15)⟩,⟨(R u94 Z1538 94),(R (R Z5157 u38 38) u102 102),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2572 113),(R Z6103 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),Z6808,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z150,Z3512,(R Z6980 u28 28),Z150⟩,⟨(R u79 Z793 79),Z4498,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1989,(R (R Z5553 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6279,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3701,Z7150,(R u79 Z341 79)⟩,⟨(R Z1151 u24 24),(R (R Z4774 u84 84) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5791 u38 38) u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3002,Z6546,Z3002,Z3002⟩⟩,⟨⟨(R u106 Z501 106),Z3879,(R Z7295 u28 28),(R u106 Z501 106)⟩,⟨Z1381,Z5007,Z1381,Z1381⟩,⟨Z2470,Z6019,Z2470,Z2470⟩,⟨Z3177,Z6722,Z3177,Z3177⟩⟩,⟨⟨Z678,(R Z4196 u84 84),(R Z7659 u28 28),Z678⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5225 u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6134,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3298 127),Z6846,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z6854,(R u1 Z8 1)⟩,⟨(R Z692 u30 30),(R (R Z4214 u84 84) u100 100),(R Z7682 u28 28),(R Z692 u30 30)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5232 u84 84),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2655,Z6147,Z2655,Z2655⟩⟩,⟨⟨Z160,Z3531,Z7005,Z160⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4520 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R (R Z5558 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),Z6286,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z3719,Z7171,Z353⟩,⟨(R u88 Z1159 88),(R (R Z4817 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2278 108),(R (R Z5803 u38 38) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u106 Z3007 106),Z6558,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z512,Z3884,Z7331,Z512⟩,⟨Z1389,(R Z5017 u100 100),Z1389,Z1389⟩,⟨(R (R Z2479 u40 40) u44 44),Z6027,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3194,Z6729,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,Z6886,(R u65 Z30 65)⟩,⟨Z719,(R Z4332 u100 100),Z7794,Z719⟩,⟨Z1712,(R Z5266 u84 84),Z1712,Z1712⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6176 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,Z7036,(R u1 Z206 1)⟩,⟨Z926,(R Z4588 u100 100),Z926,Z926⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5654 u38 38) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u104 Z2891 104),Z6327,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3760,(R Z7198 u82 82),(R u104 Z394 104)⟩,⟨Z1235,(R Z4867 u100 100),Z1235,Z1235⟩,⟨Z2326,Z5869,Z2326,Z2326⟩,⟨(R u127 Z3057 127),Z6594,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z565,(R (R Z4013 u38 38) u102 102),(R Z7425 u28 28),Z565⟩,⟨Z1443,(R Z5060 u84 84),Z1443,Z1443⟩,⟨(R u113 Z2528 113),(R Z6055 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3224,(R Z6755 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R Z6913 u82 82),(R u65 Z63 65)⟩,⟨(R u79 Z745 79),Z4400,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R Z5299 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6212 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3632,Z7069,Z247⟩,⟨(R Z993 u24 24),Z4676,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u106 Z2168 106),(R (R Z5721 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2929 49),Z6436,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R (R Z7235 u28 28) u82 82),(R u65 Z440 65)⟩,⟨Z1287,Z4917,Z1287,Z1287⟩,⟨Z2364,Z5958,Z2364,Z2364⟩,⟨Z3106,Z6659,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4088 u38 38) u102 102),Z7465,(R u108 Z604 108)⟩,⟨(R u94 Z1483 94),(R (R Z5129 u38 38) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2544 49),Z6088,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),Z6778,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,Z6945,(R u65 Z116 65)⟩,⟨(R u15 Z764 15),Z4452,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R (R Z5480 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6242,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3665,(R Z7117 u28 28),(R u15 Z305 15)⟩,⟨Z1075,(R Z4741 u100 100),Z1075,Z1075⟩,⟨(R Z2211 u44 44),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2978,(R Z6484 u28 28),Z2978,Z2978⟩⟩,⟨⟨(R Z484 u42 42),Z3860,(R Z7279 u82 82),(R Z484 u42 42)⟩,⟨Z1330,Z4968,Z1330,Z1330⟩,⟨(R Z2398 u102 102),Z5992,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3139 63),Z6704,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4144,Z7621,(R u79 Z646 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5163 u38 38) u102 102),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2595 49),Z6110,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),Z6817,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z6862,(R u1 Z18 1)⟩,⟨(R u94 Z703 94),(R Z4224 u84 84),(R Z7686 u28 28),(R u94 Z703 94)⟩,⟨(R u94 Z1645 94),(R Z5241 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2662,Z6159,Z2662,Z2662⟩⟩,⟨⟨Z165,Z3540,Z7012,Z165⟩,⟨(R u113 (R u65 Z857 65) 113),Z4539,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2010 104),Z5578,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2855,Z6291,Z2855,Z2855⟩⟩,⟨⟨(R Z375 u40 40),Z3733,(R (R Z7176 u28 28) u82 82),(R Z375 u40 40)⟩,⟨Z1174,Z4838,Z1174,Z1174⟩,⟨(R u108 Z2287 108),(R (R Z5809 u38 38) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3013,Z6563,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z519 15),Z3922,(R Z7340 u28 28),(R u15 Z519 15)⟩,⟨Z1421,(R (R Z5024 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3203 u30 30),Z6735,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3392,Z6895,Z35⟩,⟨(R u15 Z730 15),Z4356,Z7815,(R u15 Z730 15)⟩,⟨(R Z1736 u42 42),(R (R Z5273 u84 84) u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2700,(R (R Z6188 u28 28) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3593,(R Z7043 u82 82),(R u1 Z213 1)⟩,⟨Z941,(R (R Z4601 u38 38) u102 102),Z941,Z941⟩,⟨(R Z2105 u42 42),(R (R Z5676 u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u88 Z2898 88),Z6343,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3764,(R (R Z7215 u28 28) u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1248,(R (R Z4872 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2339,(R Z5887 u82 82),Z2339,Z2339⟩,⟨Z3068,Z6600,Z3068,Z3068⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4036,(R Z7431 u28 28),(R (R Z588 u28 28) u44 44)⟩,⟨Z1447,(R Z5067 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6064,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),(R Z6761 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z6917,(R u65 Z70 65)⟩,⟨(R u79 Z749 79),Z4407,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R Z5309 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6222 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3639,Z7080,(R u22 Z261 22)⟩,⟨(R u22 Z1025 22),Z4692,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5728,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2943 113),Z6446,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,(R Z7254 u82 82),(R u65 Z449 65)⟩,⟨Z1298,(R (R Z4927 u84 84) u100 100),Z1298,Z1298⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5963 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3112,Z6667,Z3112,Z3112⟩⟩,⟨⟨Z608,Z4104,Z7484,Z608⟩,⟨Z1499,Z5146,Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6094,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),Z6784,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,Z6970,(R u65 Z127 65)⟩,⟨(R u15 Z768 15),Z4462,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,(R (R Z5533 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2806,Z6255,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3680,Z7133,(R u15 Z318 15)⟩,⟨(R u22 Z1095 22),Z4750,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2218 108),(R Z5779 u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2989 u42 42),(R Z6492 u28 28),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z491,Z3864,(R Z7287 u82 82),Z491⟩,⟨(R Z1366 u28 28),Z4975,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5999,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),Z6711,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4168,(R Z7643 u28 28),(R u79 Z657 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5178,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2610 49),Z6119,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),(R Z6823 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z6878,(R u65 Z22 65)⟩,⟨Z708,(R Z4239 u84 84),Z7739,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2667,Z6163,Z2667,Z2667⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3560,Z7024,(R (R Z190 u84 84) u100 100)⟩,⟨(R u22 Z881 22),(R Z4560 u100 100),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u104 Z2065 104),Z5594,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),(R Z6304 u28 28),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3742,(R Z7185 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),Z4854,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2302,(R (R Z5813 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u63 Z3024 63),Z6568,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),Z3992,Z7367,(R u79 Z539 79)⟩,⟨Z1427,(R (R Z5028 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2516 49),Z6038,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u94 Z3213 94),Z6745,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,(R Z6901 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z735 15),Z4372,Z7842,(R u15 Z735 15)⟩,⟨Z1765,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R Z6198 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z7049 u82 82),(R u65 Z226 65)⟩,⟨(R Z965 u84 84),(R (R Z4607 u38 38) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2113 106),(R Z5712 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u88 Z2903 88),Z6348,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R Z7224 u82 82),(R u1 Z414 1)⟩,⟨Z1260,Z4890,Z1260,Z1260⟩,⟨Z2343,Z5918,Z2343,Z2343⟩,⟨(R Z3092 u44 44),Z6616,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z593,(R Z4054 u84 84),Z7445,Z593⟩,⟨(R Z1469 u30 30),(R (R Z5093 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2536 113),Z6070,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),Z6766,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,Z6930,(R u1 Z90 1)⟩,⟨(R u79 Z753 79),Z4422,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,(R (R Z5445 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u22 Z2762 22),(R Z6226 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3645,Z7098,(R Z294 u86 86)⟩,⟨(R u22 Z1032 22),Z4712,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5749,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u113 Z2953 113),(R Z6456 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z460,Z3842,(R Z7262 u82 82),Z460⟩,⟨(R u94 Z1315 94),(R Z4934 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2378,Z5968,Z2378,Z2378⟩,⟨(R u108 Z3116 108),Z6672,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z612,Z4120,(R Z7575 u28 28),Z612⟩,⟨(R u94 Z1532 94),(R Z5153 u100 100),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2568 113),Z6099,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3261 127),Z6791,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R Z6976 u28 28),Z139⟩,⟨(R u79 Z789 79),(R Z4476 u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1922 u102 102),(R Z5547 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2821 63),Z6270,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3688,Z7142,(R u79 Z334 79)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4764,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u108 Z2225 108),(R Z5784 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z2994 106),Z6538,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z498 106),Z3875,(R Z7291 u82 82),(R u106 Z498 106)⟩,⟨Z1375,(R (R Z4982 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6015,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3165 127),Z6716,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,Z4180,(R Z7656 u28 28),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6130,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),(R Z6828 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z6882,(R u65 Z26 65)⟩,⟨(R u94 Z713 94),(R Z4252 u84 84),Z7767,(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R Z6170 u82 82),Z2678,Z2678⟩⟩,⟨⟨Z194,Z3572,Z7032,Z194⟩,⟨Z922,(R Z4576 u100 100),Z922,Z922⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6316,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3749,(R (R Z7190 u28 28) u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4862 u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2314,Z5824,Z2314,Z2314⟩,⟨(R u127 Z3049 127),Z6587,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4000,(R Z7411 u28 28),(R u79 Z550 79)⟩,⟨Z1436,Z5052,Z1436,Z1436⟩,⟨(R u49 Z2524 49),Z6044,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3219 94),(R Z6749 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R Z6907 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z741 15),(R Z4384 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1787,Z1787⟩,⟨(R u113 Z2727 113),(R Z6203 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,Z7053,(R u65 Z237 65)⟩,⟨Z973,(R (R Z4620 u38 38) u102 102),Z973,Z973⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5716 u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u49 Z2920 49),Z6412,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3800,(R (R Z7229 u28 28) u82 82),(R u1 Z424 1)⟩,⟨Z1282,Z4910,Z1282,Z1282⟩,⟨Z2348,Z5942,Z2348,Z2348⟩,⟨(R (R Z3097 u28 28) u44 44),Z6624,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u108 Z600 108),Z4072,Z7458,(R u108 Z600 108)⟩,⟨(R u94 Z1479 94),Z5109,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2540 113),Z6079,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),Z6773,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,Z6937,(R u1 Z102 1)⟩,⟨(R u15 Z760 15),Z4438,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,(R Z5469 u100 100),Z1885,Z1885⟩,⟨Z2781,(R Z6231 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3656,(R Z7109 u28 28),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z4732,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2189,Z2189⟩,⟨Z2961,(R Z6472 u28 28),Z2961,Z2961⟩⟩,⟨⟨Z480,Z3849,(R Z7268 u82 82),Z480⟩,⟨(R u94 Z1321 94),Z4960,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u106 Z2386 106),(R Z5983 u28 28),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3127 63),Z6696,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4136,Z7594,(R u15 Z632 15)⟩,⟨(R u94 Z1539 94),(R (R Z5159 u38 38) u102 102),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2573 113),(R Z6104 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),Z6809,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z155,Z3514,(R Z6981 u28 28),Z155⟩,⟨(R u79 Z794 79),Z4500,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1990,(R (R Z5554 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u127 Z2837 127),Z6280,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3703,Z7161,(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5792 u38 38) u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3003 106),Z6547,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z502,Z3880,Z7299,Z502⟩,⟨Z1382,Z5008,Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),Z6020,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3182,Z6723,Z3182,Z3182⟩⟩,⟨⟨Z680,(R Z4198 u84 84),(R Z7666 u28 28),Z680⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5226 u38 38) u84 84) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3299 127),Z6847,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z6855,(R u1 Z9 1)⟩,⟨(R Z694 u30 30),(R (R Z4216 u84 84) u100 100),(R Z7683 u28 28),(R Z694 u30 30)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5236 u84 84),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2656,Z6148,Z2656,Z2656⟩⟩,⟨⟨Z161,Z3536,Z7006,Z161⟩,⟨(R u49 (R u1 Z831 1) 49),Z4522,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),Z5562,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),Z6287,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z354,Z3721,Z7172,Z354⟩,⟨(R u88 Z1161 88),Z4822,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5806 u38 38) u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u106 Z3008 106),Z6559,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z513 15),Z3885,(R Z7333 u28 28),(R u15 Z513 15)⟩,⟨Z1390,(R Z5019 u100 100),Z1390,Z1390⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6028,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R Z3199 u30 30),Z6730,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R Z6889 u28 28),(R u65 Z31 65)⟩,⟨(R u15 Z726 15),(R (R Z4334 u38 38) u102 102),Z7795,(R u15 Z726 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R (R Z5268 u38 38) u84 84) u100 100) u102 102),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6182 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3579,(R Z7037 u82 82),(R u1 Z207 1)⟩,⟨Z927,(R (R Z4590 u38 38) u102 102),Z927,Z927⟩,⟨Z2083,Z5659,Z2083,Z2083⟩,⟨(R u88 Z2892 88),Z6336,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3761,(R Z7199 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1236,(R (R Z4868 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2329,Z5879,Z2329,Z2329⟩,⟨(R u127 Z3061 127),Z6595,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R (R Z4014 u38 38) u102 102),(R Z7426 u28 28),Z567⟩,⟨(R Z1444 u84 84),(R Z5062 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2529 113),(R Z6056 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),(R Z6756 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R Z6914 u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z746 79),Z4404,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),(R Z5300 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6218 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3633,(R Z7070 u28 28),(R u22 Z250 22)⟩,⟨(R (R Z995 u24 24) u28 28),Z4680,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u106 Z2169 106),(R (R Z5722 u38 38) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2930 49),Z6440,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R (R Z7236 u28 28) u82 82),(R u65 Z441 65)⟩,⟨Z1288,Z4920,Z1288,Z1288⟩,⟨(R (R Z2369 u38 38) u42 42),Z5959,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u108 Z3107 108),Z6660,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z605,Z4092,Z7466,Z605⟩,⟨Z1490,(R Z5138 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z6090,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),Z6780,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R Z6959 u28 28),(R u65 Z117 65)⟩,⟨(R u15 Z765 15),Z4456,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),Z5509,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6244,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3666,Z7128,(R u15 Z308 15)⟩,⟨(R u22 Z1082 22),(R (R Z4742 u38 38) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2212 u44 44),(R (R (R Z5760 u38 38) u100 100) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2980,(R Z6487 u28 28),Z2980,Z2980⟩⟩,⟨⟨(R Z485 u42 42),Z3861,(R Z7280 u82 82),(R Z485 u42 42)⟩,⟨(R Z1338 u82 82),(R Z4969 u100 100),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨(R u63 Z3140 63),Z6707,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4152 u100 100),Z7627,(R u79 Z647 79)⟩,⟨(R u94 Z1549 94),(R (R Z5164 u38 38) u102 102),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2596 49),Z6111,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),(R Z6819 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,Z6871,(R u65 Z19 65)⟩,⟨(R u94 Z705 94),(R Z4231 u84 84),(R Z7687 u28 28),(R u94 Z705 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5243 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2664,Z6160,Z2664,Z2664⟩⟩,⟨⟨Z167,Z3542,Z7013,Z167⟩,⟨(R u22 Z875 22),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u104 Z2013 104),Z5581,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2859,Z6292,Z2859,Z2859⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3737,(R Z7178 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,(R Z4839 u100 100),Z1181,Z1181⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5810 u38 38) u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3018,Z6564,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),Z3970,(R Z7341 u28 28),(R u15 Z524 15)⟩,⟨Z1423,(R (R Z5025 u38 38) u102 102),Z1423,Z1423⟩,⟨(R u49 Z2511 49),(R Z6034 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3208,(R Z6736 u28 28),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,Z6897,(R u1 Z36 1)⟩,⟨(R u15 Z731 15),Z4360,Z7817,(R u15 Z731 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5274 u84 84) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R Z6194 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z218,Z3594,(R Z7044 u82 82),Z218⟩,⟨Z960,(R (R Z4604 u38 38) u102 102),Z960,Z960⟩,⟨(R Z2107 u42 42),(R (R Z5677 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2900 88),Z6344,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z406,Z3765,(R Z7217 u82 82),Z406⟩,⟨Z1251,(R (R Z4873 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2340,Z5890,Z2340,Z2340⟩,⟨Z3071,Z6607,Z3071,Z3071⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4040,(R Z7432 u28 28),(R (R Z589 u28 28) u44 44)⟩,⟨Z1465,(R Z5069 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6066,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3236 63),(R Z6762 u82 82),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3452,Z6919,(R Z87 u82 82)⟩,⟨(R u79 Z750 79),Z4408,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R Z5310 u84 84),Z1821,Z1821⟩,⟨Z2750,(R Z6223 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R Z269 u38 38),Z3641,Z7081,(R Z269 u38 38)⟩,⟨(R u22 Z1026 22),Z4696,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5741,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2946 113),Z6448,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R Z7255 u82 82),(R u65 Z450 65)⟩,⟨Z1308,(R (R (R Z4928 u38 38) u84 84) u102 102),Z1308,Z1308⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5964 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u108 Z3113 108),Z6668,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4108,Z7485,(R u108 Z609 108)⟩,⟨(R u94 Z1527 94),Z5147,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2549 49),Z6095,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),Z6785,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R Z6972 u28 28),(R u65 Z128 65)⟩,⟨(R u79 Z785 79),Z4466,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1918 u102 102),Z5538,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6256,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3683,Z7134,(R u15 Z320 15)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4757,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u108 Z2219 108),(R Z5781 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2990 u42 42),Z6534,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z3866,(R Z7288 u82 82),(R u106 Z492 106)⟩,⟨Z1369,Z4976,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6000,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),Z6713,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4169,(R Z7648 u28 28),(R u79 Z658 79)⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z6120,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R Z6825 u28 28),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z6879,(R u65 Z23 65)⟩,⟨(R u94 Z709 94),(R Z4240 u84 84),Z7740,(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,Z6164,Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3561,Z7025,(R (R Z191 u84 84) u100 100)⟩,⟨(R u22 Z882 22),(R Z4568 u100 100),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u104 Z2066 104),(R (R Z5599 u38 38) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6310,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3745,(R Z7186 u82 82),(R u88 Z382 88)⟩,⟨(R u88 Z1228 88),Z4855,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2303,(R (R Z5814 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u63 Z3025 63),Z6572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),Z3994,Z7392,(R u79 Z543 79)⟩,⟨Z1430,Z5031,Z1430,Z1430⟩,⟨(R u49 Z2517 49),Z6040,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3214,Z6746,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,(R Z6902 u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z736 15),Z4374,Z7849,(R u15 Z736 15)⟩,⟨Z1770,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2713 49),(R Z6199 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R Z7050 u82 82),(R u65 Z227 65)⟩,⟨(R Z966 u84 84),(R (R Z4608 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2115 106),(R Z5713 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6404 u28 28),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3793,(R Z7225 u82 82),(R u1 Z415 1)⟩,⟨Z1261,Z4894,Z1261,Z1261⟩,⟨Z2344,Z5922,Z2344,Z2344⟩,⟨(R (R Z3094 u28 28) u44 44),Z6619,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z594,(R Z4056 u84 84),Z7450,Z594⟩,⟨(R Z1470 u30 30),Z5103,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2537 113),Z6071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),(R Z6767 u28 28),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z6931,(R u1 Z91 1)⟩,⟨(R u79 Z754 79),Z4426,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5455 u38 38) u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u22 Z2768 22),(R Z6227 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3647,Z7104,(R Z295 u102 102)⟩,⟨Z1039,Z4716,Z1039,Z1039⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5750,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2955 113),(R Z6459 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z470,Z3843,(R Z7263 u82 82),Z470⟩,⟨Z1317,(R Z4956 u100 100),Z1317,Z1317⟩,⟨(R u106 Z2380 106),Z5970,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u108 Z3117 108),Z6691,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z618,(R Z4124 u84 84),(R Z7576 u28 28),Z618⟩,⟨(R u94 Z1533 94),(R Z5154 u100 100),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2569 113),Z6100,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3262 127),Z6792,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z141,Z3508,(R Z6978 u28 28),Z141⟩,⟨(R u79 Z790 79),(R (R Z4480 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1923,(R Z5548 u100 100),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6271,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3697,Z7143,(R u79 Z335 79)⟩,⟨Z1129,(R Z4770 u84 84),Z1129,Z1129⟩,⟨Z2235,(R Z5788 u100 100),Z2235,Z2235⟩,⟨Z2995,Z6539,Z2995,Z2995⟩⟩,⟨⟨Z499,Z3876,(R Z7292 u82 82),Z499⟩,⟨Z1376,(R (R Z4993 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6016,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6719 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4184,(R Z7657 u28 28),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6131,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),Z6844,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,Z6883,(R u65 Z27 65)⟩,⟨(R u94 Z714 94),Z4316,Z7768,(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5262 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,(R Z6171 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z199 1),Z3574,Z7033,(R u1 Z199 1)⟩,⟨Z923,(R Z4580 u100 100),Z923,Z923⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5611 u100 100),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2886,Z6317,Z2886,Z2886⟩⟩,⟨⟨(R u88 Z391 88),Z3756,(R Z7192 u82 82),(R u88 Z391 88)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4863 u100 100),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2318,Z5828,Z2318,Z2318⟩,⟨(R u127 Z3050 127),Z6588,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4002,Z7415,(R u79 Z555 79)⟩,⟨Z1439,Z5053,Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6050,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3221 94),(R Z6751 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3420,(R Z6908 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z742 79),(R (R Z4388 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2731 113),(R Z6204 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3618,(R Z7056 u28 28),(R u65 Z238 65)⟩,⟨Z974,Z4634,Z974,Z974⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5717 u38 38) u102 102),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,(R (R Z7230 u28 28) u82 82),(R u1 Z426 1)⟩,⟨Z1283,(R Z4911 u100 100),Z1283,Z1283⟩,⟨Z2351,Z5954,Z2351,Z2351⟩,⟨(R u108 Z3100 108),Z6626,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4074,Z7459,(R u108 Z601 108)⟩,⟨(R u94 Z1480 94),Z5111,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2541,Z6080,Z2541,Z2541⟩,⟨(R u127 Z3250 127),Z6775,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,Z6938,(R u1 Z103 1)⟩,⟨(R u15 Z761 15),Z4440,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,(R (R Z5475 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2790,(R Z6232 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3658,(R Z7114 u28 28),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),Z4733,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2203,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2203,Z2203⟩,⟨Z2965,(R Z6480 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R Z481 u42 42),Z3854,(R Z7269 u82 82),(R Z481 u42 42)⟩,⟨Z1324,Z4963,Z1324,Z1324⟩,⟨(R u106 Z2387 106),(R Z5984 u28 28),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3128 63),Z6700,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4138,Z7596,(R u15 Z633 15)⟩,⟨(R u94 Z1542 94),(R (R Z5160 u38 38) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2575 113),Z6106,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3267 63),Z6812,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z157,Z3515,Z6992,Z157⟩,⟨Z810,Z4512,Z810,Z810⟩,⟨Z1993,(R (R Z5555 u38 38) u102 102),Z1993,Z1993⟩,⟨(R u127 Z2840 127),Z6282,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3704,Z7167,(R u79 Z344 79)⟩,⟨(R Z1154 u24 24),(R Z4780 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5794 u38 38) u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3004,Z6548,Z3004,Z3004⟩⟩,⟨⟨(R u106 Z503 106),Z3881,Z7304,(R u106 Z503 106)⟩,⟨Z1383,(R (R (R Z5012 u38 38) u100 100) u102 102),Z1383,Z1383⟩,⟨(R (R Z2476 u40 40) u44 44),Z6022,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3183,Z6725,Z3183,Z3183⟩⟩,⟨⟨Z682,(R Z4200 u84 84),(R Z7675 u28 28),Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5227 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3300 127),Z6848,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34306 ok34306)
