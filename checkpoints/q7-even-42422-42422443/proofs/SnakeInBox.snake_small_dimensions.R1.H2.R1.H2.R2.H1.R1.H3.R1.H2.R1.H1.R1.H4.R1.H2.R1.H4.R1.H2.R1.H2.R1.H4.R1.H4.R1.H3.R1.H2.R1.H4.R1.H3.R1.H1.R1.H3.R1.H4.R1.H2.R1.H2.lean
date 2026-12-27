import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s17275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043744299713359953998) (lf 90117) (lf 90117)) (lf 67623924949035) (lf 16175194345) (lf 113260637044764)) (node (node (lf 5570453523) (lf 1098969577671262246) (lf 5570453523) (lf 5570453523)) (lf 113813212455051) (lf 8389615707) (lf 1080969474624847936)) (node (node (lf 319523) (lf 6567806593440074252326) (lf 319523) (lf 319523)) (lf 68725987057755) (lf 8658034753) (lf 1080976070419546128)) (node (node (lf 1974465) (lf 111063291478076) (lf 1974465) (lf 1974465)) (lf 16040911047) (lf 3227973) (lf 1117024657037197352))) (node (node (node (lf 11208351879) (lf 9298276029010826690656) (lf 11208351879) (lf 11208351879)) (lf 35738222026805) (lf 68727597867061) (lf 131952334995496)) (node (node (lf 1269787) (lf 1900680) (lf 1269787) (lf 1269787)) (lf 12322920488879339945998) (lf 68727329366077) (lf 1008923977362178134)) (node (node (lf 56628540203047) (lf 8117396146029278461990) (lf 56628540203047) (lf 56628540203047)) (lf 794719) (lf 3187075) (lf 9298275985030361579536)) (node (lf 64325255864371) (lf 7315742763) (lf 3162467) (lf 136353133035572))) (node (node (node (lf 13624369291) (lf 990896933999181884) (lf 13624369291) (lf 13624369291)) (lf 516155) (lf 7986667575) (lf 102265520603188)) (node (node (lf 10478164998020239958028) (lf 101164465455116) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 794641) (lf 139104664395965) (lf 1008885487810871312)) (node (node (lf 10994736881380117200906) (lf 6936804527508742930474) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 876647) (lf 3178789) (lf 1008911876090232860)) (node (lf 93696104730989123407855638) (lf 1639378441600868452) (lf 3506553) (lf 8043744286519220420662))) (node (node (node (lf 9731956871) (lf 747674513084563468) (lf 9731956871) (lf 9731956871)) (lf 9445602264933595545760) (lf 1693423836756607032) (lf 1116992774085738550)) (node (node (lf 1564823) (lf 9002812838871671652388) (lf 1564823) (lf 1564823)) (lf 1108007568553853078) (lf 2105591) (lf 1116971880478572560)) (node (node (lf 1062952877562298508) (lf 134152364916786) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 7852630117) (lf 3359031) (lf 13690634280)) (node (lf 66524279136309) (lf 7584210991) (lf 819744752043212816) (lf 9150593972437638709312)))) (node (node (node (node (lf 1335431) (lf 9298167932724164952142) (lf 1335431) (lf 1335431)) (lf 103916399648939) (lf 7852679219) (lf 131952334995484)) (node (node (lf 1499287) (lf 990889783683940402) (lf 1499287) (lf 1499287)) (lf 8634004080183119200394) (lf 16980599027) (lf 117661435715670)) (node (node (lf 1368227) (lf 8117333095634495160358) (lf 1368227) (lf 1368227)) (lf 15101305051) (lf 17249050873) (lf 9150512881256066826256)) (node (node (lf 32439284441139) (lf 1044956072446230588) (lf 32439284441139) (lf 32439284441139)) (lf 15503777959) (lf 3293515) (lf 864791188308672564))) (node (node (node (lf 13356032135) (lf 15570821256) (lf 13356032135) (lf 13356032135)) (lf 68723570860085) (lf 16712114419) (lf 819750800632234030)) (node (node (lf 6107144219) (lf 134155988959348) (lf 6107144219) (lf 6107144219)) (lf 1071978770998051014) (lf 114852675792889672121417788) (lf 1080983768276009050)) (node (node (lf 127005875364007) (lf 8117414160427787976742) (lf 127005875364007) (lf 127005875364007)) (lf 1843423) (lf 3178765) (lf 138546786926620)) (node (lf 33538930286629) (lf 15906726091) (lf 3309933) (lf 1117005965339246644))) (node (node (node (lf 1206973497100812292) (lf 15570878559) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1564859) (lf 16712130743) (lf 123156241842228)) (node (node (lf 221199) (lf 6567788577942053109796) (lf 221199) (lf 221199)) (lf 16309215443) (lf 9445872513899808129212) (lf 112159850037264)) (node (node (lf 1400997) (lf 8117414162626811232298) (lf 1400997) (lf 1400997)) (lf 1990885) (lf 3162407) (lf 123158993305628)) (node (lf 135802102669491) (lf 139104127639757) (lf 3391869) (lf 9298167919530025418806))) (node (node (node (lf 11745222791) (lf 747687707224096804) (lf 11745222791) (lf 11745222791)) (lf 21744091140) (lf 141303956283625) (lf 927843788759089210)) (node (node (lf 4362346525) (lf 1044936279626022948) (lf 4362346525) (lf 4362346525)) (lf 104576584825608357357895706) (lf 2056431) (lf 9150404794865009737744)) (node (node (lf 61026049810447) (lf 1044938479991488568) (lf 61026049810447) (lf 61026049810447)) (lf 827429) (lf 3359035) (lf 1116992771199516712)) (node (lf 35737953542185) (lf 16175194347) (lf 927831143100301328) (lf 1008919579919646798)))) (node (node (node (node (lf 2483134469) (lf 9298140915524447191126) (lf 2483134469) (lf 2483134469)) (lf 102816351084699) (lf 16443662547) (lf 100066497314856)) (node (node (lf 1237129) (lf 12349145144) (lf 1237129) (lf 1237129)) (lf 121509793849485) (lf 16846315739) (lf 136353133387896)) (node (node (lf 29139809902597) (lf 6936777503711955402790) (lf 29139809902597) (lf 29139809902597)) (lf 16980353243) (lf 17249018097) (lf 8855419019271705673744)) (node (node (lf 63225878470707) (lf 16376463476) (lf 63225878470707) (lf 63225878470707)) (lf 1117024664621465828) (lf 3473755) (lf 1116994970222805044))) (node (node (node (lf 5033271307) (lf 12819152934) (lf 5033271307) (lf 5033271307)) (lf 68723839311901) (lf 16712114405) (lf 927837191689322542)) (node (node (lf 14698373275) (lf 6789149493632830849036) (lf 14698373275) (lf 14698373275)) (lf 8781650092016033906830) (lf 139105067245757) (lf 1135030262339436640)) (node (node (lf 1035927981061849222) (lf 8707773021182350671910) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1843297) (lf 3408145) (lf 123151745187868)) (node (lf 11363716799950966136882) (lf 16846250187) (lf 3457393) (lf 1117015860944044084))) (node (node (node (lf 13758472331) (lf 14765514844) (lf 13758472331) (lf 13758472331)) (lf 11806208975238779568160) (lf 16577781943) (lf 138549404860468)) (node (node (lf 1319063) (lf 91270471270436) (lf 1319063) (lf 1319063)) (lf 1810643) (lf 1056879) (lf 1116971880478474256)) (node (node (lf 11476967565) (lf 101167015591986) (lf 11476967565) (lf 11476967565)) (lf 1990887) (lf 3309867) (lf 1080983764853276700)) (node (lf 7010591510958326464662) (lf 16175177957) (lf 3359103) (lf 1008918479602712640))) (node (node (node (lf 1187857) (lf 990882087102545956) (lf 1187857) (lf 1187857)) (lf 963883583311200390) (lf 9445854497302812360888) (lf 1116994973108994106)) (node (node (lf 6510092321) (lf 8117414159328276348964) (lf 6510092321) (lf 6510092321)) (lf 138003407855819) (lf 1958079) (lf 7600923328666862616592)) (node (node (lf 11745452199) (lf 15570763832) (lf 11745452199) (lf 11745452199)) (lf 16443613413) (lf 3375425) (lf 123158993305640)) (node (lf 12953526455) (lf 16040943823) (lf 1134996725959720976) (lf 1008926176989413466)))) (node (node (node (node (lf 9597689991) (lf 9298167939321234718810) (lf 9597689991) (lf 9597689991)) (lf 9224227824150620029082) (lf 16846315731) (lf 113260637044776)) (node (node (lf 1515681) (lf 127555966402620) (lf 1515681) (lf 1515681)) (lf 1062970472097464460) (lf 16846119099) (lf 1117005968225271886)) (node (node (lf 1368103) (lf 1044932981225308198) (lf 1368103) (lf 1368103)) (lf 139103322218701) (lf 17248952513) (lf 9150593946049359642640)) (node (lf 133053122240674) (lf 136355549880550) (lf 3408225) (lf 1116998268757737524))) (node (node (node (lf 13624254603) (lf 12819300408) (lf 13624254603) (lf 13624254603)) (lf 16980091067) (lf 8121147479) (lf 1080959579020197934)) (node (node (lf 10478164982626875817996) (lf 8117315066942334484492) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 7584096335) (lf 141304224653533) (lf 79168327090192)) (node (node (lf 162731479343142) (lf 1062977066549215270) (lf 162731479343142) (lf 162731479343142)) (lf 1153045214564941984) (lf 3490077) (lf 864793387331960860)) (node (lf 65424633258023) (lf 1941613) (lf 3252619) (lf 918839889314185270))) (node (node (node (lf 3154255887) (lf 15838576735) (lf 3154255887) (lf 3154255887)) (lf 11806492703664705568800) (lf 13872528070710259515448) (lf 927841589735833654)) (node (node (lf 1269903) (lf 6936741473815424745508) (lf 1269903) (lf 1269903)) (lf 135804116164807) (lf 1007711) (lf 112159850135568)) (node (node (lf 1941669) (lf 103366038880306) (lf 1941669) (lf 1941669)) (lf 1925283) (lf 3506479) (lf 1135043453861691420)) (node (lf 9076653868811560468630) (lf 16980484325) (lf 89619861569552) (lf 8265069192104676802624))) (node (node (node (lf 9731956873) (lf 828753600028540966) (lf 9731956873) (lf 9731956873)) (lf 1486246157188972619) (lf 1153058410180968632) (lf 927847087293972544)) (node (node (lf 15100813457) (lf 15570599972) (lf 15100813457) (lf 15100813457)) (lf 9224371956933029675162) (lf 8658067553) (lf 9298023783451228373008)) (node (node (lf 1581231) (lf 1062977067757174840) (lf 1581231) (lf 1581231)) (lf 16040927463) (lf 3506497) (lf 1117005965339246632)) (node (lf 136352328261814) (lf 16040714415) (lf 100066497314844) (lf 1080987069562355808))))) (node (node (node (node (node (lf 155653) (lf 8265123242996786741326) (lf 155653) (lf 155653)) (lf 67623924883483) (lf 16175177961) (lf 117658683621404)) (node (node (lf 1237015) (lf 846770197561311274) (lf 1237015) (lf 1237015)) (lf 129207314800843) (lf 8389615675) (lf 1116998271643877440)) (node (node (lf 352291) (lf 6789167522324991524902) (lf 352291) (lf 352291)) (lf 53332555816989) (lf 8657969249) (lf 1135019265948090384)) (node (node (lf 1974417) (lf 8117477222917199183932) (lf 1974417) (lf 1974417)) (lf 16040911015) (lf 3293509) (lf 1135043453861691432))) (node (node (node (lf 13355835527) (lf 1564767) (lf 13355835527) (lf 13355835527)) (lf 35738222026781) (lf 68727329300533) (lf 136350381572136)) (node (node (lf 1946378259) (lf 15838806124) (lf 1946378259) (lf 1946378259)) (lf 131405532717255) (lf 114852675792889672658419804) (lf 1135024764781297750)) (node (node (lf 56628003266567) (lf 8707691956389057855526) (lf 56628003266567) (lf 56628003266567)) (lf 778331) (lf 3227907) (lf 3489988636)) (node (lf 33538661834789) (lf 7181262891) (lf 3228003) (lf 138552156323892))) (node (node (node (lf 13624500363) (lf 1004423675799896124) (lf 13624500363) (lf 13624500363)) (lf 516151) (lf 16712130803) (lf 105564055535668)) (node (node (lf 270363) (lf 1044936278015410188) (lf 270363) (lf 270363)) (lf 925713) (lf 9445872513900345131228) (lf 1080943082922541072)) (node (node (lf 12550791339) (lf 101166478721066) (lf 12550791339) (lf 12550791339)) (lf 13060808272824844976162) (lf 3227941) (lf 1116998268757737500)) (node (lf 93696104730989123407757334) (lf 139104396091627) (lf 3539321) (lf 8265123229802647207990))) (node (node (node (lf 13892722831) (lf 801717708613107724) (lf 13892722831) (lf 13892722831)) (lf 1630403) (lf 136905775554793) (lf 1135007172595253302)) (node (node (lf 1564815) (lf 6936804524210208047140) (lf 1564815) (lf 1564815)) (lf 9076798001593970114710) (lf 2105583) (lf 1134986279256490000)) (node (node (lf 1433647) (lf 891816092660891704) (lf 1433647) (lf 1433647)) (lf 893029) (lf 3408183) (lf 138546787024936)) (node (lf 35737953558569) (lf 7449960495) (lf 837759150552727568) (lf 9298167925027583557696)))) (node (node (node (node (lf 1597575) (lf 9150666037728258162766) (lf 1597575) (lf 1597575)) (lf 103916399648923) (lf 7718199347) (lf 138549404860444)) (node (node (lf 1761431) (lf 127555295313970) (lf 1761431) (lf 1761431)) (lf 8634058123378647646346) (lf 16980599019) (lf 119860458971226)) (node (node (lf 1400995) (lf 1044928583178731558) (lf 1400995) (lf 1400995)) (lf 123709890977997) (lf 17249050865) (lf 9298086833846011674640)) (node (node (lf 32439150206995) (lf 9003002003250161090620) (lf 32439150206995) (lf 32439150206995)) (lf 9076870068535266164902) (lf 3359055) (lf 1008906378532012084))) (node (node (node (lf 9731907719) (lf 12818939916) (lf 9731907719) (lf 9731907719)) (lf 68723570860061) (lf 16980549875) (lf 837765199141748782)) (node (node (lf 6107389979) (lf 6125057699778824273932) (lf 6107389979) (lf 6107389979)) (lf 999912930287337614) (lf 114852675792886373586534460) (lf 1135026963804553306)) (node (node (lf 819750800901554310) (lf 1044938478783528998) (lf 819750800901554310) (lf 819750800901554310)) (lf 1827035) (lf 3244301) (lf 102258474123292)) (node (lf 64325524332597) (lf 15906726059) (lf 3342701) (lf 1008926169741606964))) (node (node (node (lf 1206980094170578948) (lf 13557555274) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1564855) (lf 16577880279) (lf 131952334995508)) (node (node (lf 188431) (lf 6789149506826970382372) (lf 188431) (lf 188431)) (lf 16309248211) (lf 9335178535360133824700) (lf 927820693310341136)) (node (node (lf 1548459) (lf 1044938479051964458) (lf 1548459) (lf 1548459)) (lf 1876163) (lf 3424553) (lf 131955086458908)) (node (lf 135802102669479) (lf 16980484331) (lf 3416479) (lf 918839889582620730))) (node (node (node (lf 13892706439) (lf 801730902752641060) (lf 13892706439) (lf 13892706439)) (lf 127008023109831) (lf 136905641238713) (lf 981886984287633466)) (node (node (lf 6509830173) (lf 8707691955289546227748) (lf 6509830173) (lf 6509830173)) (lf 121510733439179) (lf 2056383) (lf 8264979093723850162192)) (node (node (lf 11142112669538808283150) (lf 9002857885863061717048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 15906709733) (lf 3391803) (lf 112163071459368)) (node (lf 66524816023605) (lf 16175194343) (lf 1008895936393117712) (lf 1080977173957705806)))) (node (node (node (node (lf 106501) (lf 8855446079352376918102) (lf 106501) (lf 106501)) (lf 138001260109995) (lf 16443662515) (lf 102265520603176)) (node (node (lf 1515671) (lf 127555697967160) (lf 1515671) (lf 1515671)) (lf 129757137707210) (lf 16846315707) (lf 138552156643452)) (node (node (lf 10773348921001831055364) (lf 7453286337776762372134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 139103053766861) (lf 17249018081) (lf 9150566924451595370512)) (node (lf 92487031319405306755432466) (lf 1117024664621465828) (lf 3490139) (lf 1135009369000722484))) (node (node (node (lf 5033517067) (lf 12819185706) (lf 5033517067) (lf 5033517067)) (lf 68723570810909) (lf 16980549861) (lf 963865988708352046)) (node (node (lf 119859250946186) (lf 6936723446222775697420) (lf 119859250946186) (lf 119859250946186)) (lf 794703) (lf 139105067049149) (lf 1117024659922944112)) (node (node (lf 8486322024707295297670) (lf 15570616358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12987084341976450695200) (lf 3490065) (lf 136347495333916)) (node (lf 11363716799950966136868) (lf 16846250155) (lf 3482023) (lf 1135030259721961524))) (node (node (node (lf 13758505101) (lf 1900735) (lf 13758505101) (lf 13758505101)) (lf 11806492703664705601592) (lf 16577650871) (lf 837769597188259894)) (node (node (lf 1319055) (lf 8117315080136474017828) (lf 1319055) (lf 1319055)) (lf 2007251) (lf 1056863) (lf 8264925050528321617936)) (node (node (lf 12684976269) (lf 1044936280565547058) (lf 12684976269) (lf 12684976269)) (lf 1892547) (lf 3359023) (lf 1080987063388209180)) (node (lf 9076653869361651925158) (lf 139104396091597) (lf 3383707) (lf 1080976073640771648))) (node (node (node (lf 2214731789) (lf 127554355789860) (lf 2214731789) (lf 2214731789)) (lf 1035941177349128326) (lf 1153058410315284664) (lf 1135009371618508858)) (node (node (lf 1319057) (lf 1044938478649311268) (lf 1319057) (lf 1319057)) (lf 120410684874907) (lf 9445859000902036996286) (lf 8265006115321614434320)) (node (node (lf 16040452263) (lf 129754720993336) (lf 16040452263) (lf 16040452263)) (lf 15906676901) (lf 3408193) (lf 131955086458920)) (node (lf 136902151184567) (lf 16040943791) (lf 10939072540) (lf 1080983771027472474)))) (node (node (node (node (lf 10134560903) (lf 9298239996915272777818) (lf 10134560903) (lf 10134560903)) (lf 9224227824150619963546) (lf 16846315699) (lf 117658683621416)) (node (node (lf 1515657) (lf 1622152) (lf 1515657) (lf 1515657)) (lf 1062970472097464460) (lf 9298289549712696230074) (lf 1135020366734786638)) (node (node (lf 30239724216359) (lf 8707664934791293583398) (lf 30239724216359) (lf 30239724216359)) (lf 16980353229) (lf 17248821441) (lf 9298167898639304491024)) (node (lf 133053390676130) (lf 136355549880548) (lf 3440993) (lf 1135012667535654964))) (node (node (node (lf 11476787339) (lf 14966784056) (lf 11476787339) (lf 11476787339)) (lf 16980123837) (lf 8121147447) (lf 1116988376039227438)) (node (node (lf 10478164998020239958042) (lf 1044926382410612748) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 6510206993) (lf 141304224522429) (lf 864770297587531792)) (node (node (lf 32438747488267) (lf 1099005863568244774) (lf 32438747488267) (lf 32438747488267)) (lf 1153045214564941984) (lf 3522845) (lf 112162668757020)) (node (lf 65424633258007) (lf 1639371844329750628) (lf 3375481) (lf 8265006136212335362102))) (node (node (node (lf 3154239495) (lf 16376127604) (lf 3154239495) (lf 3154239495)) (lf 12953559225) (lf 13872528070710259515448) (lf 981884785264377910)) (node (node (lf 1564827) (lf 6789203550022498926628) (lf 1564827) (lf 1564827)) (lf 1108007568553951430) (lf 974959) (lf 927820693310439440)) (node (node (lf 1548429) (lf 8117414167024857743410) (lf 1548429) (lf 1548429)) (lf 1990819) (lf 3162419) (lf 1008901980485435432)) (node (lf 1515577) (lf 15906676941) (lf 89619861667856) (lf 8043744292016778559552))) (node (node (node (lf 9731940489) (lf 11141185574) (lf 9731940489) (lf 9731940489)) (lf 1486246156383641610) (lf 2056315) (lf 963875884313002048)) (node (node (lf 15101075617) (lf 134151425392676) (lf 15101075617) (lf 15101075617)) (lf 9224371956933029609626) (lf 8658067521) (lf 927853683088670736)) (node (node (lf 1433745) (lf 1099005864776204344) (lf 1433745) (lf 1433745)) (lf 16577798375) (lf 3522881) (lf 1117012562409111592)) (node (lf 1531963) (lf 1974385) (lf 102265520603164) (lf 1135030265090900064))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 8855446074954330406990) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 94905178124558541550665754) (lf 17248952553) (lf 119857706909724)) (node (node (lf 5838921751) (lf 127554758443050) (lf 5838921751) (lf 5838921751)) (lf 8634058124478226456770) (lf 8255332411) (lf 1135012670153392192)) (node (node (lf 417827) (lf 6936741474914936373286) (lf 417827) (lf 417827)) (lf 68725718605853) (lf 8657969217) (lf 8265069165716397735952)) (node (node (lf 131954281660560) (lf 15570796604) (lf 131954281660560) (lf 131954281660560)) (lf 16577781959) (lf 3342661) (lf 1116988373152989230))) (node (node (node (lf 11208417415) (lf 1114207) (lf 11208417415) (lf 11208417415)) (lf 68723839311931) (lf 13724918087124272316468) (lf 138549404860456)) (node (node (lf 1946378251) (lf 127558113886300) (lf 1946378251) (lf 1946378251)) (lf 113813078204559) (lf 114852675792889672658419772) (lf 1008926174237950042)) (node (node (lf 88859811120682653817520134) (lf 9002839861568947552294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 778327) (lf 3293443) (lf 105557411561500)) (node (lf 64325524299827) (lf 16040960235) (lf 3178861) (lf 1008919572671742004))) (node (node (node (lf 7453250302387237781643) (lf 1622111) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 516143) (lf 16712130791) (lf 13691543604)) (node (node (lf 270351) (lf 9002839847275296391180) (lf 270351) (lf 270351)) (lf 7584096273) (lf 9445872513900345131196) (lf 1134986279256293392)) (node (node (lf 12550758539) (lf 1044936280028676138) (lf 12550758539) (lf 12550758539)) (lf 1892581) (lf 3309861) (lf 1135012667535654940)) (node (lf 101717107957927) (lf 132507057873101) (lf 3187075) (lf 8855446061760190873654))) (node (node (node (lf 11745222795) (lf 127552745177100) (lf 11745222795) (lf 11745222795)) (lf 1663171) (lf 136905775554745) (lf 864793393975787578)) (node (node (lf 8191210140627507527822) (lf 101166076067876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1794139) (lf 2105535) (lf 7084369458605781860368)) (node (node (lf 25841409253391) (lf 103366441533496) (lf 25841409253391) (lf 25841409253391)) (lf 7315693605) (lf 3424567) (lf 864791188308672552)) (node (lf 66524816023607) (lf 7449927727) (lf 864780748316999696) (lf 9298276011418640646208)))) (node (node (node (node (lf 1335435) (lf 8265123247394833252438) (lf 1335435) (lf 1335435)) (lf 138001394393267) (lf 16577896691) (lf 95668450738216)) (node (node (lf 12282159239) (lf 1098976174741028914) (lf 12282159239) (lf 12282159239)) (lf 8634058124478159274122) (lf 16980599003) (lf 123158993854560)) (node (node (lf 1466531) (lf 8707628905994274553894) (lf 1466531) (lf 1466531)) (lf 139103322218715) (lf 17249050849) (lf 8265105194513416765456)) (node (node (lf 63225878454323) (lf 1900742) (lf 63225878454323) (lf 63225878454323)) (lf 136905372803303) (lf 3490127) (lf 864793387331960884))) (node (node (node (lf 9664798854) (lf 12819136548) (lf 9664798854) (lf 9664798854)) (lf 35738221977629) (lf 139104933028069) (lf 864786796906020910)) (node (node (lf 12550627467) (lf 6789140486433576091660) (lf 12550627467) (lf 12550627467)) (lf 1071978770998050958) (lf 139105067245805) (lf 1080987066810892384)) (node (node (lf 1035927981531652258) (lf 8707709970787567370278) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1827031) (lf 3293453) (lf 105557411659804)) (node (lf 64325255864357) (lf 16040943819) (lf 3375473) (lf 1117012562409111604))) (node (node (node (lf 9731940491) (lf 13556768842) (lf 9731940491) (lf 9731940491)) (lf 1564847) (lf 16577880247) (lf 136350381572148)) (node (node (lf 86441664369572614215221262) (lf 6936723459416915230756) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1089990970954113218) (lf 9445872510601273245884) (lf 1008885487810969616)) (node (node (lf 1400973) (lf 9002857878166480322602) (lf 1400973) (lf 1400973)) (lf 1876131) (lf 3162411) (lf 138552156323868)) (node (lf 100617327796375) (lf 15906726093) (lf 3506557) (lf 9298023806540972556346))) (node (node (node (lf 13892968591) (lf 828752500516913188) (lf 13892968591) (lf 13892968591)) (lf 118211393151111) (lf 141303956185273) (lf 1008908582051905594)) (node (node (lf 4362346513) (lf 9002839860469435924516) (lf 4362346513) (lf 4362346513)) (lf 138003542139083) (lf 2023663) (lf 8855274904083629555728)) (node (node (lf 11142328850567594852366) (lf 13289062456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16443580645) (lf 3506491) (lf 1116998268757737512)) (node (lf 66524279119913) (lf 16175194319) (lf 1080953530431176720) (lf 981902380201885782)))) (node (node (node (node (lf 303109) (lf 8855446081551400173658) (lf 303109) (lf 303109)) (lf 7010609527555859234970) (lf 16577880275) (lf 105564055535656)) (node (node (lf 12416376969) (lf 1098979473275912248) (lf 12416376969) (lf 12416376969)) (lf 120960038027404) (lf 16846250203) (lf 1008919577168183374)) (node (node (lf 10773348927598900822020) (lf 97867675353126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15101305037) (lf 17249018049) (lf 9298140877041540218896)) (node (lf 102266796662946) (lf 131957033582820) (lf 3539291) (lf 112163071459380))) (node (node (node (lf 9597722763) (lf 12819251250) (lf 9597722763) (lf 9597722763)) (lf 12953559227) (lf 1135043461982863588) (lf 981880387217866798)) (node (node (lf 51129237069837) (lf 7453232280287582666764) (lf 51129237069837) (lf 51129237069837)) (lf 925775) (lf 141304224719085) (lf 1135039058432458864)) (node (node (lf 31338833174565) (lf 129753513033766) (lf 31338833174565) (lf 31338833174565)) (lf 140752589668572) (lf 3375389) (lf 138546787024924)) (node (lf 1499191) (lf 15772246187) (lf 3539313) (lf 1117024657037197364))) (node (node (node (lf 112159850864778) (lf 1900639) (lf 112159850864778) (lf 112159850864778)) (lf 96718788228421268288241696) (lf 9150697582724241866934) (lf 864791194952532022)) (node (node (lf 1564833) (lf 1044926384021225508) (lf 1564833) (lf 1564833)) (lf 2007261) (lf 1007735) (lf 819734300642934800)) (node (node (lf 1548453) (lf 8707691962986127622194) (lf 1548453) (lf 1548453)) (lf 1892515) (lf 3408175) (lf 1135030259721961500)) (node (lf 9076653869361651925142) (lf 16980517101) (lf 3473791) (lf 1117004870659801152))) (node (node (node (lf 1224996691971784716) (lf 1098968478159634468) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 1035945575395639430) (lf 1121531563521933496) (lf 112163072270400)) (node (node (lf 1581217) (lf 9002857874867945439268) (lf 1581217) (lf 1581217)) (lf 9224371956933029675210) (lf 8658067577) (lf 8855301925681393827856)) (node (node (lf 16040452239) (lf 134152767569976) (lf 16040452239) (lf 16040452239)) (lf 16443547813) (lf 3440961) (lf 136353133035560)) (node (lf 16711622839) (lf 16040911055) (lf 95668450738204) (lf 1117012568046501978)))) (node (node (node (node (lf 11208302727) (lf 9150666047623862812768) (lf 11208302727) (lf 11208302727)) (lf 9224227823600260169882) (lf 16309182643) (lf 119857706909736)) (node (node (lf 12416458889) (lf 15570878600) (lf 12416458889) (lf 12416458889)) (lf 129757137707148) (lf 2072701) (lf 981902377450422358)) (node (node (lf 25841275035655) (lf 9002812839971183280166) (lf 25841275035655) (lf 25841275035655)) (lf 1135030266232520908) (lf 9482761497348356702400) (lf 9150666003643397701648)) (node (lf 33538930286643) (lf 1925227) (lf 3490145) (lf 123158993305652))) (node (node (node (lf 13624270987) (lf 127556168122424) (lf 13624270987) (lf 13624270987)) (lf 138551351550138) (lf 7986896951) (lf 1135002774548742190)) (node (node (lf 85837127663781805736280076) (lf 6936741460621285212172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7583948817) (lf 139104664527069) (lf 112159849938960)) (node (node (lf 58827831894059) (lf 9003074048749571244070) (lf 58827831894059) (lf 58827831894059)) (lf 140752589668512) (lf 3359007) (lf 1135009369000722460)) (node (lf 65424633159703) (lf 1639378441600868458) (lf 3424633) (lf 9150449851752004452406))) (node (node (node (lf 5301985295) (lf 16375513183) (lf 5301985295) (lf 5301985295)) (lf 17248559293) (lf 1693419988264583224) (lf 1008906383028650038)) (node (node (lf 1826971) (lf 6936777502612443775012) (lf 1826971) (lf 1826971)) (lf 999917328870719638) (lf 115457138689183988937637950) (lf 1008885487811067920)) (node (node (lf 1941693) (lf 8707709977384637136946) (lf 1941693) (lf 1941693)) (lf 8929278100447367282850) (lf 3227955) (lf 100059182432296)) (node (lf 35737953558581) (lf 16980484301) (lf 783715955024183312) (lf 8265123235300205346880))) (node (node (node (lf 10805715085) (lf 127554490007590) (lf 10805715085) (lf 10805715085)) (lf 120410416455883) (lf 8389615731) (lf 981890282822516800)) (node (node (lf 1335331) (lf 9003001990056021557284) (lf 1335331) (lf 1335331)) (lf 9224371956382669815962) (lf 8658034801) (lf 981896878617214992)) (node (node (lf 1974447) (lf 9003074058645175894072) (lf 1974447) (lf 1974447)) (lf 15638257863) (lf 3547567) (lf 1080987063388209192)) (node (lf 33539064487979) (lf 1657395039200723052) (lf 105564055535644) (lf 1135039061183922288))))) (node (node (node (node (node (lf 1138823) (lf 9150593980134220103758) (lf 1138823) (lf 1138823)) (lf 94905178124558541550600218) (lf 1153054011731837160) (lf 123156241842204)) (node (node (lf 1237127) (lf 828760197098307634) (lf 1237127) (lf 1237127)) (lf 8043708269824413548682) (lf 8255135803) (lf 113263389204558)) (node (node (lf 1351843) (lf 7453250308979743342630) (lf 1351843) (lf 1351843)) (lf 68725987057693) (lf 8657838145) (lf 8855364976076177129488)) (node (node (lf 1466419) (lf 134153036005436) (lf 1466419) (lf 1466419)) (lf 16577781927) (lf 3162443) (lf 8855446057362144362542))) (node (node (node (lf 13355901063) (lf 1826952) (lf 13355901063) (lf 13355901063)) (lf 33539064504349) (lf 139104933028083) (lf 95668450787374)) (node (node (lf 3959660571) (lf 129757942448236) (lf 3959660571) (lf 3959660571)) (lf 131405532717199) (lf 114852675792889672658288700) (lf 1008926176385433690)) (node (node (lf 100617059360903) (lf 7453331373773036159014) (lf 100617059360903) (lf 100617059360903)) (lf 778319) (lf 3318163) (lf 136347495235612)) (node (lf 64324987412517) (lf 16846266603) (lf 3244397) (lf 1080977167783411764))) (node (node (node (lf 1155085) (lf 1827014) (lf 1155085) (lf 1155085)) (lf 1581247) (lf 16712130775) (lf 119857706909748)) (node (node (lf 778273) (lf 6272640672762163413028) (lf 778273) (lf 778273)) (lf 14698602707) (lf 9445872513900345000124) (lf 783705503087001616)) (node (node (lf 8633913991695749628042) (lf 7453331375972059414570) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1925349) (lf 3326245) (lf 119860458373148)) (node (lf 101717107957911) (lf 16175177963) (lf 3375485) (lf 9150593966940080570422))) (node (node (node (lf 13892706443) (lf 1098955284020101132) (lf 13892706443) (lf 13892706443)) (lf 1728707) (lf 136905775456441) (lf 112162669617210)) (node (node (lf 2214830097) (lf 8117396144929766834212) (lf 2214830097) (lf 2214830097)) (lf 104576584825608357357961242) (lf 2056439) (lf 8264961079325340647440)) (node (node (lf 61026049810471) (lf 8117414170323392626744) (lf 61026049810471) (lf 61026049810471)) (lf 7852564517) (lf 3506487) (lf 112162400288808)) (node (lf 66524279136297) (lf 7449731119) (lf 112161125957648) (lf 981897982155374670)))) (node (node (node (node (lf 106663500660870) (lf 9150566962934502342742) (lf 106663500660870) (lf 106663500660870)) (lf 138001394393243) (lf 16846332147) (lf 10939170856)) (node (node (lf 14429905047) (lf 108864000294968) (lf 14429905047) (lf 14429905047)) (lf 130306960629963) (lf 16980598971) (lf 131955086876784)) (node (node (lf 1351717) (lf 6789203551122010554406) (lf 1351717) (lf 1351717)) (lf 14832853197) (lf 17249050817) (lf 8265123208911926280208)) (node (node (lf 32439284424723) (lf 15839592556) (lf 32439284424723) (lf 32439284424723)) (lf 136905372803301) (lf 3359067) (lf 112162668757044))) (node (node (node (lf 2885787659) (lf 11006631972) (lf 2885787659) (lf 2885787659)) (lf 68723839311925) (lf 16980582645) (lf 112161864310830)) (node (node (lf 14698111115) (lf 6272640659568023879692) (lf 14698111115) (lf 14698111115)) (lf 1071978770998018190) (lf 139105067245789) (lf 1117015863829921888)) (node (node (lf 1035923583015338118) (lf 9002857875967457067046) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1827023) (lf 3326221) (lf 13690634268)) (node (lf 64325524299813) (lf 16040943787) (lf 3408241) (lf 1080987063388209204))) (node (node (node (lf 112709673787531) (lf 14094426194) (lf 112709673787531) (lf 112709673787531)) (lf 1581121) (lf 16577781975) (lf 136352529055796)) (node (node (lf 1319067) (lf 7453232293481722200100) (lf 1319067) (lf 1319067)) (lf 16443482323) (lf 1056887) (lf 1080943082922639376)) (node (node (lf 1941675) (lf 6936804531906789441586) (lf 1941675) (lf 1941675)) (lf 1925351) (lf 3244331) (lf 981902372551442460)) (node (lf 135801968418983) (lf 132507057823949) (lf 3539325) (lf 8855446063959214129210))) (node (node (node (lf 7600842263877932630150) (lf 11006967844) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1035945575865442498) (lf 1153058410315284712) (lf 1080966176089964602)) (node (node (lf 6509830161) (lf 103365099356196) (lf 6509830161) (lf 6509830161)) (lf 121510733373595) (lf 2023615) (lf 918839886764048400)) (node (node (lf 11142328850567594819598) (lf 127556637884472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15638241445) (lf 3350935) (lf 1135012667535654952)) (node (lf 66524816023593) (lf 16175194287) (lf 1116982327450206224) (lf 1008923977966157910)))) (node (node (node (node (lf 1105927) (lf 9150593986731289870426) (lf 1105927) (lf 1105927)) (lf 9224227824150620029098) (lf 16577880243) (lf 13691543592)) (node (node (lf 1319049) (lf 12617580604) (lf 1319049) (lf 1319049)) (lf 129756131049612) (lf 16846250171) (lf 1080977171206242382)) (node (node (lf 15302172834) (lf 8117369124431514189862) (lf 15302172834) (lf 15302172834)) (lf 16980386013) (lf 17248952545) (lf 8855446040869469945872)) (node (lf 1089973376620322978) (lf 136355080093924) (lf 3318163) (lf 1008911876090232884))) (node (node (node (lf 10403029131) (lf 860290895269298232) (lf 10403029131) (lf 10403029131)) (lf 139101174472891) (lf 2023543) (lf 1008901984982138926)) (node (node (lf 10478020867438799962124) (lf 91268860657676) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 647185) (lf 141304224719069) (lf 1135043456478969976)) (node (node (lf 1333096278779019300) (lf 8707854085975643488294) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 123709958095008) (lf 3391773) (lf 1008906378532012060)) (node (lf 30239992635415) (lf 9224444023324234301610) (lf 3342709) (lf 1135043453861691444))) (node (node (node (lf 1171471) (lf 15839256684) (lf 1171471) (lf 1171471)) (lf 11806492703664705601568) (lf 2039929) (lf 112162401181750)) (node (node (lf 1269911) (lf 8707610890496253411364) (lf 1269911) (lf 1269911)) (lf 16376365266) (lf 1007727) (lf 864770297587728400)) (node (node (lf 1351821) (lf 9002839868166017318962) (lf 1351821) (lf 1351821)) (lf 1990891) (lf 3457327) (lf 1135039055815114780)) (node (lf 9076653869361651826838) (lf 16175177933) (lf 3506559) (lf 1135019269169315904))) (node (node (node (lf 9731956877) (lf 765703205245239334) (lf 9731956877) (lf 9731956877)) (lf 1663051) (lf 1153058410315186360) (lf 112163273834560)) (node (node (lf 1843361) (lf 127556637720612) (lf 1843361) (lf 1843361)) (lf 8191345281055680184474) (lf 8658067569) (lf 9150449830861283524624)) (node (node (lf 8781505959233624260750) (lf 9003002001051137835064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1099008067021611172) (lf 3473729) (lf 1008919572671741992)) (node (lf 16711688377) (lf 16040911023) (lf 10939170844) (lf 1135026966556016730)))) (node (node (node (node (lf 13355786375) (lf 9298240000213807661152) (lf 13355786375) (lf 13355786375)) (lf 1548349) (lf 2007157) (lf 123156241842216)) (node (node (lf 101165808402568) (lf 134153707257972) (lf 101165808402568) (lf 101165808402568)) (lf 1695823) (lf 68727329366109) (lf 1008923975214694486)) (node (node (lf 56628003282983) (lf 6936804525309719674918) (lf 56628003282983) (lf 56628003282983)) (lf 1826911) (lf 3162371) (lf 9298239956233342550032)) (node (lf 31339638579237) (lf 7315742795) (lf 3514795) (lf 131955086458932))) (node (node (node (lf 11476885643) (lf 12819333180) (lf 11476885643) (lf 11476885643)) (lf 532543) (lf 7986798647) (lf 100066497314868)) (node (node (lf 10478164998020038606860) (lf 6789203536828359393292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 925793) (lf 139104664527037) (lf 981863889643995152)) (node (node (lf 10994736874783047434250) (lf 6936777505910978658346) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 876645) (lf 3490079) (lf 112163071459356)) (node (lf 93696104730989123407855654) (lf 1639378441399517284) (lf 3449251) (lf 1117004869988712502))) (node (node (node (lf 9731956875) (lf 738667313829806092) (lf 9731956875) (lf 9731956875)) (lf 17248559289) (lf 1693423836756623416) (lf 1080963977066709046)) (node (node (lf 1237135) (lf 97867541135396) (lf 1237135) (lf 1237135)) (lf 1108007568553951382) (lf 2105595) (lf 1080943082922737680)) (node (node (lf 1941645) (lf 9002857882564526833714) (lf 1941645) (lf 1941645)) (lf 1876069) (lf 3424565) (lf 105557411659816)) (node (lf 31339772813353) (lf 9298240007368016167116) (lf 89619861766160) (lf 8855446067257749012544))) (node (node (node (lf 720655664502898824) (lf 1062940780652232742) (lf 720655664502898824) (lf 720655664502898824)) (lf 129206509478091) (lf 8389615723) (lf 1008911880586788928)) (node (node (lf 303139) (lf 1062977066414997540) (lf 303139) (lf 303139)) (lf 1810525) (lf 8658034785) (lf 1008918476381487120)) (node (node (lf 1581201) (lf 127556637917244) (lf 1581201) (lf 1581201)) (lf 15638257831) (lf 3178821) (lf 1117015860944044072)) (node (lf 32439015923739) (lf 132507192107241) (lf 13691543580) (lf 1135043459230433400))))))
set_option maxRecDepth 524288 in
private def p17275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ce1b789bc8037006400d80e48b430dac1c9459f819a16822cbc3ed055d164e1f68406848712041214589883a066a2bec24b13d1032e0f380ca86c30424509433986c2267a194c32906710cae1958a088a4f122c29340338066162212cc24513c908fe11f89c484870c8c4d441c386ce250a0dfc50712e505b611f8258828309140b641038206050209fc103027d064e12181c2824b0404092416f848a05ba0b5c24502d5045612181be81ff03fc08a4105820a064a12ac23f04a9094e11f825284a308fc12842e986460ba22bdc57d0af503362cf80cc8a73167c29c458d8b3e16322b7c59f0b2514ce2cf85328a8f15bc2a3452f8ade14ba002c597000914b62cb852c8b6316cc2d845578b66155a2afc5bf0abd168e2e585c88ad7172c2b5453f8ba614fa292c5d30a49163e2e9858e8b17174c2c545698ba615a22b0c5d30ac114ae2dc852a8a7b171429e451f8b8a147a26ec5d509b916862eb84dc8a7f174426e43438b460d0a29ec5a10685033629f80cc8a4b14f406640058a4a0012291c5230009147e28f8004943b0a74145420584820812103c241040d0b9e19182e685430c9c150433386420cca507c0f1141d28161248a04867b0ca419e49ed848e27b24f8c10913e1275e19689d693eb042c4fa48e58a0e23924eac3a313a9269613289a4932b0d944ca45a78482169a0bbc24d02ed0ac619782b085eb0cac17a428d84ca0a32143c265050d0a16132828485570cbc15542a9865e0aa2157c32f055d074e12581d283af092c0eb41d98496076210ec2490439085e1248216842b092410a4131821204c2096c109025904ce0848132832b04340ca4199821a0662166c267059904ae084812a84eb098c13a42e3865a0b8a170c32d05c10b7e19682de83a3092c0e841d5849607520cbc10d032d066e086819a828f042c0a3427384c609ca137c26304dd09c6131827085130994144428b84ca0a2a16dc32d05b50b7619682dc84c3091c13042fd86560bf217cc32b05f10bde19582f685f70cac17d433786520cda19ac32906690cee194833a942307d45084a1b86ea26f24afc32d12bd265e125899694330db421a4a1786da0e4c1a884348a9716fc2a545658b7e159250ac4990f59045e0968345022d284e0108065025d01a61c3837f08e101960348065001d2846125844901120752507c3210a0e0cca19cc3170671283607482231417029c05d4a09815e017c0724a0786d60e5a29dc57d0a7527de07889f6940b123c10b4a0386fe0e5a500c3eb07d20d724ffc24b011207422dec5bf0b7927f61bf839293f7138427384c293f3142c1ea84c493ef0c8428383331332095a4fac265076a0d724f9c32901ee143419c4219849208624f8c01d026127be1c3838309e5149e285852693db143c13049eb81e6027a4f4c08903ad279e084837f0259279602c816e8437092410d49e38492123c10d49e189ea108425349df87ee0fcc1ae49dd820600bc0a0433d8a2e0cf24edc8ed0a51276627384df08ed275e04582de8b130e8c2c489d493a7004c4e949d5820600cc0a049d386c609a2290c3630742040c01780130a41274606780d7013d273e202840109e527361a7835109351da61c487689397091c28d80fb04c1272628784c8938f0f84122805902d916be2e485cb0b5d271627d8254938723b42a049c1935e142427949bb8a3626ea4dfc46708da13ca2adc5c50ab526f6083811693770ca407d833c937303cc4dbc06300fd070612181c091cb08fc47249b58ae2154e2e985528a6f172c29b49b381ea26c6045809e819710ec06549af891612241ae412f821204ba3b4c1090ed126b6123815d04c126ae1b6846b072526a605482e8934f0f8408d816e855b0cbc03682ac934b00e414549a387620d724ccc5790b3b167c2ce49738486078c472c0f104b1032e121811b07c205bc06581c29183022407a81f1013d169e24380ab0409160e12484970a4f0fa42794377868626641df420986be25c41b7836b06da23944b98975002a082446085a712e21514293858306de0dda23cc48f09e511d623c84e108e926862a68542933f127c1df45a79286169a4ccc5a50b8a16824cac0ff002204524b2c39f0775250e07f81af0229169e0ad89648b0316042a6c5b90b4d0dde47280151329082647283b9002225d407f835f069a0d241bb899f133204544a881af033625940fd8209128600bc1d0852182821534290857f04d1267e1af899d8a8a266e293858304d12666082835f06de0db44728975034e04524cbc453011e07524cac35f04d125de04b809101c9257e229808f05bd1336231846909e50f06194833c877b0994266433f87820cfc1de49578132024c072494f873e0efa266c3b500860a22156c3f90559132e26584df0999238608688e091eb0cbc15645878b8a161a476c5c50a9909ee1cf827a8b1309ec2c4855091cf161c2e285a48b13149c2c445498b8a15222aec55d0a9f16e42a748e3811a003a3dec087001d1da6014813084af08fc12b47658eca07ac0ee81e90ed11d963b287bd03be1db23b2c1e103da1d92470c4130331236e4bb81af11cd044e07f8112833b067447188ed11ea067c4af419d91b606ac0ce81a911c123b60d081ad11b9238e47188db91da06940d788da91db23b40d1895691c7238c4a781a712d5264e15f82b50fd1) (ReplayFast.packedGroup 6 0x2ad655a8ab70ce6088c3054ab7844a08c42fd4ab58cca1a1411585fc827f00bc1d0813e8c9f114c327480586f20dec279470782862a42382c7070e0a0adc16188048e0b1c1c38282b50e2d2ace1d2836b06b91c1e16082bf05661c1a3f4c02301c91bfe55986ff056e1fa2559c2c105661bea558cab105820afc3804ab18dfe0b0c3fc47d9856e1f62557c251136a096206ec0dd01b62ab6521819a955706240d843f187e20d724c1c30b13052aa627488f4954f0104177828a954b138c27484c2954702a454f4aa181d602ea54fc0eb017910e627f8438953b104c21a481b859e11ba3abc07b0059160640d875686730ce42c089d29037206c181881e933303c4283816d1332283a54dc043076a0a3254cc4130335267600a899c94df0f5c203452b87ba29ba291c0490a56148a54bc50504a51106078850709020c041178441152b2954253437386e626f2549c01f04e112ae27c84aa95231264058821a94af13ec2408a5694ff0d8c53f4a33805228ca547c51108ed11e628584789463033c51845d38a26174a546c37d04e52a2e288846f151313b4203434186820eea13dc03104f52a1e24784c4950b001c144455b828a02b410a41058102068c082855b01fd20a6125824703f2026c235882895070da400a80fe8ab7156c2a04a6d81d229b252ec369002a29722e1c57b0b85266e280816c8b53266c2d483be95030d441a4839694ff09a42c083ba94e7060c1ca4a51849206524cec99d02250ce61d08338906320c45288a73105129f60298184800307f400041178212045a53dc34f07bd29e61ab843494ef00bc0244147876a010c0a34a7394e620c253ac32700ba0332099c389005204ca539c24b049a279a535c00700a929761348a5d0b09157653580ba8753007c13a400387520f7a000c0010006040c2ae8104832f104c0cb479384461e4a538c02f009529860fe873587422772396c52b0a851cae396872b044a1cd22dbc37d04e9109624e823c86cf0d9c20484250b6e29762a380fe94b70924125819494a3092c1268a45803a04aa220c22f047d070612084830a7d02161128085088206240ee81c1047e15842b84a4388362982510c4830951277e215843313bd2856284842f08e50186289847280bf017c030800e941300ac00749738a1a296a421c0a709060812420c23913c5202e22881d88f6f144c1e04193888202140c947b5860e02f23d8c2bf0f6110e621c845a8f630acc40547ad87f201b4157428180ce0a023d4c19503391e8607889728e13121c52246e98dd21c6415b88068dd30b04159870887370774374439987320d141cd47998286086a2b3c085088203342b381c08f0b0dc421a4733890212a218cc3190175169e0c485a68c9f023c170464d81160b822eac2c709ce0be22e4c27d09be138c17d856d81b223d218cc5390ad901f606c82fa80ef006c007404f86321e140278a2d0f61013e3d0804f0f6e1e142ea8318809f1e843998a710f3203a4504878504620c1c42088430a0e0c64327864d0b92011c03e8077009e29b405087bd01c9172618c87ad0f520ae42e447ad8e6629c43cc80e9147a15e42b783070f0a290c14a47858f420c6c3d0873314e21e6407487b7147a15e429c823105fe0c3c3d686e1815202ea18cc78506321b8450a87b50a160b0419a87b0942b0b144f987b0938f123451043198f0a1b843d0831905821ec23c2c7b70f421b8453982c10f621e143da87918a2e0cd23c2ca7305821ec43998a710f3203a451e85790a7215bc15e87a90f0a011c3c883050f5a260e13e8337066a033c26f82fa8f2308c40748a43017a29740548a51142a1e423c2c2bd0f5229cc3998785060a1eb413e82948f0b0af43d48a730e6629c43cc80e9147a15c42a985790ade13ec1188a0914860ab44c182990f0a0ee44e38a57090600ca539c2c10f620c543d04a7182fe1b8453881810f6929c616287b10f4227a607d851b13d1174628685d094df0c6c4e44a6d84ae02f4535c5390af129a618d829c94cf143451d4207814e08ac1034a51814202a45284a6589c2139c2644a63877e14bc2d54a61882e13ca52fc0fb065314341944a5d814e088c05e4a3d846228f252dc3190675081e241820694b313ec52bc257095229562d1857294a701ac033800e94a30bec3d64a4f858e275a526c8e303ad292e1e8835c949302240ea4a358a76173a504ca350f62282416086e0948f0bfc4a14a4581560ba2504c1831411290e13b827d04861eb2520c01d025d28fe1bf812e947b13ec12b4a3b86320cd251cc0f7065128de28b89e4946b2824515c5170b71282651587b10f4228243da8a350a3a12ec16285d50dc128d612e8a0894670e2413a4a3181b201fa515c7b51412146c28687b70f42138c10f87330f3227142bc856f062a28bc37082bd0f520cdc0698a2b11e928be18a8a2d81f20cda515c27704fa1eb4514c0a9060a289e24082e8944b0bfc19b4a2386361752510c27d05f5287e1b289a1932a26841df428185020112509c27d055928263da87a1057e0b0c3d886e101f227a618a833a93cb0c5419a49c581d226a62828256933f03e41e049738a0e095a4a1c15d02b60a722ebc36d072d17561ee8053053916d62bd85b48ba703e419d45d181f20ca22e5c01b005917260c187b48b8b0f9c0b745bf81be027a2dcc0f70781)) (q (ReplayFast.packedGroup 6 0x36415282fc859309a41938323064a0c841648a390d4e203440186a50f5620641358b2710ba2b9416f806309c2112c223870f06ba0b0c3f8881507922002593ca3905922bba572c32114720c8c1648325101a0c9c401881904d61a94353826911ea217416f844b102521761918321064a022c406481985ba0b6c06f84ed055d1eae42e8a3906460c8440c8ae5102e10843d54aef86460c84192880d09da275a572ca3906460c841648325166e203251cca3905921fb418a82d68fdb0c9419187ec94730b244eb84e10b71268e593835c90030e5c20347e78a1a28e2164c2c904d20c9c191832515ca1f9c18a8335066e138c289851701a221541c8837d166220023f3c2c915ca268c27185130a2e09a4193832310aa0e441be82af0fcd268e1648ae504ce09a4191831f064a267c1e08aef01aa2cf41f6841511ea0abc3f6868b05b209ac4d184f2967f0fb458484f2967b0c9c19187e695df1bf416187f295cb034c19b83c10a2e0c54572832706460b0c3f380630df92b9619187f285930c9c1918325064220344018aef04da0b24033832106461a9457242c986460c843f8832706460c844018b3d11ea0c944068aef04d61a94133826904fe0b241ae4b3d86460c84192880d0d4a0c9c401826704d22cf2577c32106461a941938803064a2034133826915de0abc59ec2c907e12bbe19083230d4a0c9c4018325101a09a406f8b3105c213b422582a910270d7413f87f08e1b09fc1ae42ab85520aac27680df05c50bde1548aef07da1c34161881280fb0aa415584e900f90bd617a82f709d215b259dc30f0fdd13d627a82a8892b124424a835c96730fb447a494f80c60aba42cc32506421fba426c4ed05460b8a417c1af14b9208e28884068b0f0fb458a436f86122cd213cc5a5129d09a642a836f06be21644128845105e2a3400a8269003e208c1a6834b063e15fc2c38279109a0a94007804112ed21661b58858807300d401c88f484f30c9c191839f04f120061578800966f111c4eb49eb805627aa525c24b089213ca1c4c3c7149500a60148388966b03dc19b4b33871e0e341ae4389871209ca598c44f05c12cbe1a78347072d159e0c48566882b106420a84f2965b103c20684f28597124416545c580ba171241dc23115f120e641d883901c92cae222844306b91b561e586d4965307d42be4b27801a0a2a592c44705c12c8e1188a6c9643144c19a4b1f870a13ca58ec80507212c6e0848176963300240164271804609c258bc0ed04ad2c560168019003e0aba589c26f162309d401188f4961f007c0164b0d89be139c2394b0b81ea08ec4f64b09871e0e344d74b07800e0a2a582c08903b11ede07b87b696070df41ca4b018e821f8c18287dc95db205440f83050ea523fe1b488fe828b13fc0a24add88962b72562c4fd15d91efe289899e88c3112c23040c388a6030a3dcc38915891d9e3b387bf0f721f523dfc1e303de1efa3dcc1e70f7124ce1ff8b0091f323e409a8932866713fc19949938022298a09cc1390a9615d23fcc7f913260acc3f547f993261fe257ac01d16050e0e1c1812c8b6b16d457b47678eea1dac0f287668b6b16d457a487d90e6224c09a887c91ff0d8c47f4b03870604ba580c37915ff0dac1ca4afb84462bea57ec68d057e1a3a3dec7bd013d298e1d0802f14c6012257dc0a714d9121e24382e888bb140422e816c95f302a41818aa095ef14140b64af58a0a0ff24d4c50507fa16d44d44ad581a2037c03f49e180a60a5a403c483014e2b5425447b18f62207415a88068e8b0dc454e459b88c2166a36dc3110985170e15986da88bb170c22e46e58df208cc36b456b8ad6210a114c22704521d120a2c50102891b8e11989e08dab0f641ae452b847614aa186c30d09850e6e1cd86e50ded0e6e1cd81eb03ca1b521cdc39b009d1ae6371822f04621ae2371c6c5045a1b8a385c2b30e151f663ec86f295e7003402a4ad981a2075a27ac4e909da2b6218cc1890631051627a87e2808b05140224af18a020952577c06305552bb627f85010fbd2b0e2808ac28fcb08cc3f24aeb870209ba39ec221045a08bc39e496b845e25aa3acc22d045e1d62574c3ad051100de01b803501c91b2e36682b30d952b9e105819495cb099c0074ae38216043433e8ac70cc92786240830501522782570c379072928d608d887c93c302ec51a89e095bf07540e9808d025d2b7616482de88b713d4075845a85970b2c13e82f495b7042408681d288b708cc183842108b60cca18cc8430456029c18c43f187ea0fc22cdc35d04ce098c16d4599821a099c20e835c899f02240fa89ea88c30b244eb445d88c2133c22e44d581d61aea22dc59b0b3216f42d1845b09aa278256cc2fd01ae0b8a56bc4810152129c56aca3501752b4e21d81c0811f023c0ec4ad189c613b423744ab8b4612aa567c0d703b1030e04781d6818308c411f40bf817e030c06046e58dca078436b4acd804a04c2565c1f707312b2618984c2958f02c410e4ac5805204ba561c2551583170c22f4abf8416066a546c01f151925ae21081eb12d52af600f8272820b102c0824567864a159a557c0ed155d1ed607587b495670de45594aa386062a8a23cc24908f12aee1b1894e94eb091453a49a7848a269a421c22b10852ae618a8336947b03a451e49c78626271a55bc0f71361) (ReplayFast.packedGroup 6 0x10261a38a7887eb13b42718476873f109c216835c83e714540f9433981de021216fc2330f990aae2878a8680070a3c001426d888e0b7a126c14302ed065e0f38788831b142459f418b8946054e2d783fc811f114c0474151800e00b20a4c35106920e4209fc4491651048e053822b017904061f6826d055d036e28a8b3c81ab1cac39e82290e71012e025885702b2012c42b815d107e20b452d883503462972040c1a714b9012e124824b0102216c02581971069012e0808409009620cc1b1801501aa03fc2a1854d0102216c155849d01b620fc0fe815281b70924123823c81ab020442d80e101c6035406d819f105220e2080c04b106620ac0a4882d02a220fc017801307420d8c418824d11da1cd409f8101132a15142a1852d0a9a012416183ba820304040c6818b0a7a048c28f424d8492091c2d284250555054653081a311da15044ca41499056012c4198155107e07f4290404b8096004c00a882b02a220b2025c14b107e093412481471096020442d8363029a20ac02581491059012e018839f034626544d085450a5a012c115815385a604144274081810220cc0a9882b13a616142a38339105a16cc42943398492092c1fa899482a7054c0a8883f105e20b2040c3390102213a19cc339082220aa19cc33905a22142208c4110813055c4164081882220b452d88350812020421889d302ae20aa218c3a106c620c4080857f11da14f40ab882b005e04fc09180130a3d1046124824b14ba0fd60d3819510690f261a483de864713ec054830514d90c7e24789c8861307bc47241f383e60bf6224847685f719dc33a800e85ef13b457a81d685eb042c083816085e30d541a6839285d70d641a683de85c7042c58d42c98c9e1ee406142c78daa1312155c3a1077d0a9e218842906b90a8e4318867034e217a137c3d3080d099e1be826e818f111c52740af815e003a03ec07d104a2154546884480fb01f42708267149e031a134c75305861b02133c0c700fa09a4192832104ce1fba134c30f0b91099e1b780c780fa031c13382650fd9031e190832300fa031c13486a5064a203422b84e10c9a09ac2cd8b2f10a9099618a8b34818f01f4151807d04ca031c271832306421a9c35288170a22205413482c30fe21c3c03183f50e1a23d2151c26504cf138459a82d113ad0996191832506422034289880e818f01f4133851b0a1a144c13282c90826138420f84d90646031c2698325054620443ed880f166a0bfc15582a703b6079452487c085570c8c19282310e9d0a9e2538a5515e10a8e03e82c9082213844eb426784ca0b24208807d09c20c8c192832113ae2032132c2c9082201f427184df04ca09f413382f9019e035c19b832506422b743f7426780fa137c27182c90822099413e830908c22162132c2a9079223d203ec2c90b7201f41328411081a099c15182fd05bd0a8e1648411063e2bbc225426785920994208807d063e112c151881884cb09a403e82ab04ca0a9c2dc831f06420b1c187868c84cb099c132826309e90b1e1f882f7147212541ae828311ea038c17884f285570a9c03e85b905920c8c18f83210d4e1a94167881904d6215413483f106ba0aac2238b2e85570b7c06f80e111ea0ec427942a780fa16e41648323063e0c8415386a70d4a0aac163826b0546112c1348812858f01f416482c708222062163c5b900fa0a9c1918321058e0aac35286a707e20abc06f87f104fe2172163c2c906da2122155c5b906420c8c15386a50d4e01f416482e3058e0aac154841107e10b1e03e84610b720a9c171832106461a9435383f1058d0b8e164832306420dc414987f0858f0c8415385b9064601f413582c70d4a1a9c164831f11ea038c03184f30e1e111c16187f1102a2cc41ae83c5165e164a163c5b906420c8c15386a50d4e01f416484e9081e23d4154806304d61c3c16187f1102a2cc41ae83a705250a9e03e82a7058e0bd2153c07d0b7209f417580d9054e175417142eb84fa0a0c03e85b905920c841fa82eb081e1a3413282c905f60d72175c07d05920b1c17c80d7109a0bac17dc36d10a90bae175807d967616e419083250d3e1a84191880d059201f440182cb04fa0a4c1b883f10ada0bea401c5b910b11eae1b883de80fb0c8c1908325101a200c1918321064a20343d5807c85f712541ae828305f52d0e13e8b4187ae0a4a59dc5b9064a0c841918b3b10190866058849904312cf60fb80f504c12cc61b8836d080d0bc627382d907910b8e03180e301be0c7c27982e304c609ac16483210d1a12541b8836d080e2ac2171c2e305e20aa21fac3f504d60aba4d2c29113492c9e14789a288972cb42088b3085d70abc13588f5050609f413282c9063e0c841758b2706ba112c598c40d01c20b7a593c321164e28ac34642eb84ca1044175835d066a1a32593c68d0d1e267c16185e68897125427988f508960a0c1ae42f786a20d541358a3885930bdc1b782c895cb0c2419a4aa983ee061217bc84505ee1eae1be885485ef0bdc55e882485ef0b243d582c705ed28e61f882a9055e0a0c06f885d96620d72400c3ed15c10bde164885904fa0bdc42a837d0752209217bc32506420bda3d5c2c9064a0c843d58801100709f43f7480185920bd419283210f562cea17ec0d701be2aa417e47ab8116215440c826b04d20b7c22383968793))) (q (q (ReplayFast.packedGroup 6 0x41c19c810d0216085c10a83b902c2011c06c84e901760c8c05f85350aa6163c2e282430cf209dc47a40bf808e02fa19cc17f067112a608681090216085c10a84e7159d0ce62ea856703020ce42f882c50d690ce630685ed0302173c1a6835509520ce432582330c11173e30685ed0baa159c16286270b9e0ce2313c181069a0d54254415382a61cca306c1810baa159c301c5db058a18822fac3b9008e05822f6c1810baa159c06d834d06b610d408681070bda17762ee85de8bdb026c0ce45dd858a192a218c10d021210c22eac51b030227942e445cf8bbe08cc2ec45c9820e0d341ac810b07be167e57981608acf1ac42b386490466181a2b3c1090302128c06d82f1125512a606d83928947187c05d810d0212046c218865c887303d44f6441991f225c21c4c9ff0c210ce608381090baa21f211fc10d021227fa0dcc42f08e906de10081b70372167a05dc0bb02fa08fa137c50b04dd0b8e30382230cd90a962f285e30446176211fc2e3054a02ec11f833905eb0bd434a82bd0bd50ce615280bb047e17b434b82bb0d590bd616282b90bd10b8e0bd80ba854b0b8c08581090176138c0bb80d315720a92171c9e5054b02ec0bd85e70176042408582a50d1e0fbc0bb80d306790a9605d823f057a1a1a11fc06d07f20b8a05dc0bb0c6e28ac11f40bb817617d411f83390c5a041c0858507054a18f4151850b07aa18ac0b0804715f60bfc18184c9091a18d2152c3390c5a141c05d85f501d204340858231060e0a9431580b1042e18d423d832314b2011c1dc82f4854b02ec19c862d0bea03a41c4804715f502ee19c862d0bea03a411f821f0c5e0f5c05d863d0546142c3158627087209442ba85790abe16f429c84190c6e0c6c21c810d02122be431a848d054a130a20cc0bb0c7a299c31740bb893a18f42fa83390c4e08f405d80b10c690e2611f83390c5a0bd41dc83d50c7a08942418a58847f08fc31c87e708310a8e086810b0472281211fc639067218b431e85f501d2189c11f85790a7202ec31a80b10c560e24151863681770ce431680e9047e15e429c823101520c1405d449b860a0e8a151c3390c5a2834182862f0c6a260c31882bd0546177221cc339087218b224bc5cf0af628f21a9c30506a508fe19c862d045e0434084823f03b607744ff8628887307a43064419857e18da1e9c09b11310ce60bf81810bba18e416289bb0c6d02c60588338871308c418380eb0b9220ec550862b0c6a028419c42a5883e10bc555863b0c5210e40478632854703e4512426b85a62cda120c51310362c820c6c44b0af9019e222838a80c713ec54a825280af037c02b8b37164a0a9403182d11681018e06f8057164a09ac19783ed0a22038c59b8415088e1edc031806700aa063434682c10bcd06360058511065e038c1f684f303ee09041c789bd010a2ccc0c6823d074e0ecc0b0424180160e2420340c1845e1d3205ac14b043902160058493092e2cca02bc00b0f6e02141f6851103ea01ac0fb81db00c6019c0718057065e030417d846708d60e341c7818d08f2149c13a89bd05520a2c1e9831b0996056c10f80b50bee190432186490bbe12a414180a70a0e128a05ac10d16320a8c05a88710c06222205ac419048202d435286070d3e197405482830acd02d605a82c10bb102d61208283016a0c0c32d85670d3910662fd866d060619aa17dc3d5080d03061f6851105f629bc00582fb010a0fb403581f700c6038c19789bf08d60e341c780c104ea09fc4de84190926126c5994603834e227a254c5f70c920c0c323449b9632226a20cc27f09361064201823d00da051c0b0829105ad0bee04283ed00d6019c071832f05f626fc1c6827505520ec414542fb801602141f6851100ce101c1e883c7051612a417d8b2a89530fb42888407078e053c0ae81f501c6036419784f30952124c0cc8214895313cc24d8b2d08dd08ae115879a810b002c0428a52818f03ac07480e70de5021604280c705f50ce6086810b0932087217dc35501810a0e07480e70bc903061f6806b04ea0aa2042c00b07da14440fa806b03ee018c03380e301be0cbc13e8283054a1edc59280c1137e13cc203844508860f441ea815d029e0d7454883390d1a03ac32282fb0d12199c34980850cad124618384a88183002c06f82a5164a1edc141827d07da144403681f500d604ac0fb81db00c6139c248848d093208f4370840707160ee41e884950672030420f846e8673176430385fd0bf617dc30585f90672180a060c68d0cea03ac06086928dc3002c2018b3315e60bd2353c00b14a51a8627484c68cef11240eb464f81ea07c4287823704c11936247823913f1175612d88988b9308ac50545af860603ac27c8ad68b370b54239456d82b6036a2aec2310645148620182968947157458b43a381d21b821a9c48109f6129a1a5c0310746040a0e9c44903a5098e15e89648017098c4c6852100160d2c1a98a7300590da61b4899c88c3128c230453d92a2069c4ba452184c6226a28fc4e7098913d628989e489b3022c16e44d387da0aa2255c1af11bd01a622481d300d22b7a251c23101a9118606a873d0f25114e52e88e888970e1422983a8886307c44ff4045815a0112216c2251441109e189828c884b0acc3d740c1860e030411884ab0ae50e961d283a709e510461ed83cd06b9) (ReplayFast.packedGroup 6 0x60c1a683550315000e0008005000500be34982250ccd001619c8ab48007000c19c85fd0006182c0018005005e0bfc30383010c0a17fc02985d905760b143008b430c1100be00180bb020e042c0b083b90c0e03c42ff83d7040e1822002c00313ee181a001c001067202ec07e8ab5005e000c04080c9014e029405186650c2619b451e83070aea15e42b8855f0a72154c05f84d708fe11f40b781410236047c08e81030ca615442a7823f000a0d0c0ed86410222108c0d940bf820e042c2e783b9017e0582040c33900022ad40178003021202042bc85cd147a199433f848309f203ac18384a70c860c642108655027e1a0a040c33900022ad401780030a7202042b485710b8e28f410bc1070216199433f848309f21ed42fa8490810314e419c8001156a00bc0018081042e19fa040c539010219b410bc3071541020651e85730b46210c24180e909f614e4083810b010212941dc810582c2011c05b408180620c1c08486490312108432e813f0d5d000e017833900022ad405d8a2b0006070c10a83b9020a0204332866f01d2081e1f089a8820b02ec0b1834d06aa26240c285d3072502061dc830501021a0433e84f7130619e410385ad017601741f08104840f02ec1f083fc820b162c1504081860a120c1dc80bb09f628f42bc85710ae615dc2b485a30b62210c10384a50102059c10b810513061aa2040c1070212020446642178b1a02ec0b38165020a0a8434b410589f60ff2001ca2b06722ad4082848305fe0ce405d834d0212042c0e1830b042a0ee400185cf124e251c340867d02ce054e27b8152842b02ec0b18107021629f40b041c3820e0d341aa810b0b920bac0b0807b1132062e3df8392820b0bfc19c8ab50cca19bc4e285790ade090c335830b0ccd00c651e85730b4613ec0538107021610b42fa8a6c805f0ce40008ab50ce600bc05383390d0a041c08580310d62141c536804702c2041415f86b4820b0f5c3494031814e00bc01880b90306029c19c8685020e0d341ac810b0d6a14144e28a6d0af2011c2b7816107be260c24386aa817302ec19c8163009328ac0c240318c4a1a6c05c86b1006217c415e86b5146e1a4a018c0bb06721a1434d80b90d620f9c07481070216060c35a850514da011c3df81610d6e0ee40f785b4805f0bfc017866300621ac418186ab0d26012434d80b985760ae42f881830d69012613e898080630434084833701a207642708334805f0ce434280e90c4a02ec084811b03c6249c12885710aa6171434d802f00621aac18180f70d6100be01786ab006309f4349402f85fe0c0c19b86b080030ce4086810b0162085c10a84a908f6137c05080cf00021a1431286630d56182c0f180e9005e00c40e182e8806316542bd88e515ee1ac419e86b4805f02ec00086250952198c08d83390d0a043408582150c1602c435580cf042e137c0fd810704ee00c40b0818b045a070c05c8049005e23b42d28aba809302e40fd80490209070e17f830306761ac20c5c1070212042c48288cd125a01264ea836511da09e2018c1fb000218942548663021609dc05d811b0672041c084815f0092241446688b313aa276c018404980020ce4342860b045a1942018c01100621a4a000c339064600042fe822f0bed00be08381090216231c4ea88ce800302ec19c810d02160c8c1e984a90ace046c10b847b016207ec0838109046208cc33e83050002098c0b0802f0522012446388cf1156275433a85510a5a004c01840498466062c2ea8048831708c405d80110cea0f5c01886810a5a0f8427b85450386062a024c109021622bc4ea88b4806302ec0b1810902160f5c0c2807114ee012401889068523002c1ad834d06b20d54593402f821608c408380b10cfa0c1411980bb07a612a42b3811b03f6042448488d3117200bc00882910a821514476852d0696277412183e30b22155c12c80488523041c0848a8311a5098e0af80b9816207ec08381090216235c4868937017217b4498400181620ce4118867d060a08cc08581070772058408280010506014c33a4105820e04240858a5d118d0006083833902160ee40b080b103f6042400088d306c602e446789d50cea00cc47689e10b4a098c2f240b980160d6c1a6835906aa02e2000c00b0742041c08583b902c2011c05881fb06b604341a6835902120d541b28001122e2a0c2a088ed13aa244c05cc2911345000605883390cfa043408582150142085c23d81fb00020b9c2ca853b0171000620580010209159e32a82310bf10f4e30a82310be50c8e19c80bb06460f4c08d858e86470434085821708f612a405881070caa196c19185f887a7042408388cd021a244425483390b1e159c0ef81a7123e24bc0fc846b07a5163e086810b042e11ec05881070c2a18742f9832381d20c1419185f514b1159e19c81fb016204340858217042a042448280cf0142137c05d85670bfa181427d81e304a615e42b8856f0aa617142c78033144d163e17f83010676181a2b3c109020e23340858905021a085c23d81fb0672159c496858f1252173c33a828f124e17b64ea85d593862a0a2e7c0e914b1163e086810b042a033c10b84df0162163a2b3c10d02160854067821709be02c42b3858f85fe0c1c182833b0d49159e08383390162043408582150772058402380a10ace19f427d8b228acf)) (q (ReplayFast.packedGroup 6 0x14086810b0002281402d80a90cde02ae113864a815300c405b817f08620b142f0405b8bfa10c42fc4033858a17fc02982a48063042c0008005021a281401885fb044217da018c10b000200140868a05044602e2002c10d021600045028107015202ac00286530bf200cc32a85070062142c1ea8161008e2bec17f83030992123432d4031800200c432b403382fe06042f082c50cbd001605580c5021a042c0008a0500b617ec00280330cca05fc0c08102806704340858001140a02ec019811b0c2500ce086810b0002281405d87a101f215e433380c90a720412002c10d0216000450285fb015601d405d8107021213441f083e702ce19bc334818107aa060c3328161000a011c57985790a7200cc551892704fa19aa02dc07501760434084813d01d624440c8818900b60f841f2864b0212041c4668001093a03f41ea81411259016e086810901d624440c48075040207fc05d813d01560314190824500b604840b78123017a060432141238ab2155c06681bb09b9048600080bb00b204841ee867502fe179a090c109020e2334000849d125a0d941df811d8b56151c541405b821a04240758911031e064403a8201017604ec09e80ab0642091428387a101f215c402c805b0a7e10fc08e892d0212041c46683650002127407e8376823b042408388cd01fa057c45980110a4503e63d089b502dd03ae03a80bb027a02ac062832100021274122810d020e03f40b3812101d62374091811d0a0e1e842b8815301f2080c1ee853f12ba10f40a041538f4215c42b480bb0242046c0008205090a054c1ee861682a7043408388dd0002127407e895d02830d941bb41238176046c0bf81810c05047605d811b0c2903ae05d811b02ca059c190824503fe06240db8507017a060430a40c581e203bc07585fd02fe176205ec5030c9502ae054865d017604340858001140a19b4084861f023624440c48648815302a4218867f0c0e1a340868109011e1a7c19280e902160004502866d014e02ec08383dd02c2011c02985eb00b202ac2bc8b1704a214040ed81d30d5d02ae00080bb048a04340848539019a02f4041811c815304340858001140a041c06280a101f20f740b08053015217ec2ec80ab057618144e3860081530284086810b0002281405380a90bc619ac15d89c70cd103e6086810b0002281433380a70bfd031621880bb0246016406285e5030602da062c0bb0246016421880c50bb2060c07c40c582461e842bc85390ae2141c0628321020a042403a80bb02ca043448881690216000450282450cce080429f843716090416083800102160f740824123864210c40868109000202ec1228163020e042c0a0818507aa05840238af302a6048c0b580eb0a4a020c0ec831b14c905ae4fb85fc824714d42b88a9f0245054e000810d02120bfc5328b04828300040c1814107ba2bf20a0c183020e0d3408483550216058403d8899027e0e4a091c7a10bf904760ec82ff14c9028e301861e80eb01d40c080750146187c310817f058a176a051c075021a042c0008a05014619b4303811d023f089c324411d8212042c2518904814701d4086810b000228140bf80a3020719bc16285e2814702ec08681090216036c21882f10bba028c08d81891201028e085894b0bf2089c31f407580ea19fc05180b7816e19d2051c1830582179203ac0750146088411185f681f302dc2ff40a38216041c46c810d127e042448280bb02c60d341aa80a3030a02dc30b8135110625044a5807b072626ac45e8457129a004405fc1a706cd02de01880008147060c0858009005a220a03ac10d02160004502866d021a042c0008a050146199405d8163030a04340858001140a184c05d85e300b217ec075810707aa0584023807502d6046c32980a5016d02e61168640816f043408488e50612076c0e9867080eb02ec2f1805900ea1562051c10d0216000450281830cce00c61ee8214805f11ec240848315c500163d08b170bd5000e3318003092e17e2001c5f90ca60d4c058865a800300bc002800300020ce40518ab50172060c10a83b90062199434084f7017e0b9418280b6817f19f405f867f060e03ac40340bf81f20c2c19b4031842a0ee405f810301f204743378a250061047607482070175040e07480bb040e1ab205fca3d0ae6168c27d810b09220c1c24084830cde19ac15c8033061e252205cc3390002028c55a802f000a02ec34280e90306085435a83b9040d028e0008339156a0014051802e816f02ec340867d07c2054a051c339030608541dc80bb0bfa182405183e10c0e03c44d4402f800a000419c80bb02c6041c085818507ae2ad40b08047005e17f430585d909f601640768257014b15e403ac53300e900be00080bb02c60ce40c28005020e042c1eb8161008e2ad4141802f0ce617c4053805900ea14c429b80b6805f0ce40008005156a00bc05d85e500b219940538283020e058c085818507ae058402380750a6214dc2d18123042e0bfc3c8402f86720a0c00080bb02c60614002810702160f5c0b08047156a28f42bc8533005e178c02c8074805f28f42bc853906720a0c05380b6800b001419c8674800b00040028339156a070c19c8ab50d26199c34685ff060e00c2002c183020e042c2cf8001080600bc4c240038002000c00280b90147060c51781c28103) (q (ReplayFast.packedGroup 6 0x168c25384f90f6e19fa05bc41f0002087c006835901d209442ba85730aca168c0c980b701521a8c59b82cf143a0a6c34940b784d61a72031c001043e08f42fe85f70c1602c430284410902181c03182ff1641004600181b500e6000412d81f900e600040ad8049021a042405b891508ae041c08488d1021202fc008809b10c102de03980490212026c4404003800201cc12d81db02ba02dc0fa80b9018a1954000821f0bf203a412885790a72000c28487e700ea197457c865a800717e432a8001043e198c001823d093e02c41d1865a818b02dc21780b700e6107c000825b03ea000e32a8001043e08f40fd8002817302dc03981f50c7e00040ae8049021a041c08488d71236069c49e809b08d6229a05bc0b9016e0124084800102b622da05cc049000204240ae8934816f02e433080eb009203240388183018a0bc407c80b6819303242f740eb80e6076c05c800104b61a0c07585750a96012409b40eb8002087c54b82510d6603b40c185ee81730004039825b03f202e4084810d00e6000412d808903b210dc05d8163030a076c10f8a2b019217942f580f115850326039800104b602ec0b1818514560424086808903b2076c064843701d619fa05cc00102b60574024807103060bc405c80c5016e219445380f986ca00441ad810d069a04245318a77093a14b421a8545132a24640d3893a818b026c03940b983060bc4024810702122352039c073020e012408480b9119603e4062823f0c7d031603981070092042405c88cb01f207b411f8660817301cc000815b02ba01240868109021602e407e80f9121e240c4588923018a274a07cc1df03ce013a05cc0730002056c0ae8049021a0424085807103060bc405c88bb1232242c49c8011033e0d9407f872d14ed02e603881091162248c05c80f881fb08fc039804900020d6c086834d0212198407e818104760bc431f84351232069c0f6897a81fb02ec2f080730cc20004024821f021a042432a81ef01da0944280890f155e15d431f84db0b7a069c22c40bd8a160bea039c10d0212074c03980bd01fa041c084804911a103f60248001021a042431f81ad033e247432b82d5128502f60398109021a074c31f8049021204340e98073121e041c46581a7124a10bc16a85f90cc6248459083070cb902e6297858513a501ce000815b02ba012408681070212042c03980b91196243c48188b11246004453b85290a5a23b42a280bc81f3041c08488cb0022042c53b8902817301cc0ef81e30bbe060c0bf86810f6e0afc33f4073817201c4000815b009200240848073005a2182039c07d03be02ec02c8071000205740248009020e042403980fd01f200b443440f9809202ec0048109021603e4016887681fb0024084802d10fd03e61d0824500220d944ca8a1f0a8215142a188ed0a5a153439a8a710776120c05383e109ee269c2aa81230ad502e60388009005a02e2062c57f0b0a23b42a380bd8e6a06244ca40b98092042443c4049800202ec0b180b904b6031402480c5017a0424086808903b213844cf40c5800202e412d80c50cfe03e40c182bf0d0103e600080b904b6031433f8109021a02f40ed85e5011204fc0ec843701d71a0c27f80ef0002117c2e086750b3a291c19940c5817a000405c81db043e031406485eb0f42141c2ba85bd02120434044813f03b217bc21b845e81930004084810d03b6057410f80ed04a215d42bc85bd0b3a0324044813f03b210dc283800108be283c52386908193000410f81db01da09442bc85390aea16f43248109021a022409f81d90d5e10dc27084e70a02116420f84210d620a8c26186070cda0bfc50640c5817a0424086808903b213b421b8183027e023c05c81db0002087c004835504ea253c3d885011582094a05ec0010172096c05d811b03f202f40c1865f0f6e0afc32e40b9847e02e405ec0bd145602ec0b18001030a09742dc40bd8176046c32e82c10bc102e605d811b047e18fc1a68355030605fc32f865503d229cc079863f06b60434083834d057e254c474865d0cae069c3db8973086a25ea055c0bb02c604340848355021602aa05bc10b110902ae0e88adf01ae139c10e40a984620d4a052c24f08c101d624686da80cb01ac080405b810e27aa029c30f059500ce005816301760192018c30515ad00161108228800302ec0b18001000a00c40c240058066000600085d1000900ce00080050a1a041c08583d502c228ec57940318002297c002c10d021600045028005015200cc0bf8005021a042c0008a0500620b142f185d9044e177a018c031000a04340858001140a19bc0558608806700c405b8005021a042c0008a05020e00cc0b083dd0bfe088c3334033821a042c0008a05000a0b8c0188033044619bc02982c50549014e086810b000228140298666806704340858001140a0014171803100661822018c031000a01d4086810b0002281405d810703020f540c18161054a011c02d82e3014a17ec2f981fd0236078c0df85750ae215942a9811509b60962052c0ed017601641118613014a06fa02dc107021600041ea818107f600c40028075021a281424e80bb021217f4332861503fa089c08d891b1192047419f4031800a04340858001140a00c405c805b030217f433282270c8502e6002810d0216000450280a98cda047c303405b8062) (ReplayFast.packedGroup 6 0x30606087950e5e08c43d141c7838e082c07240c181821f5c119873e818308b4060439f89c605da189c31315350e4e4e6811e85fb144c17e4391889211ba033c12900cd0dd62d989bd06ea11d2199c50f06650a961d682a4871310243d54381868a29ea07fc3d901fd0dde28484c6841f0d3c1a38357041d0d9e1a7834707290d9627384df08dd0d8606482ae86a70d5c1e442e786620b9a042c5110109020e1a980828103020402c4353830601620ddc11903750bc64cb81290b3100fe0c1805905e100ee01d803f03bd0bbe1778296861f0a5c14682df861e0a720eac2df06a608bc1188730805f075456d802e85d30ba41cb435d86ba0d840f5833b0ee90d863b581ed0fa90d763b0833b0f290d6e3f2874286b30a14143834f025f001c09743538f2e08cc3a042df8eaa1f8c11687b2859f0b3c3f140fd95b603f2115c22b0f19001600282de85e301cc178434b820206da1a1c50b09910cfe1f78382867b01041434193832603e219dc1e903de013a19cc48f05f10cce246818e865f13a4264432d91e625a409a892a864f101c1f483eb02290c9610b8abf13fd0c8e10b804101710c8609a887a8633046409681bb906206ea185c5110802119c042430989be13a420341898eca0622005c00100161312180c4e115110bbe14682ef0539065e2dd84588313062402781ef032d0bee1bd845485f3142c262402991ea00a217ac2a714910bc61db801085d3280c40542e78b020c1c180875085cb13b42718472857309240c7819305710b8e24c8ac6859f1e5c21087e08597009c13a42c7804a04aa15ec4e7041a0762159c4b305650aee1d382b9892600420f0c1e10fc10ace25d818e84e7047c13942a788a2113400842a58762063a07fc0ff08e10a8e08c8831037e073c101801085431424262429f8fb20acc378429b89ce137c238406381fe018a148c4b503f50a0e04e809501c909ee160879684f32a3c23a837101fd07860f087ba84d7010407240af815e0be20ebc67703ae0dec1c84263822a062a12cc5c30db90846105821102c1095e0df819884a715f409f837b072d04ee27284ef08e500260048007071a04ea127c24f056a1092127c7a7057e1e92122c40115c1090e1d8828c848306040fc4139827205b211fc23f10120adc38d423f85821c2a11dc48d016502161248085031d08a6056800e844b11cc2218198843b1b2c15b82c10eed081e0488097040d085e125808901c908564a78b14841f27d41d58296840f00dc02a4205806605da012c025004203920c4c7650eba013c0f2875e804f0624013411f8312047a101c189074908060c48aac83ff062458e4037831200da0fec189082907ee0c48b2c83cf06242e541e38312292a0efc18912ed074e0c48804838706244e741c1831211e20dfc189148501de0c480768037062400d41bd8312149a0ddc18913dd06de0c489be80c7062403141b3831213320c9c1890b0506460c48956831f062427940e5831203920c5c0ff08e50626413832d065e2a4c423417183061bfa0b7c35106920e520b3c17102c1033e2018398816b02d411e40cd86fe0e5205dc177030902c636286bf06021b02054c14b02ed029e05387fb0fe20c143a440a7814e1d341808746814f0c0c18387f681470c6c21789fa81070f141e7801080fb0db42358a9c80b3000c30780a300b2076c001818102ce0774067405d915a23140d388be80b3000c05183fb00fa017414f8001043e06040b3815d0bb617cc07682510af215c42b9856f0ad2168c02c861301620a8c30e86250aba02a4514830514ae108c13d88e712c9016607680bb00b2000c2f98001048a043408481fb014e08f4285816f0c22023c30d8325019a020c0ec89fb0636185a0b7c0a70002087c0c485a7040a11ec261831b00ea1a2a0b5c48d159105962238472819f043408483888147000c05d8163030a26ec051407d819e000c03e861f09ea185a067c00300020d6c1a684350982185c4a1800080fb0b042ed405d82d6017403e869705761ab4132868e80fb05ac03e82bb02c901f6515818a80bb0bd403e85e90bce017453385f080bb02ec1f084f713d2043408589e51572176426f80cf00ba08742f1407d81760f8403e82bd0d0e299c34d84f702de27a433c416f8002087c58b857114ce1a6c0b784f50d3105be08681090216279455c84e109be033c06881d9043a1964569866880bb029c05d805d064e000410f810d02120a0c2f282570af215c453a85530382020c0b78437037a07642f0418b8006187a0b5c0030bb505a6001861682cf000c30a416580061862013c0270fd1054e0cd819c82830c6c265413d82fa051a09dc38f010a040c0594137841e08f2091c48d0989048627684e308e1047e1c08b1e8017002c1cf411d8016104208dc00b0da9045600582a6820b002c163410380161252057c00b015d04060058b0881ff002c59540fd8016293207cc00b166503ae00587bc8193002c1f840c580162aca05fc00b13bd02e60058a0880bf002c02f4077801601da05bc00b06c101ce0058a0080c7002c4e04049801626ba017c00b11c5003e005800e8023002c1ae4003800201240ae815b00e6076c12d8003036a004420f81f908ca11ac2178063083e000410f823d016202dc342867d060a16bc017867f0326090459b867a805f00bc000821f0ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c1178724815f053405d40ad89c2147a055c4b7095e07ec1df40a38a16101a041c0f906c90206285836d095a0f0c1ff8291077d01fe0018b0e80f70d3c26c407988e2101c2218445010501c6271832e80df0064037405f839604b202dc4e309d21312026c4bd01fd003600082ba8007000c03d8183114200342678398808b07c44ff857d09c2105c1928260801b000c03d8003009a003400080f3008a03ac0bf81f902ae060c450886f02de11ac0cc827b14b9011600688968077047c0d181af111900ae45085b71135005e2178140801b056c001c0030002017c0018001001a03cc00b802b0112085c056817b05ee064c4ff857d09c20372015c17f002e003402d8003000203cc01d8091001e00ac02288e105aa0b4c21784290ab62c84057800506e20dcc000818300e226141538361049d01c61e583b7130a07741538962808b00ac0018001001a016c0078017012200ec1b980f3030611d458682e5027601141b582a7072a074c072851300820ac4127402b80060004006805b001e005c048803b06e603cc0c4802b05aa0dc40c18399000228b403883890ff220f408d842b06c101c61ee8295049609aa015c1890306000402d800f005601163d48045033900ee006803b06ea062410489bc8077005c006805b00060004079818302c2003c01d804309ca278407180b880570e64229400382ba005c03c817f001a03cc0aa814b0056000c27784e509e2038409b8a1503060e6447f849d00e100ae0798a69000613bc27284f101c204da001c0170006077a00bc00d01e60caa001c00d00061f9c4e88a2f137601fa001c15502fe28c401580d9001a060c001839901460e541a6836d06d602b400782e5047a0104040801681470d5422280ad142a08f2040c0a31429000e518800d000611d416a842f128601fe11e81690159000e518815d11fe052c0068003093a29a4038c07106ba230c4bc88e913262512001c23d015a000c05586250c3e188c30785f30312116a00bc8f50ff1003604d817f020e0034450808100fd003600681a505a2005c000807e802f01fc4a18168801b0034085807e801b22840c1839903ea05bc0cc846b06ce02940b08249047a08641c3801713722784146800d00fd09260c180a511420e64236846b02de01d41c3831b030603cc1244177946605dc1dd8aea820f041c03f4249936e1fe2086c34904890116022802b081604341918041032a09240ef434f95262af422789d686572b5404f41dd86560774580432b8f921cdc18287c2815f0cac27580ae81730f043fc40ad815a02e213ac19904e9095e5288256802f005c11e41939482064c52242c989c20b22125c24b069e062441b43e785460bd201dc03b001d0f5e1eb80a4879723c44ad819f12cd09e6201827883570f9c1fe81ab035223f20dfc7a90812067412481be866700f41b040ff879612e407f406787ee019a123c24706650aae11b82aa88170434007423b891e08ea191c0f306450a8e08682a2820b000408242f185e2030a005c509001510260cc819c87fb23c40d6898a87e3050c0cd40ef81de13521f3c8db12cd0aee15d821a868b0d1402740e381c613c447a43e5824e0812064c6a7019223d21f1c1c9041a063a1f0c6a7055d0ede15f82e687270e4c36f82c10f5d0e4e16182bf0db904de11e8249026d046e25a811a826f039409b818e870f0b3416b41ff895a12d40ff435f8f061dfc183872686b712f44f941339466257c099434f848e092400243458eb20d6a115c1af115103563c2826506a5029604d8341054e226a002c22b01aa0294002422b814a08ac06a434181362282193c2c1057e1b3a190c7950e7e089c3e5407f81e6017c03f431d89c61a82164c4e307150b1e58281f8854f0dac58141a5966e257c0fc411f90ea0694435411b885612b408f811a84eb09d413dc27b034a12aa13dc961034623ea13ac98712b2069c477426d8f5a1da41dd4125825a06ec247812483270d141a7835103360bd2092c119106204b409582c70376001c11d4015824a064c0c18059002a09b44498181078e0f440ea876684db0f5c00a41e58726001c1db41e183c2013c3cb81e50f1507860f081dd03d61f1a0eac2a70af906860ea82c10341099e1a78a8484a709ec36b41b58306016419341a18d721b9435d4013802629fa0c9c4030029049600a818300b2100c1e38278822705f43dc4015914228ac00a4023804606b40d0886a804722340cf8874802f0b8c18e4015802a0e340be8193025a0e3c1368891080210140c1805904c616cc1c381831136008c1334015912206040be81890b6606d41648253068a0d7c451889b10de1ee413a832110f6005c1fd8015022615042a185490a9a0d0409242539406094a133c77105821b22011c27504ce008c13f88f487bf2c4413343d981ea14641304193830601642888a11089211cc54c8413032509b6288808b04da0b4c0b240d381a616fa1e9c37d05950f3e3d6870487930b4414e43c586fa226a035c2af00d628fa1dfc1d300210eee1fc806d02ed0ece56f89e6875f0ebc1d981b2876f02cc01343b192fa23ac0d3819912a90e1e190886e85bb0c1438742db9466257c3b482db05ba0e1c56643ab8efe0b1436843a5841e0c3a176c29d052e0bb41214393872609d210cc2e3029608621d1c4070b262ba2105c045001d) (ReplayFast.packedGroup 6 0x9c2008c0110806048405684cb0a16048c0718401030601641358b2f01360b4444d837d13ae2c4c583802a8243100420180e30022096c090840103060164135825906f6096c597809b05a2226c0d2809916262a9c13d412183060164135850b046227ec10082c68023038c200818300b209ac59780630a1602ac1b6801104920df40d38401165e060c02c801106fa0db4154833502e104362c482c681c7100c534406386a20d5c1a48063150102c60c2825b02c102961468256807f029451583d7007d014e02980b0807f04340718ab1035e00fa086c0e305c22ac2040c1bf08120434090405d880a0172026c509009a2bfc4998445010211ca026c05902ba013414d432b82860eea193c7b702e10b8620188a0804304ac01082e0849f0ea44e8824e85e31ee43b48a3305e2257a191c1dd06271edc1cc430587e60b941fb8114856b0ad43be800305821b3a15ac2650ee50a662718334824f001c09380fc80d71ee403542958306016423380848523000c14a4225844a161c10e421786260a5a0dac9d101a6085a0afc51102be06d45454079824201e2098ca190262285a118c9fb0381073e0bd853c81930d24064404b888a012a083c107033102ae1b680aa82af095c0e7820c816302c4161815681930d5c20982f480a70164382827d00a60f6c149405384fa014c064417f8a160f54261404782fe1dfc023851b13ca1dd2023c23102fe1dfc3f3804684631dd414c817f86620a441af87830e4e05fc118876c82ff05fc36882c503021e02148c33105221e041d58a230ee90a6651b877e8523060c16086d0846308c44fb40478f061db4393878105220ad43bc877513061dec51e85790ade08c4074830514ae28a42ae83b904ee011c18a829885231e043bf82c500061b42139c171129e2ac2138c6d905821e72131c2c10fbd0856503816080370a443e94005843e00140a181608027026c009801b05ca1edc001803f961e08540b8401b805a000c04b801b08060e3c1c6851108c6098c1ab827304e2002401f4263871a144402c805d88020042009c02d0006025c00d840302a20e3428880590a42004c23182b304e20fb417740138006004c04d85210b66100c1c7851100b2062c1da81608027000c04d802d012e006c29085b30f6e007409f8403071e0e3428883fb00b22b9c131839d06ae09fc1d682b30302087411b817703d2017400983b0856f00040c240418d4e003c02088f480f3144403c412f87de0fac1f6812f15d1010602080e48417082c3f582b70e010c8655884d30dfd0b863dc8383055d09860018704800303d419080f504c2138c1ec89cb00020b840164321813e26cc043c08700550b86001800701d62c5438242a5961e2632045c08b054a0b8218fc00303990c3600180590d4e2ce2183c0ef018e1d0214dc42f05350bde2b680ae85d7224403f896c85cf1edc3824109821221b216ec1c7033508360c7820d04010b2e0ad84ca82f706b40bd42a990020aa215dc17315e90ace231827100210ac600186bd05660b0415842b38e96000c16186bc856328ac3a440c588060312153c14b07750a9600180591362007c0a8800e853f0b5c0fe838682770c6c18b86fe816302c409d871506061c6a0f0c39b0582078210bc0f7042d04c6207840d038502ee05d824280e7060c02c8072805f102c0174025804a04c214dc29b06ed00461b681fb00210a5602c800e818b0a5425f80810002031214ac2eb07020a52040c081095a06ca14ac0c506da168414a801083a7074c1cb4295874e06ca01bc0550126026401b429185861bba09bc16f088604da040c4bf000202020ffca6507160122025c04b03fd012602580488507012c14141078096041a040c04b010102ae02580aa838f012c0e3428d80960f8a0f2c04b03c909ee02583d284e7012c1d7427180960a92135c04b0695096602582b2849f012c165424b809609ca031c04b00c500960258024804f012c01342018096080201bc04b006d07f602581fc83f7012c0fd41e78096079a0e9c04b03a5070e02581c280ef012c03b401b8096006a0dec04b037906de02581b68367012c0d94191809606420c7c04b031d039602580e48493012c285848d03a508de14f82c10fb108b600f87568453000c112c3270d9a0b0c3be42218892144c2cd8b2082e305c43fc40e781ce03a410dc0030ddd082e16182b50df5082628b8ae4840f012c27084e709da086c100406b87da1eb403541cb87da072c269420386fe0eca0ffc1d308ed077e02d80a283bb000c55841d1961e25fa065c5530ac2032a024c0110092080c26440ff800203fa022c0f5008907360258206837714340dd40f1846e0c7a077c0f1000603ba0e5c37d07bd06ee246830c835f0fb40b841a785160ccc14240b981721dbc3b1822d0e51068e0d1850509f61ff20d1c7d309ee1f5a0c9c01d005905ee0cf896082ef096415b82c10f4905a651983bb04e205da0abc2e715d904ee18382dc811b02340e841378a2211ca08fc003030902061b8808103fd046e0018aa8821723841124109912a069c44341078212041c105819a820f04240e6826b001d03fe11489e280bf139c27081bb00bd03ce19080f30e76088439740f3844608b43c740e383060292070c3991406005206ec01d0ead02ee20083e0805b000c01640b9817208cc118875e8173)) (q (ReplayFast.packedGroup 6 0x472061c03f0442033a033c067047e038401f83db019203340eb80c301ae034406f827b019e0b941578260819308fc1ee83db079a019c02980e1007e11d406481050a3a0164151859902e604cc44e410580a62302064c03f047e0f6c1e681d480cf08fc070803f06e2002420983dd029e2a744ec83f503c607cc08e805901860b240b4811e80b304a408f405381c200fc0ae8001023e014c0a780e10355014e02c8053001208fc1ed83cd02ba00fc09f80c9020a0bc4033811c80b300fc0ae8001047e0f741ed83cd01c2147413181d5057601640824263807e0574000814f01c2047c0d5c26d04c1014e070803f02ba098c11f83dd02b20a2c02981aa851703841354263807e0574000823f051e038408f82ad04c108fe07081dc837f0b040df40218ed2008208bc117002907ae13181ea83ff10dc0e140ed81da06ca05bc07103fd016602c80b68007000c11f428580060a92015c003005501ce001807280a7000c029427980b20c1200dc003003502c600180b0809b000c02640c980b20322112c003044909ce00186e880830164020427180060c1a0c5c059031500de001803682ef000c0bb41e1800607820ffc05903fd08de001823680930164024420b8006082a057c003015d020e02c808280df000c037426b80060e4a134c00304d1096602c83e08343000c0d042538006094a0eac05903a90876001821c84970164135415180060542124c0590615091602c82f48487016435340c78006031a08ec0590239045602c81148207016408141e78006079a07cc05901f103ae02c80ea80ef016403b40558006015211dc0030d8d08c600186ec842b000c375421380061b4a106c0030e31080e001871683d7000c37a41d380061b9a0e8c0030db1073600187208383000c35d41bf80061b0a0d9c0030d8106be001871c834f000c38f41a580061bca0cdc0030ded063e001871a830b000c37c418380061c0a0b5c0030e2104ee001870e8263000c389412380061bf202cc00300b104360aa809b0006000408685b3143605645878475000607444b780b9068a0cec0f6898f0f3612844c8410d812e000c50d815900ea05440f3823b05f1023e1cc82410386023c08682130429041600181048147038400483008073028c18b81230802060c098817100720152098c31b0145048e051818302460c6c53541238a16038403c830904962632023c1e903d6011a051c0a301c20b2a051c0e102b601c400480a2824301f400a408b81ea111c045410581c200fc15b410184de002432640e981c20c02040c50b02d501e60708592802301e43db8011002616cc0c181770a2204fc0ad808081c70584070c403131a0f1c1e8803f05e2060c02c81d504f2060401f8084817f000c17340bb8f6e0772010c7ad004102de09483e6815b0a141a389bc81571004202820c80f700fc28882950b2501d604d8b0b012e000c016801d00f602ac1948075005a00740ae818502962a9410240ab800601640c2814b017e081203dc09700060ca4016801d161e026c4f6807500f610bc55883dd14ca15f4042c18905d501ee265831d07ba09ca03ac31b156101ce0f38151016500a619a833709c22b62004c02900060db400480cd00f601cc016824500320bda039c36d0012033403d8029072a01a4069800306f20bda004c02900060164034836d080610142008009165e0e5c070813103a60df40e681510156092405d82928013000c02c84630366021454c80730eae024404b801900120392039c069002a05f4101402980060164034836d00e60df41cb846900fe034c03a8401002a0acc014407586da2c0c039c07500060164034836d048a0384234846300e60dfc06682b902fa2a64101407d80062c52039c07300eb000c1b6824500b20f8403a807b8732003c09840758006004c1734073800601a41b680d3002a01cc3828801055d01ce16a8b3480d311ac1cc818108d60db40fc8069082601f40e4807303822a62034c18108d607e4044836d05d100ae07680e90d85002e005836b06920dfc0158183016e044c0be8401055e279c0cd8a49027627ea015c3990a1200ac00187b702ca28cc1e74063800629aa02ec2390281002e1a3864d04720dac1bf848f00160e62015c34906fe14244f380690336123c11c8104801f003c1bf817d0f72290444d401181ba004a007c4010056005402e8403001e0b2c0c0850b00c6063c24681c100560044597800f11360df403a89a5162501d608689d680c70174201800f02b602b202ec02b00222cbc0c18059078a0172015c00f0806142c0088b2f030601640a88b1500560db402e80ab03a609241218293063d00ae0c181510806056c0a080548023003c008838f048900460c1805902020e3428580630242056c082400f8022003c0098014801f10040158011080629a40918183002a054459780e300b2018c285807505ae0a2c12c8097061a003c03d8019064a0bea091c0111456100c200818300b2018c01580e3165e29a400a81510a1601d414582cd0246139c04b808a82470b340c782d90641038e285836d024212c40e9402b83060164200806300560db40908b2f0bae038c055824906fa069c2eb837d03061e4419041218306016408081b281c71004201818300b22cbc055829c8057100c0a08403067200440c180590802018c2d981531456) (ReplayFast.packedGroup 6 0x8b41cc801903ba000c0a0831b086610ac03880b70a1e02ba003c3630b51000e001819301ce000e0018015145608940c080131456001c060833b03da0102003c2eb00070604010801304820224001800700220384007823d057a00e414b829d04ee09f417f83ed0006003c11e8a2b0052004c12081db043e10140e1828d086e02d40508031009e2b0c0414031805200f40268041028a010c16787e300621f72021c2c108b60612020c7e10582066a01ec2510af215bc561803d144e205c1608130807b208416081cc8073004c120800314560224010823d057a00a40ed821f046e09cc029850104aa15d42de81ff08b10086450815102fa000c0098241012a03a40ec8021048601ba010c181013a001c07082dd038e0a0c209823d010202ca001c003000e00841f6826f00f2146451581a11309008600180670042001c00880e102c200e410b80c48073004401080e102c206045158003000e068444c81510749000e01c8113000e03840088297080200845158161030205f40a3810101ae004c01c837d002200840c080030752112c0c6808f13ad00e60098401000e03840088297004205840218b2f04b20c3a010c5b30042286c0664021821a060451581a11131000e00982410072004c1208a2b000e0044070803d000605440208181043a05f40b08a45065a0a5c14e820f084e0682001c057007a28ac003805900420cfc042826f11321464001822f046d016601e8013048228ac43e821d00f214640f0889280af28ac0bb804180260904515803d000e01e428c81e107da09bc0d08968807b004c1208a2b15020024204817707da00840904039821a05f408b40138302004c06383e907d6004c08a80c88027100401c8011002600f400a403980720a540db824b047a001c00880e105da0a5c02185b300b100f6288817d01a900e61f68039007a015c157403d87da1444003807901c2004414b827f01f207f401c824b04920e341c781b702062cdc04c81e480731444003807900120e3c0b2818b04fe072a003ca2b000e0c340b840078082001c0be806b007200f2020c0e30073010401c88a08083001c1f6801101c20604020807b049604f411e85b302c101062028007165e01a41f680990126017c05180650081028e12c82d7053e0bcc13d405f800e2a9c1218190807b00e400a4007800e00e401e805f002900f60038039007a04bc00a405f81c20ef40568011001210040be816102e2060428b8359037608f40ab8218807b021428b8170800f00f4193818100220ef405680e102c2001c02f8239062212340bf8a9901460b1a02fc181064e09040448011077a02b40708161047a086410881c9015605c428b80f700be033a01ec287067a00f40c8403b8076225a02fc03d01c9001e05683bd002203840b0818102fa0d6402f80df038a0b8c00381bd0479001e0be8359077a037c0e282e30302004405680e102c204bc1448007147e02f411e40ad82e2082405640e380720054089889c81bf04b4133812a80b300440714039805a006403f8a2b0b2e05c2008ca2b01be026c008805904e600e40018181046e03b40bb815b12d503b606f80090509004606f87b700b205c40af80090136004202cc0df005a006402c40e782fa1ee444d40df8302056c515803901af068444b40d593ce1124004847281830cec04140918f72223a046c0f5118200040a8802d03ce064c07e808d082e2afa00fc36f0fce1edc515801f03b602444dd82b10036039c0d180c102da15e429c80d701aa1fcc37187fc81af1fd424d87fe81ab039c16181830dc6048a043c19f1115007e00f8ab701ee021c04f409183a20b0c3cf401f8b72024407b84e301aa096400f804081ab28ac10540d1849e0df41c2847680370344515801a81a3086c16087d0810728ac129404d83820b043a04017809a005c217804d0542122c24480830175013601f80e10099033e07083a280f70fb403d40a5814a0802005c36d0015033607081de81930384545408b83ee022a063c0e110450316070834281870604565408581c2101a033c0e10611008e011810880c304dc5404059845a165a029c27302ee1084001404b84d20afc0df4029818e03bc0768270804b0b0c15f81a4801b00340ac802901c2009401f815d033a09aa014c029004a038401f804b00c2111457f404b819e00a60ae803f000200a401f8971004a00fc23a804b00a601640068151031227fc00ec01d0521012e012803f001a05e40a78475113a05a44cb8084804b057401f8001004a0f741ad823e804b03840128371086a052402580531141012e07080d5004b0024070811f009603840a780250355012e01f83f513b2019c289804b03f60472033c7b7047d00a6070811e804b038401f8025047e0d4c1c480c505f90096006803f06e20f34122400d801a019c014819906a200fc07b8024801b00a401f819900a606544e8834906a20032033c0290332106c0ca806706920d4401f805313a200360ae814f0019019e070805901ee047c0ae814f0f3203641cf83c0804b27c44e8802480b303ec02c402980ce03dc0144059807e146c4d6402980ce00fc0da80590052019c070801d063e0ca41a981070486082a02cc03f01860164270857c818703dc03340598782019a014c06714ce019c4dd803f01860bf43a2831500520b5c20e80e100b2))) (q (q (ReplayFast.packedGroup 5 0x26ec02a4023804600440094023804e0024011804305ca01f403540238082023400c8027001216cc00985150216008a013c02900260104013851501b627640aa8319083100a60468040804f010401389bb0eb5009e02d823a804b010c4e8806b00de00942b680f502960a040754025808601bc03580d3004a04fc004894305ca0b4416d82ae804b010c3db80218296000e0018040802b01ec44740138026099400f401380420054020801b00aa07bc012899905820afc0258049001e0c0c5098012804b008400a801b00aa07bc02680410052010c025804900da0fe40128139023202a41958985044600b2012c00f0092005402082ad04ee284c025802100520154012841f003607bc4cd85790ade010c161813b1452063c013821504461c245238984804f003c006805c804b006c0f7845c802b015400a802501360002012c01501ea056c11a800f00b201ca00ac0250086005412d817902aa024443e4015803200940108043130a0054025845b044e0afc160800f0062015c01e40158096009400c8043130a22440f8825f01ea08cc01b8039002a05e40928a35004d00de01080250032010c4c282c3001a00dc0d9817909fa08cc1138213031e0854155864f083e074c21d80cb032d0096010802500a9016600682de804b07b400c401b8036009402c4035821a037401a4087849a0102038c315003d006e132801a80b70b1402d403582ce0102010c07100420b0401a4083801a0a7202bc48f0a550066041805701ee2ae400c408593b20024586408380ae099416181d081032384568825680f7021c439407982c6010203ac1f5027e02240c9809e806300c416082c3002900c601882bf031d01c616182bf0419000e00181aa80df000c05d406b800602fa015c0030055019e001807480cb000c189406380060c8a02fc0030161016e00182b480b3000c0f54057800609aa025c00300950156001822880a7000c0b7404f80060d9a026c0031589012600182608087000c1cc40418006047a01ec003046100e600187c4806f000c1014035800606ba018c003034d00b600187ce804f000c3c340218006207200cc0030f3d0056001881e8027000c0b540118006046a007c00303b9002e001800d002e053400780110636018c02a80ff006a004c21c82d500b602bc00a800b13f9005607988988027004418d80368023004400684cb001210ac2198a6500e2003c0a68017006e02640288291002605e428780f1048e230402481250166009c1c540138006047c1f281f88023000c00684cb00122994038800f029a10e408f89d1040a210454c8a490ed22272007c0030fce003400b802d01ba) (ReplayFast.packedGroup 4 0x4001801d021e05e4006801111c22a640a1870702c20b5400589d1036a081c093802f00a2029c45240118032006c00e8475008e2242000c001003a01040128011150223040cc40258002010412f801303e60202000c00300020102001c02504b601040a5802915ce07e40c88175014a144c0014029804a096c020802900562a0404c803305b900ae01281c5027d00a600c802503b6087c0c3825b003600ac2ba855f0362107c02081c5054e004c1c88513009100960128235011a0652012c02511c206640308028804b00c400e8024806300c4169895f003a01040a58169113900c600c801b08ea011c17540298032007445481ad1125007e04d815b000205340c9804104f20812007c01f001d009e0148193012e026c0dc83f513b201d423a88e1004e00c403f80b912fd00c605a823d01b2021a00ec01d06d100a604d802c803b00a404d801d005b00340a88097006201da00ec151005a010404d8029021e00e43f3800d000a00dc0a5801d040a01c414c4039801a05440168041013600a40878067003a001419682a7009100de0b3832c805b026c0a8801901ea01dc00e800101b2011457382eb026a00b2018c15100c60024021804f05de0b9403e402d833e05ec00489188057094454b802a805308b44c6804300d61eb42b68040804f)) (q (ReplayFast.packedGroup 3 0xe0058019000e006400580110012000a008c0130032000400e810f002a004407a825d01160342008c01d0032000408780150026052c020816900222cda005c10f0016000400e8019004b0094034803a8017052c0128043021e017c005816907922cda012c01d1141004616880828017043c0a5805f04ca1eb40244007803a225c0d488908007073c000c0130006001c000800b03ea014c0cc400b8032002400e810f010a2744030879902a5001e005800102f2004400c8111003600fc001801d1132229c115822f08260fc444283a1000d004600081790016000c00e801103f2005c05c88968023002c0fa80128017) (q (ReplayFast.packedGroup 2 0x4c06d803500f2005c003801f001200b4002832c8003056c003802d00fe0002004c013003e009a003c3410b660d0402181f5003200240298275000e0d0402181f501860082003c0650681001600280228003000447b400390de0006006800f0006056c000800700310006001815b0032000400e810f0049) (ReplayFast.packedGroup 1 0x40868007112200040aa810d003216cc009801701b6006c0f480b9113100060018001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17275 : (runProg 6 (evenMask 217) (s17275,get4 s17275 0) p17275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h40 h74 h76 h84 h86 h88 h98 h104 h106 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u40 (R u36 (R u34 Z1819 34) 36) 40)
  have u44 := (R u40 (R u36 (R u34 Z1829 34) 36) 40)
  have u52 := (R u40 (R u36 (R u34 Z1830 34) 36) 40)
  have u4 := (R u40 (R u36 (R u34 Z1831 34) 36) 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s17275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5823,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1465,(R u88 Z2892 88),(R Z4158 u78 78)⟩,⟨⟨(R u1 Z426 1),(R Z6778 u4 4),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1901,(R u63 Z3127 63),Z4542⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7294,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2351,(R u63 Z3271 63),(R Z4873 u38 38)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z7707 u44 44) u108 108),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R u113 Z2632 113),Z3635,(R Z5310 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5871,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1501,Z2978,(R Z4242 u84 84)⟩,⟨⟨Z618,(R (R (R (R Z6875 u4 4) u44 44) u52 52) u108 108),Z618,Z618⟩,(R Z2003 u35 35),Z3195,Z4680⟩,⟨⟨Z935,Z7339,Z935,Z935⟩,(R u63 (R u15 Z2411 15) 63),Z3318,Z4903⟩,⟨Z1292,(R u49 Z2707 49),Z3765,(R (R Z5557 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6518,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u63 Z3037 63),(R Z4374 u90 90)⟩,⟨⟨(R Z697 u10 10),(R (R Z6977 u44 44) u108 108),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u40 (R u36 Z2048 36) 40),Z3222,(R Z4764 u78 78)⟩,⟨⟨(R Z1048 u22 22),Z7423,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2514 49),Z3488,(R Z5144 u78 78)⟩,⟨Z1364,(R (R Z2779 u22 22) u38 38),Z3863,Z5638⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z6715 u4 4),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1655,(R (R Z3097 u44 44) u52 52),Z4462⟩,⟨⟨(R u79 Z752 79),Z7226,(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2240 u108 108),(R u127 Z3249 127),(R Z4824 u90 90)⟩,⟨⟨(R u86 Z1127 86),(R (R Z7626 u44 44) u108 108),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u49 Z2546 49),Z3572,(R (R (R Z5226 u38 38) u84 84) u90 90)⟩,⟨Z1398,(R u63 Z2815 63),Z3998,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5834,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1478,(R u49 Z2921 49),(R Z4178 u78 78)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6814 u4 4),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1920,(R u127 Z3151 127),(R Z4598 u38 38)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7303,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2375 106),(R u127 Z3291 127),Z4881⟩,⟨⟨Z1236,(R Z7727 u52 52),Z1236,Z1236⟩,(R u113 Z2636 113),Z3668,(R Z5510 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6018 u4 4) u52 52),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1507,(R u106 Z2994 106),Z4318⟩,⟨⟨(R u15 Z622 15),(R (R Z6882 u4 4) u52 52),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2024 u104 104),Z3201,Z4698⟩,⟨⟨Z961,Z7349,Z961,Z961⟩,(R u127 (R u79 Z2437 79) 127),Z3372,(R (R Z5072 u78 78) u84 84)⟩,⟨Z1299,(R u113 Z2732 113),Z3816,(R Z5564 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z6591 u35 35) u52 52),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3051 127),(R Z4406 u90 90)⟩,⟨⟨(R u15 Z732 15),Z7175,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u106 Z2112 106),Z3227,(R (R Z4775 u38 38) u84 84)⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z7440,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,(R u113 Z2527 113),Z3498,(R (R Z5161 u38 38) u78 78)⟩,⟨Z1371,Z2787,Z3874,Z5649⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z6748 u4 4),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z3108,Z4482⟩,⟨⟨(R u15 Z761 15),(R Z7235 u52 52),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2319,(R u127 Z3254 127),Z4836⟩,⟨⟨Z1145,(R Z7640 u52 52),Z1145,Z1145⟩,(R u49 (R u34 Z2551 34) 49),Z3589,(R Z5245 u84 84)⟩,⟨Z1405,(R u127 Z2834 127),Z4018,(R Z5792 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5856,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1490,(R u113 Z2946 113),(R Z4202 u84 84)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R (R Z6824 u4 4) u44 44) u108 108),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,Z1959,(R u127 Z3162 127),(R Z4614 u38 38)⟩,⟨⟨Z878,Z7321,Z878,Z878⟩,(R u106 Z2380 106),(R u127 Z3295 127),Z4895⟩,⟨⟨Z1248,(R (R (R Z7847 u44 44) u52 52) u108 108),Z1248,Z1248⟩,(R Z2694 u100 100),Z3738,(R Z5530 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6274 u44 44) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1516,(R u106 Z3005 106),Z4338⟩,⟨⟨(R u79 Z660 79),Z6920,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2029,Z3210,Z4718⟩,⟨⟨(R Z967 u84 84),Z7375,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2454,Z3393,(R (R Z5111 u78 78) u90 90)⟩,⟨(R Z1311 u10 10),(R u113 Z2743 113),Z3829,(R Z5582 u90 90)⟩⟩,⟨⟨⟨(R u86 Z283 86),(R (R Z6674 u44 44) u108 108),(R u86 Z283 86),(R u86 Z283 86)⟩,(R Z1627 u24 24),(R u127 Z3062 127),(R Z4418 u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R Z7183 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 (R u74 Z2169 74) 106),(R u63 Z3234 63),(R Z4782 u84 84)⟩,⟨⟨(R u86 Z1108 86),(R (R Z7573 u44 44) u108 108),(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u113 Z2531 113),Z3524,(R Z5184 u78 78)⟩,⟨Z1388,(R u86 Z2792 86),Z3880,(R Z5721 u38 38)⟩⟩,⟨⟨⟨Z353,(R Z6760 u4 4),Z353,Z353⟩,(R Z1813 u100 100),Z3119,Z4506⟩,⟨⟨(R u15 Z768 15),Z7244,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2338,(R u127 Z3261 127),Z4851⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z7679 u44 44) u52 52) u108 108),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2572 113),Z3614,(R (R Z5281 u38 38) u84 84)⟩,⟨(R u76 Z1426 76),(R u127 Z2846 127),Z4046,(R Z5807 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5865,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1496,(R u113 Z2955 113),(R Z4222 u84 84)⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z6836 u4 4) u52 52),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,(R Z1974 u104 104),(R u127 Z3166 127),Z4642⟩,⟨⟨Z917,(R Z7329 u52 52),Z917,Z917⟩,Z2388,(R u127 Z3299 127),Z4899⟩,⟨(R (R Z1285 u73 73) u90 90),(R (R Z2698 u84 84) u100 100),Z3759,(R Z5540 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6474 u44 44) u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u86 Z1535 86),(R u63 Z3024 63),Z4358⟩,⟨⟨(R Z693 u10 10),Z6928,(R Z693 u10 10),(R Z693 u10 10)⟩,(R u40 Z2038 40),Z3217,(R (R Z4754 u78 78) u90 90)⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u52 52),(R Z7395 u52 52),(R (R (R Z995 u4 4) u24 24) u52 52),(R (R (R Z995 u4 4) u24 24) u52 52)⟩,(R Z2503 u108 108),Z3456,(R Z5127 u78 78)⟩,⟨Z1356,Z2753,Z3854,(R Z5599 u38 38)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6683 u44 44) u108 108),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1631 u24 24),(R Z3093 u52 52),Z4438⟩,⟨⟨(R u79 Z748 79),Z7191,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2229,(R u63 Z3239 63),(R (R Z4817 u38 38) u90 90)⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R (R Z7583 u44 44) u108 108),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,(R u113 Z2536 113),Z3542,(R Z5192 u78 78)⟩,⟨Z1393,(R u86 Z2797 86),(R Z3978 u78 78),Z5728⟩⟩,⟨⟨⟨(R u88 Z385 88),(R Z6767 u4 4),(R u88 Z385 88),(R u88 Z385 88)⟩,(R (R Z1892 u33 33) u38 38),(R Z3123 u108 108),Z4522⟩,⟨⟨(R u79 Z793 79),(R (R (R Z7284 u44 44) u52 52) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2344,(R u63 Z3267 63),Z4858⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z7685 u52 52),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R u113 Z2621 113),Z3618,(R Z5290 u84 84)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u127 Z2852 127),(R Z4138 u78 78),(R Z5811 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5828,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1467,(R u88 Z2898 88),(R Z4166 u78 78)⟩,⟨⟨Z512,(R Z6782 u4 4),Z512,Z512⟩,Z1911,(R u63 Z3128 63),Z4546⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7295,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2352,(R u63 Z3272 63),(R Z4875 u38 38)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z7708,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u113 Z2633 113),Z3639,(R Z5312 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5935 u44 44) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1503,Z2983,(R Z4246 u84 84)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z6876 u4 4) u44 44) u108 108),(R u15 Z619 15),(R u15 Z619 15)⟩,Z2015,Z3198,Z4690⟩,⟨⟨Z936,Z7341,Z936,Z936⟩,(R u63 (R u15 Z2417 15) 63),Z3321,(R (R (R Z5059 u78 78) u84 84) u90 90)⟩,⟨Z1293,(R u49 Z2719 49),Z3769,(R (R Z5558 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6520,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3045 127),(R Z4378 u90 90)⟩,⟨⟨(R u15 Z726 15),(R Z6979 u52 52),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u40 (R u36 Z2049 36) 40),Z3224,(R Z4765 u78 78)⟩,⟨⟨(R u86 Z1051 86),(R (R Z7429 u44 44) u108 108),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u49 (R Z2524 u33 33) 49),Z3491,(R Z5146 u78 78)⟩,⟨Z1366,Z2781,Z3864,Z5643⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z6718 u4 4),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u113 (R u65 Z1701 65) 113),Z3099,Z4466⟩,⟨⟨(R u79 Z754 79),Z7227,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2241,(R u127 Z3250 127),(R Z4825 u90 90)⟩,⟨⟨Z1129,(R Z7634 u35 35),Z1129,Z1129⟩,(R u49 (R u34 Z2547 34) 49),Z3574,(R (R Z5234 u84 84) u90 90)⟩,⟨Z1399,(R u63 Z2821 63),Z4002,Z5749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5835,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1479,(R u49 Z2932 49),(R Z4186 u78 78)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z6815 u4 4) u52 52),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1922,(R u127 Z3152 127),(R Z4602 u38 38)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7304 u52 52),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2376,(R u127 Z3292 127),Z4882⟩,⟨⟨Z1241,Z7729,Z1241,Z1241⟩,Z2645,Z3680,(R Z5517 u90 90)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z6082 u44 44) u108 108),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1510,(R u106 Z2997 106),Z4322⟩,⟨⟨(R u15 Z634 15),Z6901,(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2025 u104 104),Z3203,Z4706⟩,⟨⟨(R Z964 u84 84),(R Z7350 u52 52),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u127 (R u79 Z2443 79) 127),Z3375,(R (R Z5103 u78 78) u90 90)⟩,⟨Z1301,(R u113 Z2733 113),Z3817,(R Z5577 u90 90)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z6610 u44 44) u108 108),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3056 127),(R Z4410 u90 90)⟩,⟨⟨(R u15 Z735 15),Z7176,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u106 Z2115 106),Z3228,(R Z4776 u84 84)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z7441 u52 52),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R u113 Z2528 113),Z3510,(R (R Z5162 u38 38) u78 78)⟩,⟨Z1376,(R u86 Z2788 86),Z3875,(R Z5654 u38 38)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z6751 u4 4),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1808,Z3112,Z4494⟩,⟨⟨(R u15 Z762 15),Z7236,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2326,(R u127 Z3256 127),Z4845⟩,⟨⟨(R Z1150 u24 24),Z7642,(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u113 Z2568 113),Z3591,(R (R Z5259 u38 38) u84 84)⟩,⟨Z1407,(R u127 Z2837 127),Z4034,(R Z5793 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5857,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,Z1491,(R u113 Z2947 113),(R Z4206 u84 84)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z6826 u4 4) u52 52),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,(R (R Z1971 u98 98) u104 104),(R u127 Z3163 127),(R Z4618 u38 38)⟩,⟨⟨(R Z887 u22 22),Z7324,(R Z887 u22 22),(R Z887 u22 22)⟩,Z2382,(R u127 Z3296 127),Z4896⟩,⟨Z1260,(R Z2695 u84 84),Z3739,(R Z5531 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6330 u44 44) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1519,(R u106 Z3008 106),Z4346⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z6921,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,(R u40 (R u36 Z2035 36) 40),Z3213,Z4722⟩,⟨⟨Z969,(R (R (R Z7389 u44 44) u52 52) u108 108),Z969,Z969⟩,(R Z2477 u44 44),Z3397,(R (R Z5113 u78 78) u90 90)⟩,⟨(R Z1314 u10 10),(R u113 Z2744 113),Z3830,(R Z5583 u90 90)⟩⟩,⟨⟨⟨(R u86 Z289 86),(R (R (R Z6678 u44 44) u52 52) u108 108),(R u86 Z289 86),(R u86 Z289 86)⟩,(R Z1628 u24 24),(R u127 Z3063 127),Z4422⟩,⟨⟨(R u79 Z744 79),Z7184,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 (R u74 Z2172 74) 106),(R u63 Z3235 63),Z4809⟩,⟨⟨(R u86 Z1110 86),(R Z7575 u52 52),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u113 Z2532 113),Z3536,(R Z5187 u78 78)⟩,⟨Z1389,Z2793,Z3881,(R Z5722 u38 38)⟩⟩,⟨⟨⟨(R u40 Z368 40),(R (R Z6761 u4 4) u52 52),(R u40 Z368 40),(R u40 Z368 40)⟩,(R Z1814 u100 100),(R Z3120 u108 108),Z4510⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z7245 u52 52),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2339,(R u127 Z3263 127),Z4855⟩,⟨⟨(R u88 Z1162 88),(R (R Z7680 u44 44) u108 108),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u113 Z2574 113),Z3615,(R (R Z5282 u38 38) u84 84)⟩,⟨Z1427,(R u127 Z2847 127),(R (R Z4122 u78 78) u84 84),(R Z5808 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5867,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1497,(R u113 Z2956 113),(R Z4230 u84 84)⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R (R (R Z6851 u4 4) u35 35) u44 44) u108 108),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,(R Z1975 u98 98),Z3175,Z4646⟩,⟨⟨Z922,Z7330,Z922,Z922⟩,(R u106 Z2391 106),(R u127 Z3300 127),Z4900⟩,⟨(R (R Z1286 u73 73) u90 90),(R (R Z2699 u84 84) u100 100),Z3760,(R Z5541 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6476 u44 44) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u86 Z1541 86),(R u63 Z3025 63),Z4362⟩,⟨⟨(R Z694 u10 10),(R Z6929 u52 52),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u40 Z2039 40),Z3219,(R Z4757 u78 78)⟩,⟨⟨Z1037,(R Z7396 u52 52),Z1037,Z1037⟩,(R Z2504 u104 104),Z3458,(R (R Z5129 u38 38) u78 78)⟩,⟨Z1357,(R (R Z2776 u22 22) u38 38),Z3858,Z5604⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z6686 u44 44) u108 108),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u88 Z1643 88),(R Z3094 u44 44),Z4450⟩,⟨⟨(R u79 Z749 79),Z7215,(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2236 u108 108),(R u63 Z3241 63),(R Z4818 u90 90)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z7584,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,(R u113 Z2538 113),Z3553,(R Z5218 u84 84)⟩,⟨Z1394,(R u86 Z2798 86),(R Z3982 u84 84),Z5738⟩⟩,⟨⟨⟨(R u88 Z391 88),(R (R (R Z6774 u4 4) u44 44) u108 108),(R u88 Z391 88),(R u88 Z391 88)⟩,(R (R Z1894 u33 33) u38 38),Z3124,Z4530⟩,⟨⟨(R u79 Z794 79),(R (R Z7286 u44 44) u108 108),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2345,(R u63 Z3268 63),(R Z4868 u38 38)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z7686 u52 52),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R u113 Z2622 113),Z3619,(R Z5305 u84 84)⟩,⟨Z1447,Z2859,(R Z4142 u78 78),(R Z5813 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5832,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,Z1470,(R u88 Z2903 88),(R Z4170 u78 78)⟩,⟨⟨(R u15 Z531 15),(R (R Z6790 u4 4) u52 52),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1918,(R u63 Z3137 63),Z4550⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7296,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2358,(R u63 Z3273 63),Z4879⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z7724 u44 44) u52 52) u108 108),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u113 Z2634 113),Z3641,(R Z5429 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z6011 u4 4) u44 44) u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1504,(R Z2989 u42 42),(R Z4250 u84 84)⟩,⟨⟨(R u15 Z620 15),(R (R Z6878 u4 4) u52 52),(R u15 Z620 15),(R u15 Z620 15)⟩,Z2016,Z3199,Z4694⟩,⟨⟨Z941,Z7342,Z941,Z941⟩,(R u63 (R u15 Z2420 15) 63),Z3325,(R (R Z5062 u78 78) u84 84)⟩,⟨Z1295,(R u113 Z2727 113),Z3810,(R Z5562 u90 90)⟩⟩,⟨⟨⟨Z244,(R (R (R Z6583 u35 35) u44 44) u108 108),Z244,Z244⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3049 127),(R (R Z4386 u38 38) u90 90)⟩,⟨⟨(R u15 Z728 15),Z6981,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u40 Z2050 40),Z3225,(R Z4767 u78 78)⟩,⟨⟨(R u86 Z1057 86),(R Z7431 u52 52),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u113 Z2525 113),Z3495,(R Z5147 u78 78)⟩,⟨Z1369,Z2782,Z3866,Z5647⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z6728 u4 4) u52 52),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u113 (R u65 Z1704 65) 113),Z3101,Z4470⟩,⟨⟨(R u79 Z757 79),(R (R Z7233 u44 44) u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2295,(R u127 Z3252 127),Z4827⟩,⟨⟨Z1141,(R (R Z7638 u44 44) u108 108),Z1141,Z1141⟩,(R u49 Z2548 49),Z3575,(R Z5236 u84 84)⟩,⟨Z1401,(R u63 Z2824 63),Z4006,Z5752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5853,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1480,(R u113 Z2940 113),(R Z4194 u84 84)⟩,⟨⟨(R u79 Z555 79),(R Z6817 u4 4),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1923,(R u127 Z3153 127),(R Z4606 u38 38)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7305,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2377,(R u127 Z3293 127),Z4890⟩,⟨⟨Z1242,(R (R (R (R Z7788 u35 35) u44 44) u52 52) u108 108),Z1242,Z1242⟩,Z2678,Z3686,(R Z5521 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R Z6214 u44 44) u108 108),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,Z1512,Z3002,Z4326⟩,⟨⟨(R u79 Z658 79),Z6905,(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z2027 u104 104),Z3208,Z4710⟩,⟨⟨(R Z965 u84 84),Z7351,(R Z965 u84 84),(R Z965 u84 84)⟩,(R u127 (R u79 Z2446 79) 127),Z3378,(R (R Z5104 u78 78) u90 90)⟩,⟨Z1303,(R u113 Z2738 113),Z3826,(R Z5579 u90 90)⟩⟩,⟨⟨⟨(R u86 Z276 86),(R (R Z6611 u44 44) u108 108),(R u86 Z276 86),(R u86 Z276 86)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3057 127),(R Z4414 u90 90)⟩,⟨⟨(R u15 Z741 15),Z7177,(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2135 u73 73),Z3229,(R Z4780 u84 84)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z7443,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R u113 Z2529 113),Z3517,(R (R Z5164 u38 38) u78 78)⟩,⟨Z1381,(R u86 Z2789 86),Z3878,Z5662⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6752 u4 4),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1809,Z3115,Z4498⟩,⟨⟨(R u15 Z766 15),Z7237,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2329,(R u127 Z3257 127),Z4846⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z7655 u35 35) u44 44) u108 108),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2569 113),Z3595,(R Z5266 u84 84)⟩,⟨Z1409,(R u127 Z2840 127),Z4038,(R Z5802 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5863,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,Z1494,(R u113 Z2952 113),(R Z4210 u84 84)⟩,⟨⟨(R u76 Z599 76),(R Z6828 u4 4),(R u76 Z599 76),(R u76 Z599 76)⟩,(R (R Z1972 u98 98) u104 104),(R u127 Z3164 127),Z4634⟩,⟨⟨(R Z889 u22 22),(R (R Z7327 u44 44) u108 108),(R Z889 u22 22),(R Z889 u22 22)⟩,(R u106 Z2385 106),(R u127 Z3297 127),Z4897⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z2696 u84 84) u100 100),Z3741,(R (R Z5533 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6430 u44 44) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u86 Z1528 86),(R Z3013 u90 90),Z4350⟩,⟨⟨Z680,Z6924,Z680,Z680⟩,(R u40 (R u36 Z2036 36) 40),Z3214,Z4726⟩,⟨⟨Z972,(R (R Z7390 u44 44) u108 108),Z972,Z972⟩,(R (R Z2501 u104 104) u108 108),Z3451,(R (R Z5114 u78 78) u90 90)⟩,⟨Z1341,(R u113 Z2745 113),Z3832,(R Z5584 u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R (R (R Z6679 u44 44) u52 52) u108 108),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,Z1629,Z3068,Z4426⟩,⟨⟨(R u79 Z745 79),(R Z7185 u52 52),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u106 (R u74 Z2181 74) 106),(R u63 Z3237 63),(R Z4813 u90 90)⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),Z7576,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,(R u113 Z2533 113),Z3538,(R Z5189 u78 78)⟩,⟨Z1390,(R u86 Z2794 86),Z3884,(R Z5723 u38 38)⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u24 24),(R Z6763 u4 4),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,(R Z1815 u100 100),(R Z3121 u108 108),(R Z4518 u38 38)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z7247,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2342,(R u63 Z3265 63),Z4856⟩,⟨⟨(R u88 Z1165 88),(R (R Z7681 u44 44) u108 108),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u113 Z2576 113),Z3616,(R (R Z5283 u38 38) u84 84)⟩,⟨(R u76 Z1430 76),(R u127 Z2849 127),(R Z4130 u78 78),(R Z5809 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5869,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1499,(R u113 Z2958 113),(R Z4234 u84 84)⟩,⟨⟨(R u76 Z608 76),(R (R (R Z6853 u4 4) u35 35) u52 52),(R u76 Z608 76),(R u76 Z608 76)⟩,(R (R Z1976 u98 98) u104 104),Z3177,Z4674⟩,⟨⟨Z923,Z7331,Z923,Z923⟩,(R Z2398 u78 78),Z3316,Z4901⟩,⟨Z1289,Z2700,Z3762,(R (R Z5555 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6482 u52 52),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1549 u78 78) u90 90),(R u63 Z3031 63),Z4366⟩,⟨⟨Z695,Z6935,Z695,Z695⟩,(R u40 Z2040 40),Z3220,(R (R Z4759 u38 38) u78 78)⟩,⟨⟨Z1038,Z7397,Z1038,Z1038⟩,(R (R Z2505 u104 104) u108 108),Z3460,(R Z5137 u78 78)⟩,⟨Z1361,(R (R Z2777 u22 22) u38 38),Z3860,Z5606⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6687 u44 44) u108 108),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u88 Z1647 88),(R (R Z3095 u44 44) u52 52),Z4454⟩,⟨⟨(R u79 Z750 79),Z7216,(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2237 u108 108),(R u63 Z3247 63),(R Z4822 u90 90)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z7586,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,(R u113 Z2540 113),Z3557,(R (R Z5222 u84 84) u90 90)⟩,⟨Z1395,(R u86 Z2799 86),Z3990,Z5743⟩⟩,⟨⟨⟨(R u88 Z393 88),(R (R Z6776 u4 4) u52 52),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1899,(R u63 Z3125 63),Z4534⟩,⟨⟨Z811,Z7289,Z811,Z811⟩,Z2347,(R u63 Z3269 63),(R Z4871 u38 38)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z7687,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R u113 Z2623 113),Z3620,(R Z5307 u84 84)⟩,⟨Z1452,(R (R Z2881 u24 24) u52 52),(R Z4146 u78 78),(R Z5815 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5833,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1471,(R Z2906 u104 104),(R Z4174 u78 78)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6806 u4 4),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1919,(R u63 Z3140 63),(R Z4590 u38 38)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7299,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2364,(R u63 Z3274 63),Z4880⟩,⟨⟨Z1235,(R (R Z7726 u44 44) u108 108),Z1235,Z1235⟩,(R u113 Z2635 113),Z3661,Z5503⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6012 u4 4) u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1506,Z2992,(R Z4314 u90 90)⟩,⟨⟨(R u15 Z621 15),(R (R Z6881 u4 4) u52 52),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2019,Z3200,Z4696⟩,⟨⟨Z960,Z7345,Z960,Z960⟩,(R u63 (R u15 Z2421 15) 63),Z3326,(R (R Z5071 u78 78) u84 84)⟩,⟨Z1297,(R u113 Z2731 113),Z3813,(R Z5563 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R Z6584 u35 35) u44 44) u108 108),Z247,Z247⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z3050 127),(R Z4402 u90 90)⟩,⟨⟨(R u15 Z730 15),Z7173,(R u15 Z730 15),(R u15 Z730 15)⟩,(R u106 Z2110 106),Z3226,(R Z4769 u84 84)⟩,⟨⟨Z1075,Z7436,Z1075,Z1075⟩,(R u113 Z2526 113),Z3496,(R (R Z5160 u38 38) u78 78)⟩,⟨Z1370,(R u86 Z2783 86),Z3873,Z5648⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z6730 u4 4),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u113 (R u65 Z1705 65) 113),Z3106,(R Z4478 u38 38)⟩,⟨⟨(R u15 Z760 15),Z7234,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2318,(R u127 Z3253 127),Z4834⟩,⟨⟨Z1142,Z7639,Z1142,Z1142⟩,(R u49 Z2550 49),Z3578,(R (R Z5238 u38 38) u84 84)⟩,⟨Z1403,(R u63 Z2826 63),(R Z4014 u38 38),(R Z5791 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5855,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1483,(R u113 Z2943 113),(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u79 Z557 79),(R (R Z6820 u4 4) u35 35),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1958,(R u127 Z3154 127),(R Z4610 u38 38)⟩,⟨⟨Z864,Z7320,Z864,Z864⟩,(R u106 Z2379 106),(R u127 Z3294 127),Z4894⟩,⟨⟨Z1247,(R (R (R Z7846 u44 44) u52 52) u108 108),Z1247,Z1247⟩,Z2684,Z3733,(R (R Z5523 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6215 u44 44) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1513,(R u106 Z3003 106),(R Z4334 u38 38)⟩,⟨⟨(R u79 Z659 79),Z6917,(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z2028 u104 104),Z3209,Z4714⟩,⟨⟨(R Z966 u84 84),Z7352,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u127 (R u79 Z2447 79) 127),Z3380,(R (R (R Z5106 u38 38) u78 78) u90 90)⟩,⟨Z1306,(R u113 Z2739 113),Z3827,(R Z5581 u90 90)⟩⟩,⟨⟨⟨Z277,(R (R Z6654 u44 44) u108 108),Z277,Z277⟩,Z1606,(R u127 Z3061 127),(R Z4416 u90 90)⟩,⟨⟨(R u79 Z742 79),Z7180,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2168 106),(R u63 Z3233 63),(R Z4781 u84 84)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z7567,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R u113 Z2530 113),Z3521,(R Z5178 u78 78)⟩,⟨Z1382,Z2791,Z3879,Z5702⟩⟩,⟨⟨⟨Z349,(R (R (R Z6759 u4 4) u44 44) u108 108),Z349,Z349⟩,(R Z1812 u100 100),(R Z3118 u108 108),Z4502⟩,⟨⟨(R u15 Z767 15),(R (R Z7243 u44 44) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2330,(R u127 Z3259 127),(R Z4850 u38 38)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7657 u35 35) u52 52),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2571 113),Z3613,(R Z5267 u84 84)⟩,⟨Z1412,(R u127 Z2841 127),Z4042,(R Z5803 u38 38)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5864,Z88,Z88⟩,Z1495,(R u113 Z2953 113),(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R (R Z6834 u4 4) u44 44) u108 108),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,(R (R Z1973 u98 98) u104 104),(R u127 Z3165 127),Z4638⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z7328,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,(R u106 Z2386 106),(R u127 Z3298 127),Z4898⟩,⟨(R Z1283 u90 90),(R (R Z2697 u84 84) u100 100),Z3756,(R Z5538 u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6450,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1530,Z3018,Z4354⟩,⟨⟨(R Z692 u10 10),(R (R Z6927 u44 44) u108 108),(R Z692 u10 10),(R Z692 u10 10)⟩,(R u40 (R u36 Z2037 36) 40),Z3215,Z4730⟩,⟨⟨(R (R Z991 u4 4) u24 24),Z7393,(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,(R (R Z2502 u104 104) u108 108),Z3452,(R Z5123 u78 78)⟩,⟨Z1355,Z2750,Z3849,(R Z5586 u90 90)⟩⟩,⟨⟨⟨Z300,(R (R Z6682 u44 44) u108 108),Z300,Z300⟩,(R Z1630 u24 24),Z3071,(R Z4434 u38 38)⟩,⟨⟨(R u79 Z747 79),Z7186,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R u63 Z3238 63),(R Z4815 u90 90)⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z7577,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,(R u113 Z2534 113),Z3540,(R Z5191 u78 78)⟩,⟨Z1392,(R u86 Z2795 86),Z3885,(R Z5724 u38 38)⟩⟩,⟨⟨⟨(R u88 Z382 88),(R Z6764 u4 4),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1871,(R Z3122 u108 108),(R Z4520 u38 38)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z7262 u35 35) u52 52),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2343,(R u63 Z3266 63),Z4857⟩,⟨⟨Z1181,Z7684,Z1181,Z1181⟩,(R Z2593 u98 98),Z3617,(R Z5288 u84 84)⟩,⟨(R u76 Z1439 76),(R u127 Z2850 127),(R (R Z4134 u78 78) u90 90),(R Z5810 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5870,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1500,Z2965,(R Z4238 u84 84)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z6855 u4 4) u35 35),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1977,Z3194,Z4678⟩,⟨⟨Z924,Z7332,Z924,Z924⟩,Z2401,Z3317,Z4902⟩,⟨Z1290,(R u49 Z2706 49),Z3763,(R (R Z5556 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6514 u44 44) u108 108),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u63 (R u15 Z1563 15) 63),(R u63 Z3036 63),(R Z4370 u90 90)⟩,⟨⟨(R Z696 u10 10),Z6959,(R Z696 u10 10),(R Z696 u10 10)⟩,(R u40 (R u36 Z2047 36) 40),Z3221,(R Z4763 u78 78)⟩,⟨⟨(R Z1046 u22 22),Z7412,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2510 49),Z3465,(R (R Z5139 u38 38) u78 78)⟩,⟨Z1363,(R (R Z2778 u22 22) u38 38),Z3861,(R Z5623 u38 38)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z6714 u4 4),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u88 Z1650 88),(R (R Z3096 u44 44) u52 52),Z4458⟩,⟨⟨(R u79 Z751 79),(R (R Z7222 u44 44) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2238 u108 108),(R u127 Z3248 127),(R Z4823 u90 90)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z7587,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,Z2541,Z3566,(R (R Z5224 u84 84) u90 90)⟩,⟨Z1396,Z2800,(R Z3994 u90 90),Z5747⟩⟩,⟨⟨⟨(R Z401 u104 104),(R Z6777 u4 4),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1900,(R u63 Z3126 63),Z4538⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7290 u52 52),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2348,(R u63 Z3270 63),(R Z4872 u38 38)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z7702 u35 35) u52 52),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R u113 Z2624 113),Z3632,(R Z5308 u84 84)⟩,⟨Z1464,Z2886,(R (R Z4154 u38 38) u78 78),(R Z5816 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17275 ok17275)
