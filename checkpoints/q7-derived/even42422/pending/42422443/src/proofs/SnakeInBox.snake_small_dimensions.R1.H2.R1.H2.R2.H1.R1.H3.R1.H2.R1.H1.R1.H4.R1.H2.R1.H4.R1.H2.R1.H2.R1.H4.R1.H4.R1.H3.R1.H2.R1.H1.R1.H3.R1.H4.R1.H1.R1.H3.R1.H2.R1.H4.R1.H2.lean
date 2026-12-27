import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s24576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863187500105782) (lf 57349) (lf 57349)) (node (lf 12550758539) (lf 837769591081353270) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 1099005865245966440) (lf 47834326425623) (lf 47834326425623)) (node (lf 974959) (lf 945863679390908484) (lf 974959) (lf 974959))) (node (node (lf 13624270987) (lf 783705503086870544) (lf 13624270987) (lf 13624270987)) (node (lf 134153036513428) (lf 9150566961834990714964) (lf 134153036513428) (lf 134153036513428)) (node (lf 7852564549) (lf 8560172037099036901396) (lf 7852564549) (lf 7852564549)) (lf 3162419)) (node (node (lf 3691192343) (lf 963862685005709336) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 1098983322371915796) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 9002812839971183280166) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 104463940632718) (lf 981870486714122268) (lf 104463940632718) (lf 104463940632718)) (node (lf 7315431437) (lf 945860937054306354) (lf 7315431437) (lf 7315431437)) (node (lf 7986798679) (lf 1098989367538040880) (lf 7986798679) (lf 7986798679)) (lf 107214597963800))) (node (node (node (lf 1204363) (lf 1080971125435793466) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 9150666024534118629430) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794139) (lf 828739302619283468) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 9003056051943247773766) (lf 3162371) (lf 3162371))) (node (node (lf 3154255887) (lf 7895909104260166680592) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 12818571344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257863) (lf 909818389160312868) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 1269787) (lf 1080963973643681816) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 127556167467044) (lf 1630403) (lf 1630403)) (node (lf 62129454063665) (lf 91266713518118) (lf 62129454063665) (lf 62129454063665)) (lf 3506545)) (node (node (lf 1315106069458231330) (lf 7822203205952626606120) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 130855776895118) (lf 1044940129527726140) (lf 130855776895118) (lf 130855776895118)) (node (lf 13872496543863466164280) (lf 97863783284786) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 138551552344088))) (node (node (node (lf 13221666949) (lf 954876383787122766) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688721) (lf 1080977167783411784) (lf 62125695688721) (lf 62125695688721)) (node (lf 778331) (lf 1098955282677628940) (lf 778331) (lf 778331)) (node (lf 3522841) (lf 1098993765584830546) (lf 3522841) (lf 3522841))) (node (node (lf 82209907429036952849072140) (lf 837748700360425488) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33539064487979) (lf 891789698409218060) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807751488355205487820872) (lf 1044936275599491108) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424585)) (node (node (lf 33537319477269) (lf 1080977167783411736) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023109831) (lf 105014769352746) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332403) (lf 9002893906963499352106) (lf 8255332403) (lf 8255332403)) (lf 3391869)) (node (node (lf 127005875314855) (lf 1134999473396187176) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 909835989198389318) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599027) (lf 909828287046959160) (lf 16980599027) (lf 16980599027)) (lf 1116999920441557020))) (node (node (node (lf 11342585989) (lf 981902379597906006) (lf 11342585989) (lf 11342585989)) (node (lf 102816619585683) (lf 1135043453861691464) (lf 102816619585683) (lf 102816619585683)) (node (lf 1892547) (lf 1044916484390125588) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 14161240211) (lf 9298122862643030704144) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 860285395295158292) (lf 1548349) (lf 1548349)) (node (lf 7315742795) (lf 127550328799268) (lf 7315742795) (lf 7315742795)) (lf 3391829)) (node (node (lf 270363) (lf 756690504137375772) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 108858027065392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724918087124272316500) (lf 1044936275599491120) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 783715955024183312)) (node (node (lf 57728185999397) (lf 963865983540854830) (lf 57728185999397) (lf 57728185999397)) (node (lf 1531287650685304852) (lf 111057922941002) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14020102025499227619436) (lf 8560181066288524214332) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 927848737299611694)))) (node (node (node (node (lf 155655) (lf 981891933365026870) (lf 155655) (lf 155655)) (node (lf 8633913991695749628042) (lf 963870381587365942) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 666609716033650700) (lf 14430134471) (lf 14430134471)) (node (lf 2056431) (lf 9002956971651933814852) (lf 2056431) (lf 2056431))) (node (node (lf 1155085) (lf 927820693310210064) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 8855419057754612645974) (lf 65424767508531) (lf 65424767508531)) (node (lf 15638241477) (lf 8560181044298291658772) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 12282159251) (lf 95662343831576) (lf 12282159251) (lf 12282159251)) (node (lf 3825606689) (lf 105015306240036) (lf 3825606689) (lf 3825606689)) (node (lf 16175194287) (lf 828753598149492774) (lf 16175194287) (lf 16175194287)) (lf 3342691)) (node (node (lf 2214797329) (lf 7822347314543632957468) (lf 2214797329) (lf 2214797329)) (node (lf 61028331806791) (lf 882810542673657912) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712130791) (lf 134148203872304) (lf 16712130791) (lf 16712130791)) (lf 113260637044760))) (node (node (node (lf 1597587) (lf 116561319460936) (lf 1597587) (lf 1597587)) (node (lf 11142328842871013457934) (lf 1116994970222919738) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698569931) (lf 7748515293456293724172) (lf 14698569931) (lf 14698569931)) (node (lf 3285391) (lf 111057922818122) (lf 3285391) (lf 3285391))) (node (node (lf 9731956871) (lf 6715398548333900709904) (lf 9731956871) (lf 9731956871)) (node (lf 8120639543) (lf 860268902083624972) (lf 8120639543) (lf 8120639543)) (node (lf 16577781959) (lf 101158828245028) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 1080966172666970136) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5704851525) (lf 860280998456541222) (lf 5704851525) (lf 5704851525)) (node (lf 111225898279995991730552880) (lf 891806189405732906) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309941)) (node (node (lf 1368103) (lf 7600878305864728363048) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 909834889686761540) (lf 7583965263) (lf 7583965263)) (node (lf 16712130793) (lf 1098976173398786098) (lf 16712130793) (lf 16712130793)) (lf 819744752848519196))) (node (node (node (lf 4765048839) (lf 1080977171206242382) (lf 4765048839) (lf 4765048839)) (node (lf 11216124826914795094032) (lf 1080980466318344264) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 942181) (lf 945837291111481364) (lf 942181) (lf 942181)) (lf 3440925)) (node (node (lf 1204243) (lf 981863889644355600) (lf 1204243) (lf 1204243)) (node (lf 11585104750433446281242) (lf 945860934504169484) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 136905372803303) (lf 891820483057057828) (lf 136905372803303) (lf 136905372803303)) (lf 3359055)) (node (node (lf 10478020867438799962132) (lf 1080980466318344216) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1035945575395639430) (lf 891817740988891178) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 93465736773674) (lf 16443662547) (lf 16443662547)) (lf 3506557)) (node (node (lf 8486322024707362447522) (lf 7896161319033439420456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222074355730) (lf 1044943978019749958) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315739) (lf 8560235107285029503032) (lf 16846315739) (lf 16846315739)) (lf 878301994170105896))) (node (node (node (lf 11275387012) (lf 1080983768276009050) (lf 11275387012) (lf 11275387012)) (node (lf 12416606357) (lf 9298113889528636407886) (lf 12416606357) (lf 12416606357)) (node (lf 1925283) (lf 9002812830075578630164) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 15944596496389) (lf 9298239956233342550032) (lf 15944596496389) (lf 15944596496389)) (node (lf 8389107741) (lf 882786897200971796) (lf 8389107741) (lf 8389107741)) (node (lf 16040943787) (lf 765703201487142950) (lf 16040943787) (lf 16040943787)) (lf 3408215)) (node (node (lf 221207) (lf 9297915703657241051164) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 115461539381296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712114419) (lf 103361341259824) (lf 16712114419) (lf 16712114419)) (lf 927848735286345744)) (node (node (lf 15637881001) (lf 1135002771931070510) (lf 15637881001) (lf 15637881001)) (node (lf 16443416787) (lf 127550328922192) (lf 16443416787) (lf 16443416787)) (node (lf 14020088513050675347516) (lf 9002956967253887303740) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 963877534318641198)))) (node (node (node (node (lf 1138821) (lf 1135007172595253302) (lf 1138821) (lf 1138821)) (node (lf 1392780) (lf 1135007169977581622) (lf 1392780) (lf 1392780)) (node (lf 14430036119) (lf 747674511205515276) (lf 14430036119) (lf 14430036119)) (node (lf 1958079) (lf 909835981749305414) (lf 1958079) (lf 1958079))) (node (node (lf 10537246859) (lf 1080943082922508304) (lf 10537246859) (lf 10537246859)) (node (lf 11437512781245968597014) (lf 9298239996915272777818) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7986815079) (lf 909808495837659156) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 14429905047) (lf 1080959575597105176) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253529661472) (lf 107764957872164) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040911023) (lf 882796793678037030) (lf 16040911023) (lf 16040911023)) (lf 3244397)) (node (node (lf 303139) (lf 8855392004271011168284) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465358) (lf 945860937456959544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781975) (lf 828760193340211250) (lf 16577781975) (lf 16577781975)) (lf 117658683621400))) (node (node (node (lf 2483200005) (lf 131948912115747) (lf 2483200005) (lf 2483200005)) (node (lf 855780147877691534) (lf 8855392020763685584954) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1126020317460381850) (lf 909804095912099852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490065) (lf 1098989367538319434) (lf 3490065) (lf 3490065))) (node (node (lf 13892706443) (lf 7895990169053459496976) (lf 13892706443) (lf 13892706443)) (node (lf 8120639513) (lf 860280996711710732) (lf 8120639513) (lf 8120639513)) (node (lf 62129454243913) (lf 5369102372) (lf 62129454243913) (lf 62129454243913)) (lf 3293509)) (node (node (lf 12550627475) (lf 117653516124184) (lf 12550627475) (lf 12550627475)) (node (lf 125357547602052) (lf 882810541465698342) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974510) (lf 7231925411090868355114) (lf 1974510) (lf 1974510)) (lf 3408249)) (node (node (lf 88858040197222780681601030) (lf 837761894499958824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965257) (lf 945863686705791044) (lf 7583965257) (lf 7583965257)) (node (lf 16712114361) (lf 7748515317645549535288) (lf 16712114361) (lf 16712114361)) (lf 107212853280796))) (node (node (node (lf 1368199) (lf 1135020366734786638) (lf 1368199) (lf 1368199)) (node (lf 11289668611578869858322) (lf 1080981565829988424) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 106994141370981130044981282) (lf 747678907372978196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 5570453523) (lf 8855364976076177129488) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 76973062479884) (lf 138001394393259) (lf 138001394393259)) (node (lf 136904835899561) (lf 1044942872669356068) (lf 136904835899561) (lf 136904835899561)) (lf 3539279)) (node (node (lf 86322065875085) (lf 1080983764853276696) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 1044940128319766570) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846315699) (lf 97861903990832) (lf 16846315699) (lf 16846315699)) (lf 3408255)) (node (node (lf 26940786663461) (lf 7896026214343152943150) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929188018558074372242) (lf 1098987173548294214) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846119099) (lf 7453367414664683094076) (lf 16846119099) (lf 16846119099)) (lf 1135014319756378152))) (node (node (node (lf 2885787659) (lf 1117012567442522202) (lf 2885787659) (lf 2885787659)) (node (lf 16443138197) (lf 9298122896727891165262) (lf 16443138197) (lf 16443138197)) (node (lf 1876069) (lf 7748461254658811691028) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 10182981044251920580612) (lf 954848888546885656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 105013293219860) (lf 16980091067) (lf 16980091067)) (node (lf 1126030764498567338) (lf 891803990382477350) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391835)) (node (node (lf 778263) (lf 9150368772665060474908) (lf 778263) (lf 778263)) (node (lf 7315529803) (lf 134153237332016) (lf 7315529803) (lf 7315529803)) (node (lf 16712114405) (lf 945863679390810160) (lf 16712114405) (lf 16712114405)) (lf 981891930814890000)) (node (node (lf 58827831894059) (lf 9150539919346505515054) (lf 58827831894059) (lf 58827831894059)) (node (lf 2007253) (lf 134148203995216) (lf 2007253) (lf 2007253)) (node (lf 139105000128700) (lf 7748524331441874059332) (lf 139105000128700) (lf 139105000128700)) (lf 1080971124630487086)))) (node (node (node (node (lf 1138823) (lf 954870335869190202) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 9298113876334496874550) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 6789203536828359393292) (lf 16711868629) (lf 16711868629)) (node (lf 1056893) (lf 1044943972181082182) (lf 1056893) (lf 1056893))) (node (node (lf 702640716170477700) (lf 6862891436130552741904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010591510958326464662) (lf 105014769737770) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986798631) (lf 1044916484659019796) (lf 7986798631) (lf 7986798631)) (lf 3277117)) (node (node (lf 10330428900450345598996) (lf 100060390408216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 12818448420) (lf 581699) (lf 581699)) (node (lf 62129722695761) (lf 8560199068592405823526) (lf 62129722695761) (lf 62129722695761)) (lf 3408241)) (node (node (lf 1368227) (lf 9150666010240467468316) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 882808887433527356) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926621122665) (lf 9002902918560800620594) (lf 70926621122665) (lf 70926621122665)) (lf 131954482479128))) (node (node (node (lf 1220741) (lf 136350381572168) (lf 1220741) (lf 1220741)) (node (lf 8781505959233624260750) (lf 9298239979323086733370) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2072789) (lf 9002920912068589207564) (lf 2072789) (lf 2072789)) (node (lf 3375385) (lf 127550597431376) (lf 3375385) (lf 3375385))) (node (node (lf 1187857) (lf 9297942718657935556624) (lf 1187857) (lf 1187857)) (node (lf 136901614297257) (lf 860290892316508172) (lf 136901614297257) (lf 136901614297257)) (node (lf 62129454227529) (lf 134148203610148) (lf 62129454227529) (lf 62129454227529)) (lf 3227975)) (node (node (lf 14698373275) (lf 138546787188760) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 945860936248999974) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986913395) (lf 828755795293700138) (lf 7986913395) (lf 7986913395)) (lf 3539321)) (node (node (lf 100617059377319) (lf 927833887450136616) (lf 100617059377319) (lf 100617059377319)) (node (lf 12396716465226540187664) (lf 107764958199876) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389615731) (lf 891813886658396216) (lf 8389615731) (lf 8389615731)) (lf 963877533110681628))) (node (node (node (lf 11208417415) (lf 1080980469741125716) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 1117012562409111624) (lf 12282388627) (lf 12282388627)) (node (lf 1876163) (lf 765693305882492948) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 14161191059) (lf 9298113855443775946768) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 860278798225293332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117020816129425576) (lf 1044943972181000228) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195219)) (node (node (lf 10537312397) (lf 1135043453861691416) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 105015708942384) (lf 1663051) (lf 1663051)) (node (lf 66528306159701) (lf 1098976173398310960) (lf 66528306159701) (lf 66528306159701)) (lf 95668450910254)) (node (node (lf 57727649128487) (lf 7822257252446690033710) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 945866978798223434) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732019261) (lf 882808888305942588) (lf 68727732019261) (lf 68727732019261)) (lf 878304193596047406))) (node (node (node (lf 10403029131) (lf 1135039058432458864) (lf 10403029131) (lf 10403029131)) (node (lf 16443220117) (lf 9298239990318203011150) (lf 16443220117) (lf 16443220117)) (node (lf 7047258149) (lf 9002857866071852417044) (lf 7047258149) (lf 7047258149)) (lf 3178801)) (node (node (lf 10537312389) (lf 819747494782369816) (lf 10537312389) (lf 10537312389)) (node (lf 2072765) (lf 1044940126843371540) (lf 2072765) (lf 2072765)) (node (lf 13429788193594314408036) (lf 91266713255974) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539291)) (node (node (lf 1564827) (lf 7822257242551085383708) (lf 1564827) (lf 1564827)) (node (lf 7315480589) (lf 891817741525762098) (lf 7315480589) (lf 7315480589)) (node (lf 9298276040563618513108) (lf 1044943972181000240) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107213658325016)) (node (node (lf 10994736881380117200906) (lf 9150566940944269787182) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443416725) (lf 115455969452114) (lf 16443416725) (lf 16443416725)) (node (lf 1056863) (lf 909834882237677636) (lf 1056863) (lf 1056863)) (lf 1135014320159031342))))) (node (node (node (node (node (lf 90117) (lf 954870335600754742) (lf 90117) (lf 90117)) (node (lf 15772115115) (lf 7822257256844736544822) (lf 15772115115) (lf 15772115115)) (node (lf 12617996332616565440534) (lf 134153237332076) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 974943) (lf 1044942872669454404) (lf 974943) (lf 974943))) (node (node (lf 11476885643) (lf 819734300642705424) (lf 11476885643) (lf 11476885643)) (node (lf 134153036562580) (lf 9150666041026793046100) (lf 134153036562580) (lf 134153036562580)) (node (lf 7852564517) (lf 882786898073387028) (lf 7852564517) (lf 7852564517)) (lf 3195187)) (node (node (lf 5838675991) (lf 1080956277062172696) (lf 5838675991) (lf 5838675991)) (node (lf 4094107697) (lf 105014500835364) (lf 4094107697) (lf 4094107697)) (node (lf 16175194347) (lf 7231952430489609371686) (lf 16175194347) (lf 16175194347)) (lf 3228003)) (node (node (lf 2214830105) (lf 1080949679992668188) (lf 2214830105) (lf 2214830105)) (node (lf 1495254455284170764) (lf 1044940128856637490) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 7986798647) (lf 115454224498736) (lf 7986798647) (lf 7986798647)) (lf 107214866432024))) (node (node (node (lf 1335435) (lf 1116999922454822970) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 9298276005921082507318) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626072694859) (lf 828739304498331660) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 1098987168515063878) (lf 3187075) (lf 3187075))) (node (node (lf 5301739535) (lf 8855139796094808195088) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 115461539487826) (lf 1515577) (lf 1515577)) (node (lf 15638257831) (lf 91264834125860) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 3959660571) (lf 1116992771199516696) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 12818677796) (lf 1663171) (lf 1663171)) (node (lf 111225898279995991999184976) (lf 1098969576328790054) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539313)) (node (node (lf 10773348921001831055364) (lf 8855220874082240544808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130855776862350) (lf 105015977803836) (lf 130855776862350) (lf 130855776862350)) (node (lf 13872528070710259417144) (lf 1098976173398556722) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878294296783290396))) (node (node (node (lf 1105927) (lf 963883580894396494) (lf 1105927) (lf 1105927)) (node (lf 3288670225) (lf 1117005965339246664) (lf 3288670225) (lf 3288670225)) (node (lf 778327) (lf 1044912086612508684) (lf 778327) (lf 778327)) (node (lf 3277083) (lf 1099005860212736104) (lf 3277083) (lf 3277083))) (node (node (lf 10035389090458612408334) (lf 8855274904083629555728) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 32439015923739) (lf 909832137485139980) (lf 32439015923739) (lf 32439015923739)) (node (lf 108807751488355205487820840) (lf 101162317971492) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3539273)) (node (node (lf 33537050976269) (lf 1117005965339246616) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 860285396771553322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7718199347) (lf 891806190077001770) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 127005875364007) (lf 7822347321140702724136) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 108864469598278) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599019) (lf 945857082321141816) (lf 16980599019) (lf 16980599019)) (lf 1135014318951071772))) (node (node (node (lf 92368641507460) (lf 1080981571400237142) (lf 92368641507460) (lf 92368641507460)) (node (lf 133602945163411) (lf 7896161339924160348238) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892515) (lf 81371108605972) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 14161436819) (lf 8855419019271705673744) (lf 14161436819) (lf 14161436819)) (node (lf 4094124061) (lf 860288693830090772) (lf 4094124061) (lf 4094124061)) (node (lf 7315742763) (lf 7248412708) (lf 7315742763) (lf 7315742763)) (lf 3424597)) (node (node (lf 270359) (lf 7600815248872875294748) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 111063492804656) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936101522781798484) (lf 101162317971504) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878297594512916496)) (node (node (lf 57728186064937) (lf 981880382318772270) (lf 57728186064937) (lf 57728186064937)) (node (lf 1531287650685190164) (lf 115461539381328) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 114852675792889672658419772) (lf 909830484191166524) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 954858789453594670)))) (node (node (node (node (lf 155659) (lf 1080971125167358006) (lf 155659) (lf 155659)) (node (lf 12684976269) (lf 981884780365283382) (lf 12684976269) (lf 12684976269)) (node (lf 16577650899) (lf 828739301008506892) (lf 16577650899) (lf 16577650899)) (node (lf 2056383) (lf 1044942872938086468) (lf 2056383) (lf 2056383))) (node (node (lf 1946296333) (lf 954842291477086224) (lf 1946296333) (lf 1946296333)) (node (lf 30239992635415) (lf 9150566962934502342742) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443547845) (lf 9002902902068126203924) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 14429642899) (lf 954858784151683096) (lf 14429642899) (lf 14429642899)) (node (lf 1441184869865881632) (lf 97862910623780) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16040943823) (lf 882796791798988838) (lf 16040943823) (lf 16040943823)) (lf 3178857)) (node (node (lf 270361) (lf 7896134290838605381660) (lf 270361) (lf 270361)) (node (lf 61028197556295) (lf 891813887665029176) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130743) (lf 1044950569250865200) (lf 16712130743) (lf 16712130743)) (lf 113262784528408))) (node (node (node (lf 7158066364012550996100) (lf 117658683621448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842871013425166) (lf 1135009369000837178) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14698569883) (lf 8560172032700990390284) (lf 14698569883) (lf 14698569883)) (node (lf 3293443) (lf 1098989367538090058) (lf 3293443) (lf 3293443))) (node (node (lf 11745239183) (lf 6862972500923845558288) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 666609717040283660) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577781927) (lf 107756703318052) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 10537361547) (lf 1116994970222805016) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 860285396503117862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 111225898279994892218925104) (lf 945849385739485226) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342709)) (node (node (lf 30239724216359) (lf 7822239234749645635624) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465169) (lf 909834883244310596) (lf 5436465169) (lf 5436465169)) (node (lf 16712130745) (lf 7305793459875714990136) (lf 16712130745) (lf 16712130745)) (lf 878301993364799516))) (node (node (node (lf 9666409167489918418951) (lf 1080977173353726030) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1466419) (lf 1117009263874179144) (lf 1466419) (lf 1466419)) (node (lf 876647) (lf 1098959680723779604) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 3422724115) (lf 1080943082922901520) (lf 3422724115) (lf 3422724115)) (node (lf 11585104750433446215706) (lf 945832893937762316) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 136904835915945) (lf 909834881834975268) (lf 136904835915945) (lf 136904835915945)) (lf 3408207)) (node (node (lf 10478020867438799962124) (lf 1117009263874179096) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 44535120453701) (lf 909832139498405930) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443662515) (lf 1098971775352045610) (lf 16443662515) (lf 16443662515)) (lf 3539325)) (node (node (lf 8486285992611741450374) (lf 8855392010868080934952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605092909203) (lf 1044943972181205062) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315707) (lf 9002956965054864048184) (lf 16846315707) (lf 16846315707)) (lf 107213658587176))) (node (node (node (lf 11275468934) (lf 1080983770423492698) (lf 11275468934) (lf 11275468934)) (node (lf 16443187379) (lf 8043744299713359953998) (lf 16443187379) (lf 16443187379)) (node (lf 1990851) (lf 7231952420594004721684) (lf 1990851) (lf 1990851)) (lf 3309863)) (node (node (lf 46731190542357) (lf 783712100156669976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656064114716) (lf 891817739512496148) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16846250187) (lf 801731996492890150) (lf 16846250187) (lf 16846250187)) (lf 3424599)) (node (node (lf 221199) (lf 783712101901647900) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 127556167467056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980549875) (lf 891820483057057840) (lf 16980549875) (lf 16980549875)) (lf 954852740864573456)) (node (node (lf 127555698237606) (lf 7822347324439237607470) (lf 127555698237606) (lf 127555698237606)) (node (lf 16443416787) (lf 12818677840) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025498824900668) (lf 1044938474891575356) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 981880387217866798)))) (node (node (node (node (lf 1204357) (lf 1135014320695902262) (lf 1204357) (lf 1204357)) (node (lf 12617859212) (lf 9150512902146787754038) (lf 12617859212) (lf 12617859212)) (node (lf 16577650839) (lf 882782497342357516) (lf 16577650839) (lf 16577650839)) (node (lf 137455464202430) (lf 7748542346939895201862) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 9731940485) (lf 1116971880478343184) (lf 9731940485) (lf 9731940485)) (node (lf 101717107859607) (lf 105012756471820) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274567) (lf 9002920916466635718676) (lf 7047274567) (lf 7047274567)) (lf 3440955)) (node (node (lf 963870385950048390) (lf 1116988373152940056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441222253261226016) (lf 107758515421220) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040714415) (lf 891803991053746214) (lf 16040714415) (lf 16040714415)) (lf 3309933)) (node (node (lf 319523) (lf 9298113862040845713436) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 1044940129259290680) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781943) (lf 7305793456577180106802) (lf 16577781943) (lf 16577781943)) (lf 117660831105048))) (node (node (node (lf 4630683653) (lf 131952334995528) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 9150539925943575281722) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794261) (lf 7748542315054057996300) (lf 1794261) (lf 1794261)) (node (lf 3522833) (lf 1044950569250865232) (lf 3522833) (lf 3522833))) (node (node (lf 11745222791) (lf 8043564121643404345360) (lf 11745222791) (lf 11745222791)) (node (lf 66524279021593) (lf 105012756086796) (lf 66524279021593) (lf 66524279021593)) (node (lf 66527500755017) (lf 115454224236580) (lf 66527500755017) (lf 66527500755017)) (lf 3342661)) (node (node (lf 14698111123) (lf 119852807815192) (lf 14698111123) (lf 14698111123)) (node (lf 1026937276495052932) (lf 909832139229970470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175186152) (lf 801734197529428010) (lf 16175186152) (lf 16175186152)) (lf 3424633)) (node (node (lf 88859811120685952419553314) (lf 7600896320263237877800) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436416017) (lf 945863680263340100) (lf 5436416017) (lf 5436416017)) (node (lf 16712016057) (lf 8560172056890246201400) (lf 16712016057) (lf 16712016057)) (lf 927831143905607708))) (node (node (node (lf 1630343) (lf 1135020368882270286) (lf 1630343) (lf 1630343)) (node (lf 11289920813158002606098) (lf 1117010363385823304) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892581) (lf 747678909252026388) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 10134659219) (lf 7896161305839299887120) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 1098983321835044876) (lf 102816351084699) (lf 102816351084699)) (node (lf 136905372803241) (lf 107759387836452) (lf 136905372803241) (lf 136905372803241)) (lf 3211601)) (node (node (lf 10537361557) (lf 1117012562409111576) (lf 10537361557) (lf 10537361557)) (node (lf 1477224663142154308) (lf 105014769844266) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16309182643) (lf 945853783786012720) (lf 16309182643) (lf 16309182643)) (lf 3441023)) (node (node (lf 31338833174565) (lf 8855256906177794457646) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206032956583854226) (lf 111063492853834) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298289549712696230074) (lf 882808886426894396) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819750800632234030))) (node (node (node (lf 2885902347) (lf 1135026965952036954) (lf 2885902347) (lf 2885902347)) (node (lf 12685090965) (lf 8855419053356566134862) (lf 12685090965) (lf 12685090965)) (node (lf 7315726437) (lf 8560117993903508357140) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 10182981046450943836164) (lf 1080949679992307736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 81370236452884) (lf 12685107357) (lf 12685107357)) (node (lf 7584194667) (lf 91264834207782) (lf 7584194667) (lf 7584194667)) (lf 3440987)) (node (node (lf 10551960966120767406094) (lf 7822239228152575868956) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5436432397) (lf 860288695843356722) (lf 5436432397) (lf 5436432397)) (node (lf 16712114389) (lf 1044942872669356080) (lf 16712114389) (lf 16712114389)) (lf 1080971122617221136)) (node (node (lf 10994520702000933650442) (lf 9298113871936450363438) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1745045) (lf 1044950575089516626) (lf 1745045) (lf 1745045)) (node (lf 1056891) (lf 8560181070686570725444) (lf 1056891) (lf 1056891)) (lf 1116988376039227438)))) (node (node (node (node (lf 1204359) (lf 963877535123947578) (lf 1204359) (lf 1204359)) (node (lf 26941189349415) (lf 8855401025763917086774) (lf 26941189349415) (lf 26941189349415)) (node (lf 2040023) (lf 801717704855011340) (lf 2040023) (lf 2040023)) (node (lf 8658034801) (lf 108858899562566) (lf 8658034801) (lf 8658034801))) (node (node (lf 1171471) (lf 702640711539064848) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 105015306608690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6912794663) (lf 91262686642212) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 1261038683667218452) (lf 927841584031383576) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 614467) (lf 6375997476) (lf 614467) (lf 614467)) (node (lf 62129722695729) (lf 909818391442309158) (lf 62129722695729) (lf 62129722695729)) (lf 3441009)) (node (node (lf 1400995) (lf 9298239962830412316700) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 105015977574460) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306077753) (lf 909824986633027634) (lf 66528306077753) (lf 66528306077753)) (lf 136350381572120))) (node (node (node (lf 1613957) (lf 136352529055816) (lf 1613957) (lf 1613957)) (node (lf 3288719401) (lf 954876376337989704) (lf 3288719401) (lf 3288719401)) (node (lf 1745053) (lf 945832893065330700) (lf 1745053) (lf 1745053)) (node (lf 3408153) (lf 1099005860212703312) (lf 3408153) (lf 3408153))) (node (node (lf 26939175854093) (lf 819734301850910736) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622825) (lf 882810539720867852) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642313) (lf 1098976173398310948) (lf 66528037642313) (lf 66528037642313)) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 954876376337989656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 1044940128051331110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852679251) (lf 882798990822244394) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 96218610196615) (lf 954855485617012776) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 107759388057668) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 7748524324844804292664) (lf 8389615707) (lf 8389615707)) (lf 981891931620196380))) (node (node (node (lf 13355901063) (lf 1080980471888609364) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 1135026961187029064) (lf 16308953267) (lf 16308953267)) (node (lf 1876131) (lf 828743699055116308) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 12013723795) (lf 8043744265628499492880) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 747678908379611156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117024664621465768) (lf 111056043720740) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3277139)) (node (node (lf 12684861589) (lf 6420223628153316507676) (lf 12684861589) (lf 12684861589)) (node (lf 6107553867) (lf 107764957872176) (lf 6107553867) (lf 6107553867)) (node (lf 68727597867093) (lf 882806686598234160) (lf 68727597867093) (lf 68727597867093)) (lf 107214597963811)) (node (node (lf 57728185999399) (lf 8855274920576303972398) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158293) (lf 1044946177043005514) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889558125) (lf 9002893916859104002108) (lf 70926889558125) (lf 70926889558125)) (lf 95668450951214))) (node (node (node (lf 11476770955) (lf 1135039060579942512) (lf 11476770955) (lf 11476770955)) (node (lf 103366442500244) (lf 9298276019115222040654) (lf 103366442500244) (lf 103366442500244)) (node (lf 7852630117) (lf 7305793440084505690132) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 14295474325) (lf 92363808899096) (lf 14295474325) (lf 14295474325)) (node (lf 16980091037) (lf 1044916484390510612) (lf 16980091037) (lf 16980091037)) (node (lf 1957999) (lf 7231925408891845099558) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 1237135) (lf 8855274910680699322396) (lf 1237135) (lf 1237135)) (node (lf 7315529797) (lf 909832140035276850) (lf 7315529797) (lf 7315529797)) (node (lf 8121147479) (lf 1098987168514752560) (lf 8121147479) (lf 8121147479)) (lf 95668450738200)) (node (node (lf 12550791339) (lf 9150666020136072118318) (lf 12550791339) (lf 12550791339)) (node (lf 14295802005) (lf 1098993770618060882) (lf 14295802005) (lf 14295802005)) (node (lf 1007735) (lf 8560199085085080240196) (lf 1007735) (lf 1007735)) (lf 878304194132918326))))) (node (node (node (node (node (lf 286725) (lf 963870386754863158) (lf 286725) (lf 286725)) (node (lf 15771984011) (lf 8855274924974350483510) (lf 15771984011) (lf 15771984011)) (node (lf 12618104422856248672278) (lf 134148204101727) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093889000144529899614) (lf 107759387934788) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 13624369291) (lf 837748699420622864) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 9298239993616737894484) (lf 1499191) (lf 1499191)) (node (lf 6778560549) (lf 891794095449096212) (lf 6778560549) (lf 6778560549)) (lf 3326259)) (node (node (lf 3691175943) (lf 1116985074618007576) (lf 3691175943) (lf 3691175943)) (node (lf 4094042145) (lf 105014769303588) (lf 4094042145) (lf 4094042145)) (node (lf 16175194343) (lf 828753596270444582) (lf 16175194343) (lf 16175194343)) (lf 3260771)) (node (node (lf 2214830097) (lf 1116978477548503068) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 105015306715186) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 127550328799280) (lf 7986667575) (lf 7986667575)) (lf 10939334680))) (node (node (node (lf 1597579) (lf 1135014320964337722) (lf 1597579) (lf 1597579)) (node (lf 11142049619144025096206) (lf 954865381221662778) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12765696389844703002650) (lf 7453367388276404027404) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3219847) (lf 945866977925791818) (lf 3219847) (lf 3219847))) (node (node (lf 5301985295) (lf 756683907067609104) (lf 5301985295) (lf 5301985295)) (node (lf 3825655849) (lf 127556167467103) (lf 3825655849) (lf 3825655849)) (node (lf 16040911047) (lf 1044926379994693668) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 6107144219) (lf 1135007169977434136) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 7248535588) (lf 1728707) (lf 1728707)) (node (lf 111225344864161882050265136) (lf 8560235097389424853030) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178869)) (node (node (lf 10773348921001831055364) (lf 9150368779262130241576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071970524325265550) (lf 891820491177246788) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872528070710125199416) (lf 1044932977333436466) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 783715955829489692))) (node (node (node (lf 2617368583) (lf 963883583041880142) (lf 2617368583) (lf 2617368583)) (node (lf 7583703081) (lf 963886874261880904) (lf 7583703081) (lf 7583703081)) (node (lf 778319) (lf 81367081975828) (lf 778319) (lf 778319)) (lf 3375389)) (node (node (lf 9731956877) (lf 927820693310603280) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949035) (lf 909804096918732812) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807456308923179341512744) (lf 909830483788398628) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162443)) (node (node (lf 85835946946058649289785356) (lf 1135020364117164056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 860288695306485802) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577896691) (lf 945849385739747370) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 127005875298439) (lf 8855364989270316662824) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438002440724053245970) (lf 108858027147334) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599003) (lf 1044936275599687736) (lf 16980599003) (lf 16980599003)) (lf 783718705078321192))) (node (node (node (lf 9664774276) (lf 1117010368419266646) (lf 9664774276) (lf 9664774276)) (node (lf 8929061901273685835922) (lf 8855392031758801862734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 801722102901522452) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 9150566924451595370512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107771) (lf 860290892853379092) (lf 8389107771) (lf 8389107771)) (node (lf 7181262891) (lf 1098993765584617508) (lf 7181262891) (lf 7181262891)) (lf 3490133)) (node (node (lf 270351) (lf 7822176177757792567324) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 12818448432) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250566740) (lf 103359462211632) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 878301992559493136)) (node (node (lf 12416524455) (lf 1080959575597318190) (lf 12416524455) (lf 12416524455)) (node (lf 1745107) (lf 115455096930384) (lf 1745107) (lf 1745107)) (node (lf 14020102025499227619388) (lf 1044938474622943292) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 954870335063883822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992774085738550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12617859212) (lf 1080963973643829302) (lf 12617859212) (lf 12617859212)) (node (lf 14430134423) (lf 76971182948364) (lf 14430134423) (lf 14430134423)) (node (lf 2023663) (lf 9003056050843736145988) (lf 2023663) (lf 2023663))) (node (node (lf 86321394720907) (lf 963849490866044944) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633258023) (lf 9298239994716249522262) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155989721284) (lf 909808493958610964) (lf 134155989721284) (lf 134155989721284)) (lf 3522871)) (node (node (lf 12282159239) (lf 963865983540641816) (lf 12282159239) (lf 12282159239)) (node (lf 1441222253529727024) (lf 105015708942372) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16040943791) (lf 7748515307749944885286) (lf 16040943791) (lf 16040943791)) (lf 3211625)) (node (node (lf 270353) (lf 8855364982673246896156) (lf 270353) (lf 270353)) (node (lf 43435743043599) (lf 105015709139000) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880279) (lf 115455969345584) (lf 16577880279) (lf 16577880279)) (lf 116559171977240))) (node (node (node (lf 2483134469) (lf 117660831105096) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 8855364999165921312826) (lf 96218744414351) (lf 96218744414351)) (node (lf 16846119115) (lf 882782500026875916) (lf 16846119115) (lf 16846119115)) (node (lf 3490055) (lf 9002956974950468698186) (lf 3490055) (lf 3490055))) (node (node (lf 13892722831) (lf 783705504831881232) (lf 13892722831) (lf 13892722831)) (node (lf 3825541145) (lf 105012755988492) (lf 3825541145) (lf 3825541145)) (node (lf 15503777959) (lf 108856349163556) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 12550643867) (lf 1135009369000722456) (lf 12550643867) (lf 12550643867)) (node (lf 125358554259650) (lf 860288695038050342) (lf 125358554259650) (lf 125358554259650)) (node (lf 16175186152) (lf 1044928579018031146) (lf 16175186152) (lf 16175186152)) (lf 3252619)) (node (node (lf 30239724199943) (lf 8855256902879259574312) (lf 30239724199943) (lf 30239724199943)) (node (lf 62127843434569) (lf 107764957970500) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114409) (lf 7453367412465659838520) (lf 16712114409) (lf 16712114409)) (lf 878304192388087836))) (node (node (node (lf 1171591) (lf 1117005968225271886) (lf 1171591) (lf 1171591)) (node (lf 32439284424723) (lf 1135023662652096584) (lf 32439284424723) (lf 32439284424723)) (node (lf 942183) (lf 747678905225494548) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 5570207763) (lf 1116971880478736400) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 1044912086343999500) (lf 103916399648939) (lf 103916399648939)) (node (lf 136905372803301) (lf 107757508788260) (lf 136905372803301) (lf 136905372803301)) (lf 3440975)) (node (node (lf 10478020865789331144716) (lf 1135023662652096536) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259987013) (lf 105014769614890) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880243) (lf 1044928579286925354) (lf 16577880243) (lf 16577880243)) (lf 3359103)) (node (node (lf 8486322024707295297670) (lf 9150666016837537234984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056162730178) (lf 108864469827654) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846250203) (lf 1044936275868319800) (lf 16846250203) (lf 16846250203)) (lf 927848736896958504))) (node (node (node (lf 11275468932) (lf 1117012562409111587) (lf 11275468932) (lf 11275468932)) (node (lf 12685041813) (lf 8855401038958056620110) (lf 12685041813) (lf 12685041813)) (node (lf 1990819) (lf 7305739396888977145876) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 46730922074117) (lf 819740897712504856) (lf 46730922074117) (lf 46730922074117)) (node (lf 1548475) (lf 909832138022010900) (lf 1548475) (lf 1548475)) (node (lf 16846250155) (lf 828753594659766310) (lf 16846250155) (lf 16846250155)) (lf 3490135)) (node (node (lf 778267) (lf 7822203199355556839452) (lf 778267) (lf 778267)) (node (lf 1053962173196812426) (lf 12818677808) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028069) (lf 909834881834975280) (lf 139104933028069) (lf 139104933028069)) (lf 954870333050617872)) (node (node (lf 1400875) (lf 7896161322331974303790) (lf 1400875) (lf 1400875)) (node (lf 14295916693) (lf 7248535632) (lf 14295916693) (lf 14295916693)) (node (lf 16980599029) (lf 7453376426261984362564) (lf 16980599029) (lf 16980599029)) (lf 981891932828155950)))) (node (node (node (node (lf 1335429) (lf 107214866546746) (lf 1335429) (lf 1335429)) (node (lf 12617859212) (lf 8855392018564662329398) (lf 12617859212) (lf 12617859212)) (node (lf 1108003719927611542) (lf 76971183046668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658067577) (lf 909835983628353606) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537279629) (lf 1134986279256260624) (lf 10537279629) (lf 10537279629)) (node (lf 100617327796375) (lf 105013293342740) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274535) (lf 1044916484390387732) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 10330428900450345598996) (lf 1135002771930857496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1597507) (lf 108864469516324) (lf 1597507) (lf 1597507)) (node (lf 8855513644349823500462) (lf 8560181054193896308774) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391)) (node (node (lf 352291) (lf 8855401011470265925660) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 105015709368376) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 882803388868755506) (lf 16577650871) (lf 16577650871)) (lf 119859854393368))) (node (node (node (lf 4630814725) (lf 131948912115779) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 9298113878533520130106) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2072795) (lf 8560199054298754662412) (lf 2072795) (lf 2072795)) (node (lf 3277077) (lf 115455969345616) (lf 3277077) (lf 3277077))) (node (node (lf 13892706439) (lf 8855220860888101011472) (lf 13892706439) (lf 13892706439)) (node (lf 12416639145) (lf 860285394758287372) (lf 12416639145) (lf 12416639145)) (node (lf 66527500754985) (lf 127550328537124) (lf 66527500754985) (lf 66527500754985)) (lf 3162439)) (node (node (lf 12550627467) (lf 131948912115736) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 105014501179430) (lf 1630279) (lf 1630279)) (node (lf 1974504) (lf 8560090984400371990570) (lf 1974504) (lf 1974504)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 7822257249148155150376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965201) (lf 1044942878508122180) (lf 7583965201) (lf 7583965201)) (node (lf 1121531563521933496) (lf 882806689282687032) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 927848736091652124))) (node (node (node (lf 11208351879) (lf 963886881576763476) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357025861650) (lf 1135024762163740744) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925349) (lf 765693303735009300) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 10403094675) (lf 8855391997673941401616) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109979) (lf 1098955282677751820) (lf 138001260109979) (lf 138001260109979)) (node (lf 1117024664621465828) (lf 1098986069003108388) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244369)) (node (node (lf 10537361549) (lf 1117024657037197336) (lf 10537361549) (lf 10537361549)) (node (lf 1477237857751474246) (lf 1098983323848310826) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 9224480056519836713138) (lf 1044932977064558640) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 57727112241189) (lf 9150404811357684154414) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 111057050402890) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 7748515319844572790844) (lf 2072701) (lf 2072701)) (lf 878301994572759086))) (node (node (node (lf 5033517067) (lf 1117024659922944112) (lf 5033517067) (lf 5033517067)) (node (lf 16443220153) (lf 9150566958536455831630) (lf 16443220153) (lf 16443220153)) (node (lf 7852597349) (lf 828743702544842772) (lf 7852597349) (lf 7852597349)) (lf 3440943)) (node (node (lf 10537312403) (lf 1116978477548142616) (lf 10537312403) (lf 10537312403)) (node (lf 16980091067) (lf 945860935041040404) (lf 16980091067) (lf 16980091067)) (node (lf 8389501035) (lf 945847186716229670) (lf 8389501035) (lf 8389501035)) (lf 3473755)) (node (node (lf 1269911) (lf 9150404801462079504412) (lf 1269911) (lf 1269911)) (node (lf 7315480645) (lf 882810542271004722) (lf 7315480645) (lf 7315480645)) (node (lf 16980549861) (lf 107759387836464) (lf 16980549861) (lf 16980549861)) (lf 1116999919636250640)) (node (node (lf 10994736881380318601250) (lf 8855401021365870575662) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443416773) (lf 1044950569250971730) (lf 16443416773) (lf 16443416773)) (node (lf 1056887) (lf 891820485607211076) (lf 1056887) (lf 1056887)) (lf 1116999921649516590)))) (node (node (node (node (lf 1335431) (lf 981891933633462330) (lf 1335431) (lf 1335431)) (node (lf 26941189349391) (lf 8855419040162426601526) (lf 26941189349391) (lf 26941189349391)) (node (lf 2040021) (lf 9002812825677532119052) (lf 2040021) (lf 2040021)) (node (lf 1056889) (lf 1098987168514834502) (lf 1056889) (lf 1056889))) (node (node (lf 1140973579) (lf 7600761199080276983824) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925142) (lf 105015709261880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040927463) (lf 828753594659684388) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 1261038684137005078) (lf 954863182198259736) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 680003) (lf 115461539381284) (lf 680003) (lf 680003)) (node (lf 70926084186161) (lf 945847186716491814) (lf 70926084186161) (lf 70926084186161)) (lf 3457393)) (node (node (lf 1466531) (lf 6715398561528040243240) (lf 1466531) (lf 1466531)) (node (lf 130855776895174) (lf 103360469008444) (lf 130855776895174) (lf 130855776895174)) (node (lf 13872528070710259515496) (lf 9002920932959310135346) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 136352529055768))) (node (node (node (lf 10000375941) (lf 138549404860488) (lf 10000375941) (lf 10000375941)) (node (lf 3288719377) (lf 963883575726948424) (lf 3288719377) (lf 3288719377)) (node (lf 2072733) (lf 1044912086343876620) (lf 2072733) (lf 2072733)) (node (lf 3424537) (lf 134148204101712) (lf 3424537) (lf 3424537))) (node (node (lf 44533509398541) (lf 8855256889685120040976) (lf 44533509398541) (lf 44533509398541)) (node (lf 136351858475176) (lf 882782499154460684) (lf 136351858475176) (lf 136351858475176)) (node (lf 66528037642281) (lf 882806686598234148) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 1286173) (lf 963883575726948376) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 105014501408806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679219) (lf 7748515309948968140842) (lf 7852679219) (lf 7852679219)) (lf 3219847)) (node (node (lf 127005338443943) (lf 1080956277062434856) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 1098986074036666436) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615675) (lf 8560181064089500958776) (lf 8389615675) (lf 8389615675)) (lf 1080953531236483100))) (node (node (node (lf 13356032135) (lf 1117009268907638868) (lf 13356032135) (lf 13356032135)) (node (lf 12550824083) (lf 1117024657037197384) (lf 12550824083) (lf 12550824083)) (node (lf 1925351) (lf 882786895388868628) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 14161207443) (lf 8855401004873196158992) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 860280997248581652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117024664621449384) (lf 1044946171204288548) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293523)) (node (node (lf 12684861581) (lf 6715371533333206204444) (lf 12684861581) (lf 12684861581)) (node (lf 7181295691) (lf 107758515421232) (lf 7181295691) (lf 7181295691)) (node (lf 112434676557187077582389332) (lf 101160438923312) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 131954482479139)) (node (node (lf 31339370061861) (lf 9150422825756193669166) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327135043605) (lf 1044946171204460618) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889492541) (lf 891816085681651772) (lf 70926889492541) (lf 70926889492541)) (lf 107214061240366))) (node (node (node (lf 13624254603) (lf 1135043458626453624) (lf 13624254603) (lf 13624254603)) (node (lf 134153036562610) (lf 8855401042256591503444) (lf 134153036562610) (lf 134153036562610)) (node (lf 7315693637) (lf 7453367392674450538516) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 954848892909928580) (lf 927833887449874456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564859) (lf 105013293449236) (lf 1564859) (lf 1564859)) (node (lf 7584211023) (lf 801731998506172454) (lf 7584211023) (lf 7584211023)) (lf 3514795)) (node (node (lf 1564823) (lf 927827290380369948) (lf 1564823) (lf 1564823)) (node (lf 5436383245) (lf 105015306485810) (lf 5436383245) (lf 5436383245)) (node (lf 8121147447) (lf 111056043720752) (lf 8121147447) (lf 8121147447)) (lf 107214061027352)) (node (node (lf 11745452171) (lf 9298239972726016966702) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 127556167499880) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 909834884116725828) (lf 1007727) (lf 1007727)) (lf 107214598111286))))) (node (node (node (node (node (lf 90119) (lf 963877534855512118) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 9150422830154240180278) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 6789068428839538032652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 1098986069003206724) (lf 2056439) (lf 2056439))) (node (node (lf 13624500363) (lf 79169669234704) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 9298276022413756923988) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443580645) (lf 7748524305053594992660) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 5838921751) (lf 819750793317302296) (lf 5838921751) (lf 5838921751)) (node (lf 8657543217) (lf 12818186276) (lf 8657543217) (lf 8657543217)) (node (lf 16175194319) (lf 8560118003799113007142) (lf 16175194319) (lf 16175194319)) (lf 3309923)) (node (node (lf 270365) (lf 1134992876326420508) (lf 270365) (lf 270365)) (node (lf 44535523139655) (lf 1098983324385181746) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130803) (lf 7248412720) (lf 16712130803) (lf 16712130803)) (lf 13086818328))) (node (node (node (lf 1335443) (lf 113262784528456) (lf 1335443) (lf 1335443)) (node (lf 11142328842871013457958) (lf 1080966172667084858) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12765696389844702937114) (lf 882782498147827724) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260675) (lf 1044946171204337738) (lf 3260675) (lf 3260675))) (node (node (lf 9731956875) (lf 7822176171160722800656) (lf 9731956875) (lf 9731956875)) (node (lf 3825655833) (lf 12818677855) (lf 3825655833) (lf 3825655833)) (node (lf 16040911015) (lf 93463857414180) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 6107389979) (lf 954865381221548056) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 134153237332004) (lf 1613893) (lf 1613893)) (node (lf 111225898279995991998988336) (lf 801734195516145706) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277173)) (node (node (lf 1315106069256880132) (lf 819747495990444072) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465225) (lf 891820484734795844) (lf 5436465225) (lf 5436465225)) (node (lf 16712130805) (lf 9003056040948131495986) (lf 16712130805) (lf 16712130805)) (lf 878297595318222876))) (node (node (node (lf 2617434119) (lf 981897981551394894) (lf 2617434119) (lf 2617434119)) (node (lf 7583703057) (lf 981901273039798344) (lf 7583703057) (lf 7583703057)) (node (lf 843877) (lf 882786895388770324) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 9731948684) (lf 954842291477479440) (lf 9731948684) (lf 9731948684)) (node (lf 11585104750433446281258) (lf 76972189941772) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 108807751456828358694338600) (lf 103361341259812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490125)) (node (node (lf 10477894764999764770828) (lf 981901273039798296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035941177349128326) (lf 882810541734133802) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846332147) (lf 1044928579018293290) (lf 16846332147) (lf 16846332147)) (lf 3473789)) (node (node (lf 6715398561535624495238) (lf 9298086847040151207976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 945864786217418822) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980598971) (lf 101162318168120) (lf 16980598971) (lf 16980598971)) (lf 878297596123529256))) (node (node (node (lf 92368641507460) (lf 1135024766928781398) (lf 92368641507460) (lf 92368641507460)) (node (lf 12685090995) (lf 9150539936938691559502) (lf 12685090995) (lf 12685090995)) (node (lf 1925315) (lf 8560090972305744085012) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 1220629) (lf 9150666003643397701648) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 882810540257738772) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 127550597431332) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 778273) (lf 8855193845887406506012) (lf 778273) (lf 778273)) (node (lf 1053962173398212802) (lf 6375997488) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104933028083) (lf 1044938474622779440) (lf 139104933028083) (lf 139104933028083)) (lf 107212047974416)) (node (node (lf 15637749927) (lf 1116988373153153070) (lf 15637749927) (lf 15637749927)) (node (lf 14295916741) (lf 127556167467088) (lf 14295916741) (lf 14295916741)) (node (lf 14020102025499227553852) (lf 103361341423676) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 963865988708352046)))) (node (node (node (node (lf 1106053) (lf 1116999922186387510) (lf 1106053) (lf 1106053)) (node (lf 1540266) (lf 1116992771199664182) (lf 1540266) (lf 1540266)) (node (lf 16577650887) (lf 747674509326467084) (lf 16577650887) (lf 16577650887)) (node (lf 2023615) (lf 1098986069003436100) (lf 2023615) (lf 2023615))) (node (node (lf 9731940491) (lf 981863889643962384) (lf 9731940491) (lf 9731940491)) (node (lf 11437512781245968695318) (lf 9150666044325327929434) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892455) (lf 7748542319452104507412) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 14429642887) (lf 981880382318559256) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253529727008) (lf 105015977410596) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911055) (lf 8560172046994641551398) (lf 16040911055) (lf 16040911055)) (lf 3342697)) (node (node (lf 1335331) (lf 9150512887853136592924) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929465414) (lf 101161445752888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880247) (lf 127550597431344) (lf 16577880247) (lf 16577880247)) (lf 116561319460888))) (node (node (node (lf 4630618117) (lf 119859854393416) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 8043735281518988918842) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698504347) (lf 891789697402585100) (lf 14698504347) (lf 14698504347)) (node (lf 3457297) (lf 1044946171472969802) (lf 3457297) (lf 3457297))) (node (node (lf 11745222795) (lf 7822203192758487072784) (lf 11745222795) (lf 11745222795)) (node (lf 8120639529) (lf 860278797688422412) (lf 8120639529) (lf 8120639529)) (node (lf 1908841) (lf 111055640854564) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 14698127515) (lf 116553870278680) (lf 14698127515) (lf 14698127515)) (node (lf 116561454579844) (lf 860290894061338662) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175186152) (lf 93465736511530) (lf 16175186152) (lf 16175186152)) (lf 3375481)) (node (node (lf 56628540137479) (lf 9150404808059149271080) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523123217) (lf 107758515519556) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641238713) (lf 882806687403638840) (lf 136905641238713) (lf 136905641238713)) (lf 89620667236380))) (node (node (node (lf 1237127) (lf 1117005970372755534) (lf 1237127) (lf 1237127)) (node (lf 63225878470707) (lf 981902372551442504) (lf 63225878470707) (lf 63225878470707)) (node (lf 942187) (lf 7231871355800711905300) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 3422773267) (lf 1134986279256653840) (lf 3422773267) (lf 3422773267)) (node (lf 103916399648923) (lf 105012756578316) (lf 103916399648923) (lf 103916399648923)) (node (lf 132506789388457) (lf 945863679390810148) (lf 132506789388457) (lf 132506789388457)) (lf 3490127)) (node (node (lf 10478020867438799912972) (lf 1080981565829988376) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 57729796874311) (lf 945860936517435434) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846315731) (lf 882803388063301680) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 1384489) (lf 7822239238048180518958) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 108858899685446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250171) (lf 7305793462074738245692) (lf 16846250171) (lf 16846250171)) (lf 954870334661230632))) (node (node (node (lf 1138699) (lf 1117012562409111619) (lf 1138699) (lf 1138699)) (node (lf 16443220147) (lf 9150548944137946316878) (lf 16443220147) (lf 16443220147)) (node (lf 8929278100447367282850) (lf 828743700665794580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309867)) (node (node (lf 10182728842672787832836) (lf 927827290380009496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107357) (lf 909808494965243924) (lf 12685107357) (lf 12685107357)) (node (lf 15772246187) (lf 882796790993518630) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 188431) (lf 8855220867485170778140) (lf 188431) (lf 188431)) (node (lf 5436432453) (lf 7248535600) (lf 5436432453) (lf 5436432453)) (node (lf 16980582645) (lf 107757508788272) (lf 16980582645) (lf 16980582645)) (lf 963877532305375248)) (node (node (lf 32438747488267) (lf 8855392014166615818286) (lf 32438747488267) (lf 32438747488267)) (node (lf 1745093) (lf 134153237332048) (lf 1745093) (lf 1745093)) (node (lf 16980549821) (lf 891820483728162884) (lf 16980549821) (lf 16980549821)) (lf 1080959579020197934)))) (node (node (node (node (lf 1597573) (lf 927848738104918074) (lf 1597573) (lf 1597573)) (node (lf 1540236) (lf 9150539923744552026166) (lf 1540236) (lf 1540236)) (node (lf 1761493) (lf 76973062094860) (lf 1761493) (lf 1761493)) (node (lf 8658067569) (lf 945864778902536262) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537246853) (lf 6420169578360718196752) (lf 10537246853) (lf 10537246853)) (node (lf 135801968418983) (lf 105014501302310) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449927719) (lf 81371108868116) (lf 7449927719) (lf 7449927719)) (lf 3522875)) (node (node (lf 1261025489527685140) (lf 837769590141796376) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 565315) (lf 111063492804644) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 909818389563260966) (lf 1974385) (lf 1974385)) (lf 3375473)) (node (node (lf 417827) (lf 8855419025868775440412) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 882810542942093372) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 9002893911361545863218) (lf 2039929) (lf 2039929)) (lf 131952334995480))) (node (node (node (lf 1155205) (lf 131954482479176) (lf 1155205) (lf 1155205)) (node (lf 1071961176664227982) (lf 9150566947541339553850) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794205) (lf 909804097791148044) (lf 1794205) (lf 1794205)) (node (lf 3293461) (lf 1098993765584617552) (lf 3293461) (lf 3293461))) (node (node (lf 13892968591) (lf 9150368766067990708240) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 860288693293219852) (lf 16711622839) (lf 16711622839)) (node (lf 57731273269289) (lf 7248150564) (lf 57731273269289) (lf 57731273269289)) (lf 3211591)) (node (node (lf 14698111115) (lf 136347495497752) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 91265841102886) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990771) (lf 9002812842170206535722) (lf 1990771) (lf 1990771)) (lf 3506553)) (node (node (lf 88859811120682653817520134) (lf 9297996775047603634216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843385361) (lf 1044942872669577284) (lf 62127843385361) (lf 62127843385361)) (node (lf 2056315) (lf 9002893914660080746552) (lf 2056315) (lf 2056315)) (lf 954870333855924252))) (node (node (node (lf 13355835527) (lf 981901280086278228) (lf 13355835527) (lf 13355835527)) (node (lf 12550856883) (lf 1080983764853276744) (lf 12550856883) (lf 12550856883)) (node (lf 1990885) (lf 7231889370199221420052) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 12013707411) (lf 9150539902853831098384) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 105013292859412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1080992019110461608) (lf 108857020432420) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162451)) (node (node (lf 103914386137229) (lf 1135039055815114776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1477237857751474244) (lf 105015306240048) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 2007157) (lf 97863783039024) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 31339370061863) (lf 837765193034842158) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327135158341) (lf 945866985240674378) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084845) (lf 8560172059089269456956) (lf 68727732084845) (lf 68727732084845)) (lf 837765199141748782))) (node (node (node (lf 9597722763) (lf 1117024662070427760) (lf 9597722763) (lf 9597722763)) (node (lf 16443187349) (lf 9150666037728258162766) (lf 16443187349) (lf 16443187349)) (node (lf 7047258181) (lf 9002839851673342902292) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 14295408787) (lf 783718697226534936) (lf 14295408787) (lf 14295408787)) (node (lf 1548445) (lf 945837291984273428) (lf 1548445) (lf 1548445)) (node (lf 8389533805) (lf 1044926379994775590) (lf 8389533805) (lf 8389533805)) (lf 3490139)) (node (node (lf 1269903) (lf 837755297430192156) (lf 1269903) (lf 1269903)) (node (lf 5033730061) (lf 882803389875388466) (lf 5033730061) (lf 5033730061)) (node (lf 16980549845) (lf 108857020432432) (lf 16980549845) (lf 16980549845)) (lf 1135014318145765392)) (node (node (lf 10994736874783047434250) (lf 9150548926545760272430) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295802005) (lf 115461539594322) (lf 14295802005) (lf 14295802005)) (node (lf 1056879) (lf 9002902928456405270596) (lf 1056879) (lf 1056879)) (lf 1135002774548742190)))) (node (node (node (node (lf 1597575) (lf 1080966176089964602) (lf 1597575) (lf 1597575)) (node (lf 61026184060971) (lf 9150566945342316298294) (lf 61026184060971) (lf 61026184060971)) (node (lf 16644751572) (lf 7231952416195958210572) (lf 16644751572) (lf 16644751572)) (node (lf 1056881) (lf 1044943972449714246) (lf 1056881) (lf 1056881))) (node (node (lf 1140973575) (lf 7822122127965194256400) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651826838) (lf 107764958093380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577798375) (lf 882796790993436708) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 1261038684137005076) (lf 981884780365135896) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1614019) (lf 115455096930340) (lf 1614019) (lf 1614019)) (node (lf 62129722499121) (lf 1044926379995037734) (lf 62129722499121) (lf 62129722499121)) (lf 3482023)) (node (node (lf 1315073083908046852) (lf 783718698971414568) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 113813011087502) (lf 945860937725395004) (lf 113813011087502) (lf 113813011087502)) (node (lf 13872528070710259515448) (lf 1044932977064804402) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 138549404860440))) (node (node (node (lf 13221601413) (lf 138551552344136) (lf 13221601413) (lf 13221601413)) (node (lf 7583703087) (lf 981897974504865864) (lf 7583703087) (lf 7583703087)) (node (lf 138553096568988) (lf 76973062357004) (lf 138553096568988) (lf 138553096568988)) (node (lf 3490073) (lf 1044950569519480914) (lf 3490073) (lf 3490073))) (node (node (lf 10035389081661512728588) (lf 9150404794865009737744) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1531963) (lf 891817738975625228) (lf 1531963) (lf 1531963)) (node (lf 66527500509225) (lf 101160438923300) (lf 66527500509225) (lf 66527500509225)) (lf 3375433)) (node (node (lf 33537051025429) (lf 981897974504865816) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821735768159698950) (lf 1098983323579875366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986896947) (lf 8560172049193664806954) (lf 7986896947) (lf 7986896947)) (lf 3375485)) (node (node (lf 100616656707719) (lf 1116985074618269736) (lf 100616656707719) (lf 100616656707719)) (node (lf 63227757764691) (lf 1098986069003329604) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255135803) (lf 909828285167910968) (lf 8255135803) (lf 8255135803)) (lf 1080971123422527516))) (node (node (node (lf 11342585991) (lf 1135023667417153620) (lf 11342585991) (lf 11342585991)) (node (lf 16308920467) (lf 1135039055815114824) (lf 16308920467) (lf 16308920467)) (node (lf 1990887) (lf 81369229557780) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 12013756563) (lf 9150548910053085855760) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 105013292957716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 111057922768932) (lf 1925227) (lf 1925227)) (lf 3342675)) (node (node (lf 846763051944411276) (lf 6862945485923151052828) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7181393995) (lf 108864469516336) (lf 7181393995) (lf 7181393995)) (node (lf 13724936103172250681428) (lf 945857082320945200) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 878287698908119056)) (node (node (lf 57727649128485) (lf 954858784151896110) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531287650685304900) (lf 111063493083210) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 68727329366077) (lf 7748524327043827548220) (lf 68727329366077) (lf 68727329366077)) (lf 927837191689322542))) (node (node (node (lf 11476787339) (lf 702640708586242064) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077972) (lf 8855419056655101018196) (lf 134152768077972) (lf 134152768077972)) (node (lf 7315693605) (lf 882786896194338836) (lf 7315693605) (lf 7315693605)) (lf 3260721)) (node (node (lf 1237015) (lf 954855485616750616) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 81371108990996) (lf 1564855) (lf 1564855)) (node (lf 7584210991) (lf 8560090982201348735014) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 1564815) (lf 963856087936204828) (lf 1564815) (lf 1564815)) (node (lf 7315529741) (lf 97862910869554) (lf 7315529741) (lf 7315529741)) (node (lf 7986896983) (lf 111057922768944) (lf 7986896983) (lf 7986896983)) (lf 100066497314840)) (node (node (lf 15772016811) (lf 9298276001523035996206) (lf 15772016811) (lf 15772016811)) (node (lf 65426781003847) (lf 127550597431391) (lf 65426781003847) (lf 65426781003847)) (node (lf 1007711) (lf 9002920942854914785348) (lf 1007711) (lf 1007711)) (lf 927848737836482614))))))
set_option maxRecDepth 524288 in
private def p24576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179423d85e68d8b00f4362474f890239c23a6c195135d1d0e17f8eac8e830c04750473d8906399a39dc4411d751cd649189048e5b064474d472789ca3a3a38fc4411d051bf60188e60834b06440d246fb86e23a0237bc0331ced1aa623c8e6a84a3065c128419f8322067a0fac19503e907e60ca81f883ef06540fb436186360d8219cc319067106de0c981b68367064c0d941b5832606d20d8c193036106860c881a083e706540f94255832e09521e2c31d07890cee18c833a867f0c6419f43c1863a0f021e4c31d07910f0e18e83c2884f11042134391888a0e42321c6a90c851a9e35486a68d2f1aa434b468d8d521a32320c6a90c8118ce354863282e71bf40b9404b8dfa012a372c6fd0dc9192e37e864a8d8f1bf436346cf8dfa1b3a34dc6fd0ded18c637e86308c7f1bf431f46638d36198a342c69b0d09003637d800c8dbb1bec36e471d8e3e1c7233bc71f0ced1b8e39a86e28dd71cd437546c18e6a1b0238ac7430e811bc63a186f08dc31d0c37046918e861a42380c74f0e0118ae3a7862a8ddf1d3c37746e78e9e1b9a364c74f0d911a3e3a7868e8d0f1d3c34341298e2a04a2384c7150e4d1a6638a86988dab1cb436a467d8e5a19f2369c73d0da519ee39e867a8cab1cec32a46218e76188236bc73b0dad18163ab86048e0f1d4430247058eaa1812381c7530c091c063a6860488a31c1422846ff8e06114232bc70108a1195637f84508ca71c24228464f8e0e11420b9c65502e5190e32b81728c5b194c0b9462b8c9e05ca094c6430251012e316804a801b18ac00646278c4e0032310c621001910962208424880b110c20244038886100a203c443080d0e3e222838e872711141c943c7863a0f1a16cc2fd05b13ad617e8eb49d730c9475c4e9d89ca3a72745c3231d1539fe1918e7e9d0f0c8c743433d86320cf2036c30100d91a0e01f8330808301043414233860208ca11cc30104710cbe18f832e865b0c7c196436986460da21b3c32306cd0a6e17f829a853f0bfc14f42a185fe0a821e6c32507990b7e17e82de85af0bf416b41cd833207321e7c325079d071e0cc81c686930c841a4429985fe0a6214ec2ff053909960ce82648413066c104434786420d1a1a1c32106850d16190834486d70c8c1b5436d86460db21e9c32507a539361918e4c9ccb0bfc732463d8e6a18f2031c231016602ac0314ed388560602328c65102e53b46019832a9d9f1a2c376c6fd0dd91a2639a86889d9b01540c04ecb8a1214ba764c12d02bd3b1e2b0832b0d621ca2762c6370e5112ae25584a30b693b0e0ce85c70b820992760c0b3015e00aa195c31706553ac6230801f0395269e75888fb054e269a758c2ad1d610f4619283d09d7f061c171812302913af605381808c9b1aa43264ebb824e16fc1de842485b3171c16c4de9894613626edc5050a0611ba399c7350e65248e15782b1055223e21e8c55307a124164918904825704ac048815e98f331e46f483d91bb50f4607183d085b70bf416d49af89c601c422881f70e1219c634d867092470ab415389ae920b248c15289049d7303641e94eb78956129c3094253832e094a75ac5c705b53ace19283d09d630a9448c4eaf807201a2756c29f1d5704340344d81864212841a34d7b9af636041c38d889d5337dc6ff83871c0d07260cc84a3039108ae050822a85bb0bf416e4ea785fa171c16e4ea5812a031a11bc301046d3a8e23b84c69d4308cc74fc5110a1a11ba74ec19500ea07e2358c6fb0d613a6e066803107b6398472e80f08c6f1bec31b4e9988ba117c2e94e97815a0e8238cc6170b7613dc2f385270e821d0c38c4e958156031a749c619061d1b1604a80910d8a01540154e919d12184a747c07503ed1a0639d86809d1b3a34241847f1c1d3a36669847b19a93a2e03e83688ce71d3c33946478e86191a744c5c30b8211ba0e5c19903953a1e03e836a9d0b361c1ba8d7c986330c47028e811bf130c6618837706ea30fa618ce29070230c2741c125084d3a061bc8375184d1b6e05b86da9cff01f41b64e7d807a034c0154e7b8b7e049c1644e7985fa17443094e7787ba032c07941a588f2069219ec49b00920cf273ac08308c6118422e8209026200aa739c5090a6139c60c88659034939be373874f0c7139b631186aa9cd7077c0d14e69827a03ca0d3c191034d1c4639687109ccf177c2b14e658b2a044414e4e6387b603340794e618906069a72fc0f31cbb197c31ac7150c69396e081857b1cb304742d18e578c7e1bf439b4e558a0e14c2036c509046d01ae036800f00d5391e2d486128e1b0c8c277808706d5035623785150a8e184a069c0d501a6060236dc513074108d618082348d8b0544048818101a6066404c802b02a2391a35ac6050a521d343a787168cdb1cec36246238c461ad2002c73b0cd9000e002800309c607da314c6290db51896312870c8d6f189435b4683863e0fdc19746678cce1cf43414231860208c2199c31f0665199639d866486630c7c198462f8e3e18ba087c10b021e00aa729c10d021200aa728c68f0e9e1cfa727c05f00c200aa6e6c5210a3e3732726c12b025e0db2725c199003e11840e641a38322068a6f5ce4b0fe208f43b94d69847e091c4554d679ad2147c28c8d669ad335a42908dea9c9708fc12387629c930154723c0590301391611f8247116d) (q (ReplayFast.packedGroup 6 0x3f5432a4bc3979a2ce41bd8bc29faf2c445918b1986f62c627eac543163a0bfc1808381155a0fac214807d07a60db400d8fd388ba07327e8c2fd06023f3e277808704113f360d1865b16c6189428d84c49f972a5c7d2830105fe114c0e6800f1f930fbc1974fc78cb206827e0cf3909893ee627186549e7711e479d81a49f57111405281729cbb0aa44414b3f8196397259ec6dd0cc12cee2a1865496730bfc1808b35895a01740e64b3380ca2cc600c809895b3198c0d34a979f9a2a5c0208ad8965f124c19c4b2d807a2abe0ac80fc952f2a5c1ea8aaf167e0f747a98b30965710a473f4b2988122c0e0298348955f2abc59e8a9707aa3f247d54aaf89163f3254bcfc1160600c417f8fd10cb2198432f86810c6e1c2407980f11f9e2cd459f8aaf152e2cbc2f782751f8e2cb415382b1142e15c45994a97955e3f047e886590d02197c3848b030062198431b80f301e23f3c59a8b3f167a2ca432e8711152e0bf418082e305d213e430f8b3b165a09ac59582510a86150429f810116720a441f5868913b213fc3814b3b9f823f4432c86810cbe1c2458180310cc218dc07980f11f9e2cd459f82fd05fe0a9c1f88a02955f3f047e886590d02197c3848b030062198431b80f301e23f3c59a8b3f167a2cec5978143155e3e547e54b3b84ea09bc5968b2b054e094a59ac1871f72158c2b082e90c320ac4597830f165a1a84133868916563dfc1294b339f9e3f0458180311fa2198431b80f3027a1ac432c86d707e20cb4598832b087e108459a835106de2cec59985ad085215e459c8537078d3f3e7e78b029fa32c0c01881a71f9f11fc59e4fcd967a3f2e5988fc986f62cd27e3c26f1656150c1f48b389f8b16b47e1c5490af13ee629e8fb916553f0606680cb16722cac7dfc2fd05fe3ef6071855304c93eee2448fa49f730bf417f85370a7609940718b389f6b19140a64b2989c63ed45944fb785520a9c0788ec50ac13ed617e830109be1384104808716653e9e7d381a29cbb03c472e81a49f67122c1964fb1806203c472e81a29f5f0d342498ea29f5b150c06883c487eb122c1fa832c9f570cb45984fa9834e3e9e2b087090cbd3e9601d83309f4714f42b04fa185fe0c0402881c69ee313fc7b84f9f8b7a1c021e5c45f068e0f2a7cec19b033208ca1e5c3cb08291546269852e8a9b15442a64f9b8b7a179a7afc02b1d823d7a7ccc031033d3e5e045818502953e5624586829f2708d411b81ff037a11ba7c8c57b0b393e3e306852e8153029c054802a8c6318c41894f8d82463e2e2de82c89f13161408382909f0f040c2bd84049f0b198c3294f838496155c1404efd85ce3bf27b7c2e71edd3e06729802b04b20a7273ec25d05b5281603d819b1cf9280650084bb14093dfe15581010afa0a4226ec12305ce16f426e4f7d822210527bdc57b0b3d3de607080dd03013dde008801900d13c9630c85bb1e493dd617e812d030108e60dc82389e83144c05b83a29e3f041c78f46918d221a7a26ec68f0595136e3808f40822b136c22984dc8177048c0c28f75028a02ec08a862c9eeb192408ac63d02293da62898f689ee716ec2f34f718482149a7b1cf6302913dbe27b8efc9edb00e4032468d82120a62302c68d0c093dae76082369ed302dc11b4f1f8b0a0a3a3a9cf1f0d991b463a986488c87190c3684f67826606027b2cefb02953d8e32586949dfb048c2de8efd02953d8677d85e49ebf07f411a4f5d8d1e18ac16480ff04960a727adc1b9046608c4306817b053d3d660fd8e83816e3a0a7abcead06253d562e7820305b93d4e01d832e9ea318f435083129e9f016c20884a906913aee0c180eb023e3aec0a34f4d8c8e052a7a5ce851add3c7664b8e3d07ba3c727a4c3111e8f052c7a2c64b0d493c5e78b832a9e57048c1738f2a9e87040408e46cb8de21b2a7a0c7170a4d3cfe2c686129e7b0d6c28083908a9b15343094f3b898e3ce6312865a9e6f014c0324f3589da0822319c0a109fe18ca753c1fb1dfe05dc7534f3382460b8c0a54f3185d2186418843558d820d52797ceff0c120b72796c1231e5716f4165406d8a1202ac03685329e530ca46fc4f278c323c961888f238bce3c8638a869e80db079c0364f1f8dd6101a78ece051e3700fc19740c182d6030278cc1a31e2f198c3594f1586520d6c6fc4f138b7e0d6c2134f11861e3ab6756811c9e1f394c14f4f0d814a0e4a785c5d108613c2607581189e0f024c047802a9e0b041c2034f03807a0262060c3110c620302780c0ab1dff07ec11a4ee189ee185c09285bb06b6179c77084269dfb179c77dc64d0e953be609385bf05953bde09384269deb03fc0c04ef384120842778c1ed04213bbe0558ea49ddb01440e54eeb8b2a184a774c4a303953b9e081811c9dcb12b41a44ee38b76109a770c69b0e9117de07581488a57190437c45258a5617dc2924edf830e3b7630f83108c6318c43524edb815608d276cc48709b1304e1bd8c129daf13f419b83929dab1a9c3914ebb8c8e18ea756c63f0d493a861ad83371c213a6e19b83549d1f02ac0fd850904693a0e28982349d0307b473bc089042139c6244832c8d5f18a43574e6b8b761092338c6710ca53986026804f030126be0b987048c67030429386330e45248e28383a2920b120476347578b761c7a3aac5070a651d4e31e811c8ea3) (ReplayFast.packedGroup 6 0x3fe657881a29fd73fac5714ff783d20bfc7f9c5b305793fae7df8af504d62c0429d83d7006a2bf40d1865f0e121cf41338ae49f97071c0e88adf038e07447e58b7104d62d627e5c1c703a200d47df81a71ccf2bc45b44335898a2aec19a8ae6978f07445ad4af18a760f6c06686590cc2197c36b86370e120f1473180f10ac2158c0c186151cb51cb6330865f0c6e1c2407882b10ac10cd60188fbf1762071c5ad81d10346197c3848335168e082c5cb8bb90e562ef4135830317111cae1ed853b1ccd0cd60e38b5b03a200c47df8bb10346197c38486610c6e196436b8005019a064c308817f03da086c3938ba90e560f6c29d872d1cc615842b183c5078e04942bd8103084216ec21386f30dd63a2c203833507451cae5de826f041d13165e1846504da131455d8aaf041d131613481c7006a1314395866303462ae60e881d316b113161368bc30a6e09c47df84c515922b4c55c83d70e7a2b3a483c2a90562241a557c2fd06023f52262c0d7007a3f2a1afcfbf038e07545e3803506be09c45e180d70a6e09a40d286610cbe1ac43848af1007a1314557832a95e32b245698af1156d13161a884af0c1e16d40e381a903d61312578c3d70a57166c2b044c585fe1cd45c6435f978e00d40e381d506be069432d86250a56071c24a84c515e2148456f471f806a071c0ea81a50cc21ac4195852b86a22bc21afcbc7006a0c5c0e3849503aa3efc0c981a50cb2198432f86370d621c247f583dd06560d445f186d7019a14ec73180f10caa0f141e385610ac6060c081835f0b761c7c2cd852b02393fae0e384af03520bf417f8feb15a6152c1328013003609ac7f94feb806a071c0ea81a50cc21ac47df8feb1fee3f447fd83d91ff13fee5eb837517ed3fe617e82ff060201ec104846504ca006c00984af038e06a4195835100d22fbc13581ea9fef3efc5a783d91feb0cac1a88b4c9fd700d40e381d5034a3efc7f5865b0c4a071c24a8ff5098a2f8c2908b689feb0d445f14feb8cc21ac40e38495095e0bf417f83d906560d447f5826517de09ac00d8013038e06a47f9c1eb00d13fae29b854b062e071c0c986590caa138c6014bc7838e07540d0865f0cb61c243128bb9178e2ee40e3849503aa130c7f58bbd04de09ac5cb8b8906062d6a7f8c0b900c93fbe5a38fed84362d6a7f5cfbf1762166c29d8b8904ce09a45cb8ae707b61cf27f4c4930a320d3c2624fe78a421312558cab11fa22b0a7f2c51b09853f8e24984c4952f152475941c98a6213520e3ca9705fe0c040e381e703913f8615382b1141d3f7623f8bb89fb716b426a4fd9819a0bf417f8fbf04ca152c5fd4fc584f609fc24385ef1f892c2606580cd16123efc58e4fcb82b20fcc07e4aaf87aa2aba7d0c3e91d65071e7e581c71f4211e423b8b109f432ed42428b20838f3f2c0e38a9697fb09f40ad80fc8e1f1c3c5e8c66303412f26068862097870bf417f80d704c92f060818f7b16f3395c08c4b3987fa107a58cc429079913ce01a8b190345071e0e384f3176a2c445dc8b39174a124c7d081e5039e2d6c5c4851b0b3606845a4cf39098513ce0e38b3917862ff42798b23006a3e840f281cf172a068c2cd8b198cb618947d744f397fa2c647f084f28e9f3c5c0d144f3806a06441a68493062e068c3a786610cb61ac4312832b1f5e13142ac84f30ca9071e59c8b4917922f440288b7905fe0c040e381cd039e123c5e08b111772068432d8625098a2f1e28d8b5a97830bf417f8301039a117c13280d7038e073c7df8b391fb62f0458a8bc71fb22baa7edcb2317ee2bf47ecc035034a0f6478b4bc185fa0bfc18081cd08be099406b8021091e11740e381cf1f7e2f0458e8ad707b200cc19586ad0c4a131428d8b0697830c5c0c88035034a1964330865b0c461ac43128375065613145e084f306d63f7432a8385077e0ce25bccb3905fe0c045ba8b7916122e1401a8051038e073c0d281cf0926196c31284c50a362d5a5e8c2fd05fe0c045e88bbd16ea152c132826f0042006c0e6845d0412083a5e8cb39069a2c545bc8bd1179a0dd41378bc117cf3f441074bc9976a2f245908c01170600d47df827117e62be41ec81a70cc21ac4195834b17cd2d265a48bfd17693f5603d82089f8305741074bfd97fa0dec5f34b4985fe0c047ea8fd916922ef45dc8fa103ca01440e78b5b1712073428d845308ba117c0d086590cba196c34087110c4a130c2cb8fc107aa0fa41fc8bb115ce150c0688031167e0aac1294fc1977215e42ea8fc109f2138c5a34b4996720bfc18080351692300c5e68fa100a20d340e781cd08a6117422f81a50cc2196c358862506563ebc1ea85970af23f047e6c5ef041d3f0617e830104120be403d8216969300d47ec8b3906ea2f047e88fcd09c63e845a0851b16920d340e78fc1034d3f361ba8bc11fb614dc2a18fe2978300d47ec8b3917823e841a681cf1f993f8e7ee8fe1839e3e827efc42906d93f7601a8fd916720bfc1808051039a114c22e81a30cba196c38886251fba146c5b4838116562aca7eec4c5098613e41a685970baa2f445e383e90af13f6e01a83171fb2065c32986631f42073c0d24fd985fe0c04247805103993f5659c82ff06022c4458a8b2716460d347d080510926073c58381cd0a36117c262870b1faa0dd458b4fd5862e065c7e88b0509c6))) (q (ReplayFast.packedGroup 6 0xd40d386590dae0dec09fc15d0bde10fc210842917c603345be80cf8a860f1a039c073172e2e8c1bd8b9a80e73f5c03780cf15762ad45548035090a069c32c86610cbe197431b871104f62b3c3408005152601cc1ba8ab082532ac4077c375159d033e7eb806f02522b9c0188b75153e071c13d828102822ee423f81a70cb2198432f865d0cb6001434086370e2218940398b47155e11542328b5b0af207442cb85af176a12547f240738d320a8c06581c70582138c09f825504a207d40fc85dd0bb214fc145821b04460884039870501de05cc0c180ce82832b9c2ea85750ade2ee40188a9f08fe069c32c865f0cba001434086990e2204fc5a38aaf09be11745ad84f90a36145c26a8bb4827f032c0e382c109c607d40fc825505d6094427c8223044201cc29f85410c3e050414589ae825309ec1408129027e07b4107413f96863f445bd8375170904a601a8485034e196434080050aae04fc0d58ffb058204a40fa81f3089e002c12a41298cd6071a067c2c10316186418986a50d3a05cc38080cf00e616ec09441ab806a12140d3865f0d32198431b86590d02001415181c705fa032c1ec81ab0582094474e82550516113c29b81f503f2086c11080730cfe16c426287130bba03bc0c58f5681df0ba4077471385d603ac49644c585461754175837b01d6050455084c48cff1c4c2d8867f0af11c4e22a8bdf16562fda33fc2a30baa0bac0758141154e13120d5c035090a069c32e87110cfe3f4455784df08ba115423281ab1fa22f7c1b78bea8dbb0d445f541ab8dba17540d546dd89f20dd428b8b630b62146c26a8bda8cff2d4c1bd8b4c835716c42bc413f890a00d433f81a701961964330863701e604fc17186810546071c17e82ff0602280c4ec8255051a06ac17485430a8226d451a82bb146618742cf87370d36109421a8a2e8cff071c17e8301173e2b7416089d90cd7086c56f464f8c3a167c18986358d4e1ce22aec6850ca513160e382fd051605cc352892b08a31874189433581b203f20d8c4a1165105f60d9844d04a501be0be806f164e09ac1378b0f161a0c0c583406f82fa2c440378b051fa21142037c17d164605f47df8b1d0a760cd45568b1107ae01bc5e18ad705fa0bfc13280130192008400d81b10ac6158401981c70e562c3c133815d161a026458381d70172086c2628635056203c2262c67f2011114658b8375164506c61eb853b062e071c0c987250e12001436b83c5078e0ff421081b11cfe2c5c26287268363071c0c984df08ba11441a4849b162901be5918465155e2c147df8b1d07ae14ec0e384e300de002c5848ad704da2c3c2ef85630e4a001426281f680df11945578b0509c6115c22f8fbf163a0f5c29d806f15ae09b458785df0dba1572037c4651f7e2c741eb853b03621ca40378562836314ec396406f88ca2abc582825f08d63efc58e819d038e177c5878267161a2c1c10d806f006e06c2037caaf160a138c29d806f03ee1cb433741b1838e2abc582821b03ae00cc1eb853b0056010c396866b1f6e06c22aec317038e064c38987290c9e13e42ae84950a2e165c26a8b208e5b0f6436ec6dd078e10841ba8e7f162d131610d8b0686bf19940da433582fa2c4423e8b2282fb05f42428fdc82fb0bf417f835f098a0cd40be8ab90e5a2f9c569472d866a13141af817d15722aa47df8ac907b2033401a853b1566068c3968ff89567071c0e88ab295733efc0e38ae515722fcc5fd81d116d52fee1ec80cd17f52f9e2a5826515f3004c00d80649573071c57c859717ce399c0e88ab904d62dc2733cfbf17ae3f625fdc03520092f9e01a8fbf05fa0bfc1ee8be70346198432f86370e12158429b8265019239a48014be7806a071c0c981d103a6399c37e4bd787b216b45fd4af99f7e2be41ea83d907ba2fec243854b0af217bc5fb837517ce2f5a57ccaf9200e155c599900b85ee0a0a803cab91fb300d47ec90058346198431b80f3027a2cce01b8b32a007004c010809895732ae40e34af983d24012572c0351f7e2be457a900315c609ac58083d70a76099c57285b3200a073c0d1865f0e121cf457e500585fe0af2801d0031f7e09bc0e381d315ea00d458083d70a76068c32c865f000a1994384856115be071c0e981c704162b7457e821b09c607dc1548fcb800e06c20bec335006a13147df81c701723f2c0e9817d15ea2aa48028b0107ae14ec0d1865f0cba2b7c384867d0ac6401c1058add15fa086c804c4f70491401e1518282a00b09bc801cae506062b7a7fdcadd173f3f44576837515f905f60e38fcb03a60cd401a8fbf0346198432f86370e123fac7fd817d07b22fec5b4826f06062e7a0bec1c7006a074c0d186610cba19f4358817d06553f660648fd882fb071c0e9817d0172071c232854b155e2fbc5b88b550762086c124417d806e0a8c0e381a905fa0bfc132801b00d207ac80085ad02f940065f7837b180505f67df817d0c1e121c80084a1082a3ffa800c61103913ffe1f8841e9ff70f747fd85370ac2165c7ff4ffb87ba0bf417f826501923fec0784fff806e0f747df819d05fa0bfc39a805f1ff603c406480cd04ca2f8c235836f005601f45eb4ffb87ba3efc15885610a762f8c1bd8bf69fd705fc0634fcb866a13141af8fcb1fd63fec7fecb8d06f62e527fdc0351f7e09ac7fb8bf31802) (q (ReplayFast.packedGroup 6 0x3b142b146539e421792324c053068903061da808b030a185c174824701823d222edc5d102720b722a0c5410b7a09522ecc19903d5175e02e8ee48b5f0bc475a453f9ef23e82262c0490369126656c86de889f1644237444b89de0db21f5c4731fd23ce40d143618422085c1768208825f04bc21842eb885e0b0e1cb818084a315842cb853b019a2ce41e2422389ee29220fcc1910dbe198c37e41f38c0e06ce2ba85f0832716547be417d840204d416b413f81a209540d981a6825306d4124867d0cd101d60e881a280e701bc0398075025103c612a86f705ce158a03ac07300de01d41f8827e80eb3f5c03a807307aa01bc0788ab5155204fc1708485006a071c0be8ace81e33f5c03a807300de082c1518485006a0c5c1ea81c7032609d40788ae1152a2b7457e8b0109c614f40d381f30cb2197c32a87090932125c2b185610bae176c380872f0b4503c613a82a307aa03c4800820b05c2121401a81c703f22d4c0d3866104461ac436e832a83f30b842428035038e05f60d3853d01960c5c0c986590cc2197c34086370e121bdc2b184f50caa125411181f881e3121401a83d5038e064c5c385af0dfa2bc41f28b8080eb01cc1ea8fd700de071c5ba8ae700ea0a1c5c4812902fa0944018806f16ea032c55d820b168e069c330863701e603c40c1865f0e12196434082e1038e14f4262856282fb120c128412987e20a0203ac1c7178e032c0188221177a067c06586590d02094c2a183eb176101ce7eb806f038e01cc03a8b7515762b9c105803101962d1c094817d1fda0502110c4830a7a068c12981b38d0219620becbc7038d05060a086590346112422382530cce06ca0a0c6650d0205f2094cfd702522aec0378b75038e0a1c5c481410442094613a8bbc8443071c1058b4703260f6c5d886fd17722d6c32c84e303a20014332872703ee2ea40038b2b085206d423283cd093610245d24141838e2aec1058fee82532aec0a0806f16ea071c55d8129050e2e241058b4701960b840c982fd0602276413a824f177a0bdc17c86fd12da27cc32c81870d0213120a0c20b168e3fb40e3412984162d1c0e382ff06023fb44e7407580e63f5c037807502522aa209fc27515a504a60378ab50252032c5498485006a0c5c17081c7027e050455b827515a614f417581d5167e068c32c86610cbe1a0431b870901e6158c0c184c48283071c0c982fd05fe0c0414381d31406273c0d182c3043608840f782f705f2198400689731432011c0c38f310c561a7209fc0cb090a00d41ec83dd15922b4c2a4813f04ea2ada09fc1c7050e074c0d186590cca1a04336825304a2113c22681b3036e07bc0218049157e10241a283cd070a10842148361158501d60e381a90c220c04105813f00ea2b845a183d907ba2e045c3827516e63f145c28b5703a62e0c29785d880eb04fc0a0853f00ea0f740a08485006a112c0d186590d0219246008ff704fd19261ec81c703520bfc18085ef04ea192410d8653172607ac143899c8ca70f741ec80cb038e121c7e28bd7172215e4143853704a519265b58fc516d1112e0e381d103a62dc413a8b5880eb071c3248b0100ea074456f407587ae2bd42428035038e068c32986590896123c24d866d15d610241a18349070a006c1e7842108522bb403a83608c93121401a81c704ea069c5718afd15be196414381d309c6086c00286651f9607da29fc1c703aa1254324815d0a7e2b8c32982751601194e2428035062e071c0c9853d07ae068c57a86590caa137c2728b2b15d914fe0e3849503aa121401a8287034619643328681036e0024129853d0a7d192606583dd02ba14fe0e381d5090a00d40d186590d0219940028663062e14fa2eec1871e9114fe0e38495095e0b840c986110a5e14fc2ee827518062dc4271821b0ca607d412781b28bbb1844257852f038e06a41808b9516b217660f5821b0a36268a29fc1c703520bfc151828703d609440d9895d135a0b0c10d81870c3e3d220a0c20b038e06a430882ff15ba0f641ee8b4f16aa09d47e28b4516a22d4c5a0852f03d60a1c0e9851b135904fe1058485006a071c0a08add027e07540d186610d623fd209fc20b1686032c242803505c2071c0d38b530cb2198432f86810dae18dc38480f306ea0dec5a581f9027e2d520fcc53d04a609542b18561050e0a3479685db0b461ccc3494141828207e42d78b8316ae071c180853e8b5f121401a81c703aa068c33086b106560d445be41f98282121401a8317038e064c0fc80cb0b5e075424a8b3f03461964330865f0d0218dc358870901e60cac0c1835117de14f42b185610caa095430a84e31df916be0a081f905c20bac6008141038e0c045b8853f84fe074410d81e9134113161298255050e0b0c0a58f451d250bae2428035038e064c37e82238a7a032c32c86610cbe1a0431b870904a6095437b80f10ac61584143828d0586060c30a814b0b461ccc32441f9890a00d418b82e1038e064c17e8301152a2c0429e81a715fa2b7c32f866309c6086c384865313b20bdc2b18499092e0b0c162896d0bb61c047da41f3890a1c7a0a0c14106ea07ca0a0c14117be0dec5e94141828207ce5c281c705fe0c045b6821b139e09d41438b948283050457081ab0cb21b5c0ae85ef087e10842148af5019f034406741ab890a00d40d34141890a) (ReplayFast.packedGroup 6 0xc3c35087331686168c2bd88069023140c282846f2052097c78343938f021e4c3c383930f1520061d3884c8f3f187418786a10e662d0c2d088010ab620423cdc19b0f1a1e7c3cd877b0ab6348a826c19d08de098c783504b83360842824c61d0c3e2972823c983208b08fc4b55043949208fc4ef49e194a208fc4f0504193ce08fc52e499992e208fc4cc503f8c22182456b8fe908aa145281ec125024628da81dcdc71b5e40e61ba8dbea003118480050338c221824819503789ce0daa81ac60907e217c203bc07900ee060202bc057068d40ce75b81cc8b5f095c2d7903182ea0a72817c4e71d0d40b64c783a7130940ae01080fc9fdb1414283860d018e2b9c0bd80a71642105419285070c2218346ed810f07963fb2814c3f107ca2b3a813c5570b4140961589010a0470ac48064e519ca23e6a37fc67d0dfd40861d4835b1c51407e30a818301d640762ad90089e13060c784501b8ad6155280cc199033a0a8280bc3a720093ee63068ab71cca044455c8fb90829405619b81031e1a1b3431e86c10dd6045c1a983d90805397e00e834695672acc72f5013830e0ba474986351fcd3ca61d38f28a023040c79e500f85d22e4a7f7c44515fa16fc7f74bdb83062f6c187500d81d6062c1748e9317b71a84352863d0c962f6a804c1010afa2de2803c17b018d4016075832918fd400623385149ff704b41778ff984ae0b6a7fac199033a0a6a5edcbdb02313fbe37887069fdb02a40c04f6395e20b9c0918f629fd3127426a43e18aae0f824dac50f13693f9e30a855b0b3d3f963088fdd81a603f27ecc3cb1c9d3f2e0838b4a9f7f0ad40dc8fbe9f8f12ec74e4fc5807a03f27dfc25b05353ee60ce83250aa611ba7dbc03700d116962c281070c12183437586890b4912f625e8fb49e3f066c0cc8b388b4b101478f83bb049615522d0c5a50bea16827dac57b0b453e9e17285bd1f43156c2f24f9386b619b27c6c3291a16086c69d46cb95fa1b2c5804f7d886205d420a4f5f814a0e4e08383929df73bec0a44f57874e299a7a4c1a903d50e4e19b858507253d0e1948dee9e7b0ba45d14f339b8a36e41a68dae9c1b03342b04ab3956638341a78df69e5b3cb467081d11a3d3cc633d865a9e5b077c0ec8ca29e3318542ad85ea87070ca41c1414d81d605325a7c2bb169d3c4e15a8f1096f32de42cf4f1184ae39926a5c1110541348e6a5821b1a453b9608384049daf06e40f54ed184ca09fa767cc3d0b36310259fc523167e16923a9c34b19a118162c286051f110e4e3a98392969b04c45a682da94430ac41538a209d8f2ad46704e6f9cde0472762c2b505053a761548b429cd306e4733c2b503d5350e6a1834d1a75397e5598e06956b2ad46664e5784ae16bc0ba82a095a704045694e3b994a3f8a710c0df030137a60568de89c3b395c08e4de980f201f45588b73073d373610c8d81849219ec32d81a09a27126c19f4cd7823a395c2cf4ca58e1619942624c9984363482601c111053d2fde5fb84c498030f9c1974bfb806a068a5fbc6651f8d0d7e1af8658898b126c2624bf3830e2f9e1748e9282c31bc434f414d829a05840a746d18da2052a0d9c24b1e3d047e30481b28237047c0b1811a97b705a40a44bd7868e02cc1184bd381be09fa5e3ca0d054e24d25e1c1311c9d2ec6166827e974b078c0eb8ca4974718745c94b9f9b9a371c28d8dc4972b240c15389ac9727062c7884b9184ea3f242464b85807601925c1c04f08292e0602e81ca96f7040c0808a1a96e7016c208834896d7146c7024b6396c6148428f8c9896c7325c28d8c9496ab014402782a096a30fbc78d4b2380222c8a1aac3550d99101e19b8e9b080e1b9c35f4b4f8c1a15c426885b48cd70c3c33586a0969b036c0c04b4b866e101a5a2c1b9053d2d0e2be85a29683014c6c04b3f8e661c6a59cc0ab04612c9e1178514964700640324b2180a60d1a58ec0cb0e9d1b160cc86c4827f150c09f4b179f3a3d7a319ce9f1f25090612086328a5711d42954b15805a0faa223c035088d2c3e0188b3e89e711dc2794b0983123d0a582c03103451ce623b87389603029479e4afd824e3c4a57ac3ad1dad2b660f38ad8956f043455b4af185ce3e32576c1871e611c9e0ca87268dfb064437e4923815a248a575cd470436347a573c177018d2b9624984951a252b8e1a7835119912b863c283a70f112b7e00a80171bb52b7603884e303ed2b6624385ad1bd12b5e24e849f0c252b4e2be828e8bb707ec2ed4acf8c1a18242aa8dda9593118422c84d4957f016c1a243cb8036042c1e54abb83d201aa55cc4a5068d2ade0df829e956b0d341a88cd695672acc1a6834b1c752ace71083511c3906d624a81b4956302b40c04aad83160462554c4051d9e3c7a550c7910f2611ba517c187031a062c43f49b58a1611ba4d1c54b0af125ce042842f06d924b60c38f328e9f14f41294739869a3b42396c2e102bd15860188e5f034512de373872e896b0f6c2b04447888e113425b8ec7065612d478c44b7888e113425984b71f4d1ca601a874e8e3f11e40ef8fe68e2706542398fb88dbb14ec2b04699805a1aa2349c543050e094a33fc639023919b632183908c4f0144034456383c20692200c6290c4d0ffe29e8562871b2a1411f89f2871710041ff838d071626ba335c7330b4519a679085e28ccf)))) (q (q (ReplayFast.packedGroup 6 0x24422d2c07b0131141600a80230131133e0078b3084c708f44f2411b8236058e04a8928829f0bdc07a815e8237017c0b185071572140c282860d099e046c0a78b4d083e10cc1b3839304c60ad47fa4263899e017c13188110f3d0e4e3c58b430f0e1e4c7508794829f046c0b1805f2066053c0308fc90a0e105c12f819b0ef61e143c68ae11f19097e20b80611f92133c02f85071572140c7f6808f1d0e20143d9878b16861e1c3ca8f150f1d053e08d81630a0e13ec0a787890ef61e14570877f1ebe1e420a7c4fb02c6141c08d814f083e0184267805f04be40a20a7c78b0efa2d0c05283928237058c26785070a06141427d860d02362d3420f843307e20fcc0a782a31fea1ebc06380a704c63b1417682b110ca040c2d247af8c1a046c0b1814f05463fd428385030a0a133c5a6841f08660fcc1f8861109f6023c06282631d8a09fc17682590276060407f82b10b4b1fd43e0884f1a4621c481e8309014a0f2e2228f92829f141c282850300be133c5a6841f08720f2c0a785a50f5e40a4131904d0f3d1ebe41581030f5d169641681030b49053e1e585070a0614142678b4d083e10cc1b3843900c23f24306814f018e401c0538b91209e20020a7c5070a0a140c2678b4d083e01847e4808f1722413c13183a7029d0f2e28385050a06133c5a6841f08720f2c4c28a5314c2040c5e143cb8a0e140c28284cf169a107c219836700c23f2430683cb018e401c0538b911a46200680c8263a052376c1318e4e8797141c281850500be133c5a6841f08660d9c1f883e500c23f245c88d23209a2004567411b82360ac40b183cb0236105c267805f0a0e2ae428180610c2214d42578a09011e0314402843f101a286c3d982e105ea009c5d1813b1de92036304860d064a10540c580ff17460474170863f0be21cdc81348058c2203147438805081a3b4a402c6090c1a3df23d9c5070c1a3f646ed47af8f5e3cf441e45a5907e3cf43d843cb82360ac40b1811b0796107c21c841f099e141c02f8535095e213450d82e10b4a40a43d9900704220b3447947b3818a255c78345a5831620121e5c163083e141c0308fc90a0610cc1b38b90829f210c3d9901110a1046e0b184cf0a0e018402f860d0b4a046c41d8839029d046e2d28163099e141c030805f0c1a046c406880f029f3fb46ed83cb1e0d046e0b185a5082e141c4f3902d1a463d5c0c180eb023618ec32384cf00c2286c170814f011228268258fec93cf017c819816300c23f2402f85071572145c05c81cf0a6a07a46e38db91b5e3414024849b0252086c69c870d207116960b184cf0a0e018402f841f08660fc45e98a13107620e450789e7130a290c5048a5314b2376c0c18445014a1694092862c97a70fcc1f884cf05462034407827f04bf20446ed825f0152031a509c163083e10cc21c80611f92141c2818367172240b41d38a1314f604045e1c619201d2e4629a81e920752dee1a68fe2969b0ad47dc44cf899e14d2476c2a911d9245e15489169437085c04780c516991e06154878094030be410b480f854e203a406c2a710192746024812882fb0bb412b817c933315ac12d827c92af184406dc0db1c4124a617b821691e7184482e86d11d7921d609a8bc28f5302b4063416382c6084410b82ed20ba1e7e05380c689bb137434e479b8c3e0c3a3cbc29d03ca0a82368c08320b9058e74e80c5011e0254044806100be18345e98b4d05c21e6c0ba8fe9207e0a8c0f282a104ea2e4417c82ed02c6009c43a813b08661b443cb823f0ef51b464798ba30f3e41ac0808a010d4a1ea4325892c82c7023c74e8fe9018a025404486110c1213ec3068e4f1ef204cc2aa843f136a105c368816311e618747e5906b20a605c434e8a1b12523e7c4ab41639746058c5bd8a090c362742368d05513321b440c18b7b0202415a81fc60d053a40cc0f54fe9833a037c727479b811e031474e8b4d17a6018430881811fd209d40f282a30c2203140c080ff05c23a7404780950112018430482f9056a0bb43cd9037207e393c0878f7908621b447e5c8f3174641ac35086eb20a625044908a1b126a3f2c4a750538c3a23cc82989d189762742368d0551332060c81e86d08f3703fc287850b16e641a41cf8e7f086621d44798ba30f3e1e5c290879a90eb21d411f87f2a07f118c23485149fd317640f58e5300b12d361078b4d0336393a5e9ce9d018a023c03086110c122b5c7f481e9207e416c22a845b1c9e034c8348bd2a0d718741875069821e2dcc20f839f086639fa74ec3211d392f4e5e98180969b1844304820f169a417259fc4bb0c362cfa4bbc2e512ed419e6f3851b1bc9320e1bb8c829d3b0c8c80089dd815a0e7a335c61d0cd5274611f830f0d421a94399864b13a2266449689dc93a33a742d1857b13a1419610d84c4a0c70aa4490405980b240ca830ca5d056224d273ec609041e39f482e4a1b8af615f450d505f956e3e0282ec4e90411416e2438fe8a0b312941a15055a0aa255282bca23140e3dbe30c8f6ea0ab08fc4895053847e2422479c187031623cc11f88ea991b323464b837518fd282608181011411414617c856b0be121365a1884d1a47213c1d3883a909b062c4268d23209f0e9c3da88452022214a5a1c787074e1e2a402c61d061e1a843998b430b4615ec4024d238f620ba441f484d8c3a) (q (ReplayFast.packedGroup 6 0x36f2395c23f134911ee23d872a964f080462444e989d22c9a611c485199d26e60ac89b89807163c7df4ad385562b4a5e1c5011e192e062ca8c02914712b45c0466d87aa3c721c5c4450715097e222866c81ab097c17c80d50c12127445185f081ab03545e1825f0e4e0be4304860d0be215ac2bb8435083e0f4c5c180690126085a5c1c0531705228e2ba88a2983f33dc0e98cb495bf0754676437398620dcc1bd837f06e23092338c67115be0dec1bf8c1e95bf30841c08dae8ce3371c6da837d1845072e28983231da240da08fc3711b59035606a825f0a12072c30686710aea047a338c67101aa16cc29a47278026006c03446718c1217c406a850904be072c769411f8ad615bc56f86711d560af206ac60905f217c4135856f023e097c3068f77057a2d5403480d5002e024c72b872720ba0852769c60d105610e420f4c3780763f22616c86310d60ef442d4373985a0dcc1be8dfc985b30b41b78c369da3008c74f4ecd87b206aa6e5cf2d1b953af600a801d00d13ac60298ab890cb2194122823b13c93a3601c8fe49bc30d2c1a88de0931b12941ca8b20839701440e54959931a2562625c9d905c625b2624c1351179274662489d1189531261eb83dd1891390e11d824513dd372e6588d8503aa33ca672c3f31fc925664be83a913051c9e17c89588ce3339415e44e589ca19c439349bf937e0ac447d4903920608fc47b49ad933a08fc4d64db784ae0b62593c4a7164d339e19484bb06b637ea672c26b05412f6e0758bda8a4f3b7476a852698ef066c10749cb934208fc4e541ab8356121401a8f1698e331ac63b83d718e1035625382f9041e08bc75880d499ab11e472149599e3e2562667c47d08ee339a657c47908fe12147054c4786de346a0e5c4a703952f4e671837519b52cfe0ea8f3a9437286c1ee83d91b95286e6db83db1b6127461ec8ce4937300f419ac3ed066924ae6678c4707b63352451c56f09b121964cf823f137921461b78cae909b26f41d489b890570af41338d4a901b142c73f89dc8ff70674432479d80660f7448246878aa621322f7c27b0bde09fa259c47d1d19097e25985090d0e141c28182f91402024c0478095041e40d478d819b0412214445183210052107c40780fd0a6a097c3ce84af10191a1e2698bd28967182417c85f10ade286c107822f1e3e26bc286851314023a1c04a8a23012608640e780b9125639a430485f10ade203c49580290aee03f42ab831f06420c9427d860d083e1e7420a80ff105634e43438ec7096611fc0d0865d0cfa092428d8e2706ea380a343c82b00522d0c4c681831746047430e82e30d0e1fea259ce39167e348470d84b313a120ae01487b10f0e1ff40c3861d10553a761b8837b1ad9286e17c8e9d143534e675e8d391ae60d2c6bc4ebd9ade35dc1a68d84931b0ec41d3898c9cfb29741548a0c9cbb3ccc1a8834f1b5523d6075818305564022476c8ed11e9168630e85a1062523b615888ec92430aa41588920901f1e044074e518c12183480d4e458c3e0c4a3c0c2b10f0138762b782828a4f187c2934d39869e0d446b54d138316045a5e9c60d05762e425e1c60d172315bc2da4b4d8bf60b2a598c1fd011e0842570c5bd024625d2511c1fb05ea083a3cec79d10761f04691900510b925d677d85e691eb25d415388f492af255c1324a0783f60bb410749af85f2256630485f1023e15ac74f492b8c12416c2f8484392560a9c503480f901e1e72408c84305051b464ac82a7144518d630884e904121b4403f81808b4318d42d047859022085c176811b10221e14281821116460822479c19b0419012602481b691bb3f3c10848a3856a20f244cc2ed042d1e4e0818e1d1ef51e163c2881112511e3617289e68f0b2044500811b0efe1e343c9811b0f0a204412388f3056a20f40c482b1047a25bc4ed82e91d261a743478ae08f231a54325812305ce3e5a3c6c8111402046c3bf87930f22046c0c587850c3a0ad441e889911ba228c45a88c305623a4c348878c91bb046c3c282b111b91e3609185bd09f618345788f2b04960874732829d0f1a03fc221857b135d237640882b5107a062c108811b113207b446e4ae19de23caa521c4f71f35284e7288f2a91bb08fc7498d6909ba225a3c9c11b11ba0b843bf87850f26279e08082ab1745237640882168f3f15ac14047938f3e1e4a408c8dd0236024404b881113cd283e01b809891330b9417488989413105420f49e785ee1844107819b20ba04b473e8e610055239e12388e69057040408e86878afa18e431f86870e6e2b4c2cf824b0aae20ac14048f3847a27f2473c23d13dd237608d8b32917f235411f88ae917b0bb416e479f848e1e7a432c9570055016630880591d9a0732428c60920a2047c6ed484d81c60f4a2d2c5a5041d210e1768ed0907b182430682ed1073095c81882da905710e407e4811803e1eca08fc2f9023d201617b827c9003039c14147f58092344a3d9c03700c91e4e3c988bc8f5f1ebc1588e5c8f5f224c15388be81ab1844304860d05f2083c2f8819b0ad626d427480d48f3f08f44e94793847e22a23c8c8b9047e23a2131c24704c519ae174866a8f131e24465478d8f221e344584791847a091c4fa478d847e23723c4c23f11591e163c28e45047a27ea3c2ce4511cd1dfe3bf8247047e22023bfc891047a) (ReplayFast.packedGroup 6 0x2b542228443086610d419681c9081a298c51e8a7107620ca42ad8a6d153e2ecc53783db09a62ba47308eae881b020406b842908661b4c19681c915aa10b421a84370886103428383990826113e52283b114f9104e209837b06fe2ecc55e83db15d200f4672441397760f5c5fc440d88860e8c0bf80ad0c2616a41a183ed076629542ad8a5287db23842ad88de868729141d988d283930d6456a844317ea2f2c5db83d70696291206bc0d7085a02041ac81c9072a2c0c25084a9154a184a0e4c3431b5a128455240d781021114220844314d6293c1ca83b10a622a22040c6d30392035c0408e7f06da004419883ec8103035c0e4808106cf02141b643638c06059c0b885f91cb10bae30683950829020606b81c906ce0bac204808102fe18441d1408185d610340e4818101023f7a175c0d703922b5422082eb07e639fc1b3858d07ae0df45238a9306962b0419dc41105850bae56a80d7039239fc1b680810b1a0df42408aab152600cc0c086af08220d2c56040d783920d6456a8429085a10bc19d84810ab20d9420b841b086e035c5528bf505d60d6455283230da611ec01c810f03020e5c1cc84150a8e113a06bc3230da6104c01c847b06c6043c07e841501ae128424f441395aa120419383230da60df432b862907ba00cc19583b300e61e24283861308260d8c558876a8caf1aac36b86571e3a2bda32bc6b30cc61aac36b83dd177e1bf458f462986f62bfa175cafb00661abc1be834b159a2f2c20882ea8b1b0df4565455983920cec743837b0aab0df4568449f8aaa11ba23dc015004e03f223ac01120550fb655e837f17750d8e24f858d08dd0cee21681c906b21b4c20b841b065a2edc54f878917760dfc55e8e551d0d07261ac86d308ba139c1f6842906c60cec1bd841708360cb40e48bb686770d643698ad5088a110c5ff8bf91f4a2eec24083d7177e1b6435b84750d5e000419d8b21179d11d61a58b41179d0fb627383ed0da60d645ff845d08e90fb622e86d307da105c196851706b21b4c20d84d507710fb61f684e708ba1b4c23ac41b03910fb627384eb06b21b4c56a8441154a105c296861314fe102c5fa832d07ae2eda1dcc37b176d0d6656a835906f60ee41f6837106fe2eac55e807d079a11d45d943cd88120f942148fdf08ca0f3223ac37b08ea056423d8ae90e4a0f6c79d447588ea156436f86631e2a2c4a2acc53b0882110c5df83c907aa0f6c0648fc515d1130602987b287730d641bd86d307720d3c26043b986b20dec36983b909833e945d343b986b214641b88ad506f611d436984450632124c59786bb0d72188c35b87090c521b5438583b909820dfc05c85591f4a2ecc5d58abd00fa3cf22acc47507ca0cb45d58abd08522cac3438eb909be2ddc2ac81970cad0d661ac83ed8da63e921accbbb06fa2cb45dd8ad508ea12bc1ac83d70d5e00cc57f8b6f0a6a14841f98a4886b30d641b78be086b30d645fc8f17085211941f68f2d15fd2b161ee8ac517b226e45774b998a0e3a5a596c6d306a23e945dd46d3986e1b4a592c01b01f91b4e22a8ad5088a2e645928bbb06fe0dc455e8bab16562ecc59686d90dae1b4c3928f7b180a0ee279ec47b177e02641ed8f3c9ef702e422a807d16562ecc23d8a0e9e7b00f45744f3b8dae2efa799c03d200603f2796c3dd07ca3ae2592cad517322c9275cc441148d2c961bd8b2487db0fb475c4f1d87ae2efa592c471164a00d478e86af87ae1aba78ec37d06de3c72357c32b0d5e2efa78ec4551e2f2b445f08b2b17f12efe22084430a760f02175c2eb1cfd2e665df8bbb06fe0dc455e8f17175511ee0ac815d15d211ec5cc4f1788aa2cac5d98b2d0dbe198c58984711e2b1bf478a8ae8965b14ec220844307920f0406480cd07aa2cb45744f15806e0fcc0ac80fd0e4e073c0d04f0d80fa00aa76ac07b0055301628f8b5c977f0d2c22d845908aa114c1be837b06de2b445538bcf17c23a1c1cb803700a62dcc73f807d1ece00aa56acad51daa2efa56acc0506fe2d4456a4b2f888a110c5974efb83c22c1277ac3d5065d3bc62208443019a0f0a06cc0d900553b761588b789dab0dec60242538a86094a03ac48500e913960ca84e48897021c2254ed380ba3b4a724ce4903993b4e25683469da3117422a84d88a9f120c7d445478b1a184c2a784148a8b151c2a286129d5716ec2f0458981ea03e476045878b12161c2374e5f862605bc350863d1935397617082828c6306341538f51161108ae27f822a8187063431880c29caf091c7224dbd820615ec30e83130d4218f43758733155a3e1c1ed859e9937062408e4c1f8c0214a2011c02306d9199e24086f70a7a199a45fc8e7117d259e4b38c1f03c2076c64d4dad868641646b9c4a90c251e2656b84d484c7098c3c44d078bae08dc289905899db3e740158ec100a208da667c1d103ba341a65ac18d062130c66188c948b4306342d04cad88be135256fc4631cbd015e22f805680cf019c02680530745259e6b08adf19511c866c58d7307b231820a7c177012a057c0a780f90151109e24283d9019a3ec21c8c35b09fa185c27b85bb0a461c8434d86cf084e05ac1c8495b92b608fc4b34c49893a3f6a4afc2e512bd30c663f834d1909309665a8cb1069e32b24d8c9b105c625824cdc2e5133506ae1ee81aa934b3ccc72e8db30696))) (q (q (ReplayFast.packedGroup 6 0x2a22011c441004602b405880b50836156452c40bd890e14b205ac2b30046165c05880b5015a05fc0bd80810aae180c2fc82eb095e167439b86e5072e0e641a58ad90f662aec5c08ac117162d8405e87ae8733121c2ab83df077610543038e550f110e5e04085570c0611040b381710bf224cc1b2c2b119ad0bae01180b10eaa104a159c0230b2e02c4056817f07aa0204220839b081e151430985ed0af2121c29685468163008c0bf83d501020bac2a28437083610d42bc8471090e14b433583d501023ecc05880ad072e10a40d683650d560acc52e43658a962eec04c855485d7106c306802302f60e6c20a80810a920e641ea84350cd615e2076c45b08da15e2011c02307aa020421b841b1f6603b4206865708020d9419183d501023ecc283839505aa416c2c6857908e2116c159842905d6152c08742b38102155c301816702e217e41bd86ab174e2edc5898983126a2cbc0758b790d7a0acc5e8458d872a141c19180810aae180c0b381710bf211b42a4819305d6043c2a586ab130624d450680eb05562de22a5cbf917760f641be8aff007a2b4228ccf610bed103621a8022867703ac76e40ed804610d4011843701da02041ea8fb308360cec20683a30a0e0b5482d898514ba24dc35580eb1d1a2bfa206c40f072a39e219dc023086e03b404083d51f66106c19d84018746103c1a0c32d085a184a19dc08107aa3ecc2ff816d02ce17e416a8985126e298451480eb05ce141c82d8a5d0d5625d2196ca9f06f62a9a076c08107aa3ecc32b4023865a0f54040844101da008c1d0839f0a16141c190841b06820cec3578a588683122c199801508dd0cee20d8441067619ac1d8886908dd0cee2208a57067624ca011c32301da0f5404084411f66008c1e98409004e0e8c28389b5090e06b452b841b1266296419dc2b10681008e04083d501da3ecc2ab86030882059c0b885f90836008c52c893306760e541588b79068203ac52b89810a5a10f41f6c4870af10d062208a5907aa02042ab86030bfe059c0b885f916f2167c075873113021c5421e857914b6121c35585e08677110404083d51f66008c499841b14b2155c301816702e217e40c98a0b0556335a196c50f06820e8a011c41b05aa0e8c1a0802285ab0204283839520b606b62068351069e2e9a011c0230746103c17f861309d60d9c19d40238836008c1d1840f06a22a7c30984eb095e1044076808108820cec2f6852d1776174c28c8f7505aa25445478997143a2a44349901e80470e8c20780ed010206b454f8bb70046184a0d6c3a3081e0f54076841b010206b4309802317ea0f6457d80390676034c0a980fc804713ac1918487004506b655284871caa1352076c081065a15a42fc817102ce11042ff860301020fb42a4854b0a6e110c2c6886d10de254c359854506020bfc17e81c71fa22a8c54d8a990d0a27e450f8a37035a03441e480ed03de1002359c4410a0e1abe1d88a8e8d270ac435746858a92152c29b84410886071c5518a9b152a03441e482770dbe2a7434286928b1b17e40b88167088217fc301808107da11943148e7f0f521632357c2a31cca0aa448f4629856202042ab860302ce05c42fc8cd687db152c2328557083624cc52c862916f2167c07380eb0e62260438a856b14b639fc726872d0bc90cb604085490a96115c1ea85570c0617fc22085f90742141c62483ed065a295c20d851912662964314859f0e621c5472885e114b518a615182ab1cca282a196c3d50d5e18a422b832c8d5f0f54040845718920fb41a886ae87db115c19683ec8d5f0fd45dd46ab86f614645db466b8102122c32bc62917c20dbc5dd462986e20dec5d5422384462932099c13300551736791830e8b933d141874023804611ba2c6c3b3111d15661d988e48a8f15642a38a568ab30ecc1d888e2882711142208413076228fc0568547876a2322209c445088229cc52b80ad0766238a1dcc39d073e18340bd841486c703ac7b1435982723c2a040c081088a110c1ac83b9083a0d8c2a3841314c629141d88343173229f22a3c435088a110c52a8a7107620ecc5468b9911c1104e1ac8081088a110c2098931127a0ec41d9894f17322232209c08106b20d8c21b841309531114221897f13160ec41d9899517322282209c6d307721074196808115aa0ba407585ff02da059c2fc897508260dc45d5436386b202041b143ed97ba0dbc5db43b986b20204369844508860d8c21a8433065a0fb4531834307723a5a1f6c4a915aa156c1f644a9888a110c5378a5307720ecc74b88de87db2b54222844314aa29c41d983b91d2e0fb21b1c4410886293c2218441088a29ac1d883b315122e6446d435986b2105c369832d01022b541b1841387ae0df41b78ac486c702045d5837117750d6620d841706b2104c1b1449f8b92173423744138836105c04083590c0611140b38413086a10dc24f8547127629a425489888a8f1114040841708360d64209849f0da60cb421b84350c06059c1d983b91d2e222c46c889f09530ac433543b986b21b4c30486110a0e1e241dc8bfe893f299c1d883b315062e6446b436394960d8c4974413882e1104540894706c70ac41b1440d97960d2c5db41c9815a0e8a06bc2b306c5020604084450882110c06b81c914d6293c1d883b31512248c46d41c9885e10a406b80810da6) (ReplayFast.packedGroup 6 0x10ec3da49319e8a2fca497c4ff1095247e1ad87569237208c1ac88709037206c1ac886091df061c092814891cb16ec30c85e48d231a4457848e3890a2fea14dc58b0535138609682d68793110c22083c8834f064423f84e11f0a069a470c0d51db50b6e12b829b0532181c16d40498936012246fc8130326219a31dc63b12cd236e17c820e91b302641b9476b86420c8c3b548d781120dca469c0d51e0123263ca83590f0522861918325102a0d64417476f8eca064c3b7489f89ee361a44ec7ab03261ee2437c25704f921b60fd820c90d3144c1908323016e0e92415c3210646141c1d2476b8a0e0e723aac0950ed91cde12b817e8e63200c0c988548e5b1a4473d406d88a6117c264806c896f15ec1588f87096e167a395cbb10505195e32b805300d63edc05587290f523b4a394cf69157208da392c275042d1c2e1738a128dd331cc6d983d91b91195e32b806a8dc308f44cf46d584ae0a8232bc05300d200e475e8fb70cae1b5445183210e161ea432483470dd2114c22f8b810e6a01b448186e1135a04042be818b0c3a335c5c985571cb91c2e0298fb70cae1b54451863b0dd21ea432446e9857a1654415821686ab0d545e146e585ca3e6a370c72b1399195e36a80531da21b821bbc38106ee2f7a168c4ed05a2082231dc63b174a195a1a9c6c106520d4a370c0691f6e226425446d58daa014c7db87a88dab106c32446d385360a7c8269006884b07ec21246bb8d7625ec1748a388d770b8c4cd46b98d66334c1b78cde8d670dec1b88cca84673da481b82328adb16140818e6f1e0908ce386823288e732bc6118cd308e633422b3c5670ada11ba28fc51f0a422daa28fce030a3e382a357cf690e191aae6b3906683ef066c0298321006e3b52003c21b09c606d400381f686bf0d7c621835f0d5630f2349c37b0d251aae1af837b18551a4e1b88dfa8d0f08ec12188ae8d0b1a1464f81d919a11a160ef81d11a1d19ae33581df03a23462335ccdd03b232822acc4650ab1195e31d8c9d03b2330231dc1df199d18a604884748a1314243c24603842e01ec10745ff83ba17e624287288bbb02ac11b439187520e422edc3b51ee1169e2ca8d4a8b4710a4343458d8406173c16f455983fe1d02216c4eb085a0db22aac44b1d060da22a5c45f08ae13522a3c381186e0dfc6ca453388520f4a296c2e31dbd12fe09182e7029512a600880371de5046e74b86db13ba143c0298b030836046c7db415f9f2a057a238c45f08ae1362227c54d04c91096176820c859f0b3c132441380fa3a5c308850f1bd1103617685da880328844aa40d9807203621f1c61b0d421a8c399871d183e168a16dc17505b50f7e30c81250bb9096e2c7825b05410b262fd82c8878f185c52143bb943631c21cdc18b1ea10e6618f837284a70344129439788f206821afc35f06fa0e0471c435f9c160dfc7014343831636f219dcdd71ba60d3c6e742eb8996134423742c188c6116c26a42b3890a11e46d941ad88ba115426a419585fe0424710817f8b160a72005c00b056601bc5ba8b5b032a05fc5a38bb9038e0bf430882ff06022ed4297851b13b6274c1608287172e2e241398072801706b400581e905d5002e5dc8b1108fe065410782b300e601bc5ba8b4709c62d6c0bf81c717120a1c0d0865904f200143408bbd03ee002c3a742eb832a083c159807300de2dd45ad817f038e0bfc180899d050e09cc5c442b3832a39da0d6cb5b038e0744588419597720c0417e8fcf17520dc45d6417f838e086c5a341718b5a3b620b6c5011ebd059e0ca80710c41053e06683db0a760f1a09bc35f034502062fa85f3077a101421286f10dd101b66ed85328047110c2208023088a01b4535841b010229d4175893e81af053c752406d80460204222844308663ecc036841b0b5a28f432481ac80db02042198445004610dc21a8fb302ce25f44c488ef131e25641d9832901ae04dc44e8a9f12c615e42a2806d0f0a2d720b3c433086a107c04084450c06008c7d981371346059c49d89451286404c15982a31cca246a0b3c081086a10cc2fc817102ce05b422285ff0c06155c011833b02fe28ec7ab82e905620cb219dca69067629ea09bc455004619ac74383430aaa2eea099c13702650d9601b8f0c86870dfc1bd8abc86833d942f2432d8bca3c8483542d59e420c4205ec08b0bb9008e04083f1017a008c221844f017a008c22182d511a6248c05a875485ab110c01180bd01720d0a05ec2d50766106c04083f105aa008c2208a47086a3ecc1da8a490a0e02f216ac08107e2008c16a844108362a04314894685d7155c301816702e217e41b242d58836008c04085570c06059c0b885f905aa24bc1b28a4a81af12fc06b42d581023ecc21a841b00460ec416a82eb017b02f42bc832d0a890bae0408fb311aa02b42008e9685ab02047d982d50cad02c67d382a90e8a1ccc7f3402387aa02c42cb8023083d0ace1549012822f04e42e882da8163008c1ea80b1086e0acc08b841f0046020422185ad07621d544a74117804602041ea8fb3086e107c2d385ad035a2c0c2878117068212a208bc0810aae059c0b880eb022e18ec370832907c50ace04085570bfe05b40b385f9088625fc498817f086a29520bfc2e90a3102d62508b028163008c22084431516293c2208023088602042d687550762)) (q (ReplayFast.packedGroup 6 0xed40c682470482136c3f284fd10d224ca05fc391016220642ea832506460d6405f40bd8baa0c941918359017a02fe09e843e817b0c94191835910ae13dc42d876b10820d6c18f83730f6e0bcc04a876d075638ac2ef8de281630e4418f832302ee04bc05887b7086e215c05e84f710b61dac1b988410112025457e876d0dea0eac051862f031a02fa05ec12f01620e440bb866d0c2a1edc05e82f7063e0b946ec40bd8f6e0bdc3db843710ae16f405e8ef70dde1cfc37240bd86de0b946f340b18cda02f40bb812f079602c421b846b08b20e442bc85bf0ab618542de831f06420c8c192857b0afa213c40381270bc23aa41dc894e8b7f18547d387450e661e047f340b18c2a227405887aa87971a5c2df8321064a064c097866d0ab618542de817708d611641c880bd0af210dc3dc844307961c0427d831f06420c8c1ce87b50bb63aa234bc5bf0cda05dc21b889c8bc30c8c34b8ee30dde1cfc715837b0bc11a5e1ba85e586de38f22dfc325025e19b42ad846b08b20e4405e8579063e10fc411815d02b20b9463c43cb8c2a1cfc7d3438990ba24bc3f0412f817a0c84192812f0326219c336839110be0e24439873b077a1bcc3758f870f410e2605e8177086e1f0a097c0bd02ee1f0c21b88730cda0e4442f812f10260e24429835b063e0c8c794883e871311041e5832106460c94434876b0ff221ec1c4861b0e0a1bb449e83b910cd0e2628084ff10a61dac43d412f86460c942db85bf025e21ca0bbc0bd027a0e4421f81770b7a0b8c1c880bd10be19b41c487a082ef19b41c8832106460c9438386070c1a10c40bb869705c60e942f28ae68e0f0c8c19287170862182434b82e30f8219b41c887310bcb022429887070c2a24b432587490bca0f1c2ad885a8e0f02f433683cb10a621ec222861b09fa1c1c323892c8e630e441908325200e282238bc321064a05d420a8391083d02f621a80bc8d2f009400b813d11911936158818b1cad176e19487b0871318741588bda817b1c5c2ed843d0f2a16fc220866d07220c841918325017a21a430e864d0f7e212c398835b15fa218c616869b0af6384c71283890e09193673980bd8bb610f43ca831f064602f43f887a70ed61f8457e86f90c9a235a05ec5db087a1e5433680bd0f7e22743b587b50a0218747f740bd8e2e176c3ca866d030e0b8c05e876b0e621a5c42286cb074e20b234bc61d024e16fc220857b0e761be434d86a70d2e1c14188821f05951cc617181870cda18740938321064a064c407830f0d4a192c34d814915fa03ac3c540bd85c618740938321064602f44ee884b0d960e9c41b40bd8ee637ac05e47178bb61e542df84410cda0e4442d86fb0ed6210457e869b1ce61f94280861d0e09176e21e87950cda0e4419083230c361eec37d85db09f613f41ce88408df719b41c88321064a1cc22edc5bf0882009418f801706420c8c38287011fde1a6c38b88411dee21a44ee87e50eda026437d85da8f7719b430d843d0f2a16fc220832106460c943dd889d11b21c147f7869b0f6a1cec1dc87b891b30c8419184fb09fa0e743da4877984e21dc61d47bb887a009418f801706462364190832313ba0b8c0c387950cda208c044892d0c8a191c377869f15fa1cec83582a9129d1e56336831f064610f43dd837301120b8c0c3892d0c8e1a7c3ca906a927b0ef477247318af615f4398487d89fa13fc3b488690ec521c627e84ff129e21a44a1485d89fa14043f8484f86420c942bd857d127d1dd618f832119160f5c63d466d872221743ba866c90770f746198159191d19b6336876b109e0e4442e846b0052116418f801706420c8c192883b10e210d421b85791d52348c70083db01fa31fa41dc66d0ed6213c18f832306b6348c6fc466d804a0c7c00b83230cda21f421e883b11b121de1eb8c40907719b443e843510e221dc1c8885d063e0c8419189dd109e0ea41ad8df90eeb0ca441d466d90ee0e4442e846b08b20c7c1908323064a175427b85790cda277442783a91c7a38141eb8e348cdb11ac22c83910baa15e442e887709ee208c01280170eea02641da81590cd9237e06a85dc8f830c84191893c872310e41c843cb86420c942bd894687270bb412b827a87230e4c19083230796237c48d89510f821ec43df84bb08661eec4ee83910f69254604a88229237007c00b806490c3110c220886091bf1dac190832308761ed43d88433082e0e9c3dd8ea10f710f2e1c9843b0f850e4e1c987a110fa060c46f82b10c3a0f2c43d8417107e219c25d8e5a87971dac739885308661fe441f80a510e614041d383ca91930264411c32307311e0e1588bf287270ba40c3831f0646105c4a8839306e602240a581250f0610cc430902510e10e4e174861906460c94323864b0d3e1d245f9880f07263dcc3c182b112351e0e191832511910e4e151832106460c9427b882305621e643c1876b06b20e4a411c82310ee20f4298495185d218642de89510c8a191c325868f0d3e1d245788bf30bca092c151855707e609fa4a8c31f0646235e46b892c929f0c8419287ff032621123b7c321064a1dba46fc321064a040c08088de928f15f446f479585621e524a2c5bb09ee17824a1c321064a1f540c987e8913b0c84192857b0afa227249fc861032620221e5c125079524f605683a492771d242f249339082) (ReplayFast.packedGroup 6 0x20543fe812f02f60afc7628ea501f90afe19182f905ee20fc1cc87b109ee022477e42278162107448d83cb08360a8c30f82a7044e201c42a884510e204bc1d680ff06520d5c36186c10c821c6c689852301ce13dc14182f910cd089e058841d12360f2c1518103044e21041d8832906ae1b0c3208d1301ce03ac14182f70f69089e08182a30c3e046c18a831f075a13f419b84071d360d542fd857f0b021afc36186c10d1e1b24320871b15ea0e3c68985290a4605ac073830309660a0c27282f70596206407587ac82ef02c405c8315063e0c841918325106e202c3ae8193025e218c07f83cb083a212c42d8337074e0ca41aa84071ad633246f68df70afe1604124835d09061bfa0baccb109e635ba0b4c127024620bc21b87b0827f0f5c2a7411b92360c941918359054e046c4048441055a05a40c582fd054602c4014801f07961ffc09f80ab1d1e202c20d8113100e1ff40c0810315ea0484321413f8f9202c400f8461039a04fc40584d303d504fe1e587ff0162106c40387fd02060cdc57a86cd0dd60e1c201411b844e05a41538177023602c4151841d02ea0f2c09f884082eb02c439b817b06420c8c1c88768827f02c420e832506460d641e58847129e209c1de832506460d6415180b10b1616bc12b829b03721f8418f843f06520bbc0ba8dd4823702c415182270b1616bc192832306b2107408d813f0ee1046e11382a30162162c2d7873702d205dc20e8321064a064c08d82bf054e04fc05882a304ae0a6c0dc8321064a1dbc3b187670ebe0ef419b82ef1bbe05d61818174827f0c941918359027e208a15fc76d12a21eda08dc0ff064a0c8c1ac88610316046c092862d0dd60afc433885f107e0ef419b8402857f062c07f81250ca21bc448f411b8052005c09e80fd064a0c8c1ac82bf01620c7c190811b10ae2284075833718f6321c3ba8c850b5a0d44644417781620a8c12b81770535089e05c891a82eb02c412b829b03521cdc0ba82d703da089433a839304fa1b8c07383e082d30ab40c582a7054602c40b48869044e028c3ff87cd0372095c14d4227844e0a9c0c582ad02d21d94747880b10d21ffc192832306b2202405887fd075a106c40383370162106c4038321064a385c1c3c41d077a200a113c2a703160ab40b482a30162095c14d81b902ef005c3134169854602c40b4858b044e16bc0bb422781360c8419180a101460e443f0417782d20a8c0bb822701620e941c387c6874b026c41580b1014a1f341c3c83d0aa1089e0b4809b05460c8419183870ec61dcc43e8227072320f41d24387816205a4192832306b20c841e58389044e1f843f689430fe210743ee87e5075a0cdc1de8e16844f1864058816b064a0c8c1ac80a5108e253c425873704ae107411f8175053621040d483bd1cd61bd437c86770d4e089c18881ed05c20b5a0bbc7f90eee0294429883d0f8105a619083230faa0284052876513ba1ffa097c58b053d046e1918325103502f620281691cd502c60588323064a046c0bb876b017a10841ac8817074e228205ec0bd023605dc2358459072204bc2bc876b0cda0c8c192843f0772108c1be847d1c5a0e1c61c447d86460c941eb883a88470c7c1918dff0ab6214c1d3883e877304bc1c880bd023605dc23584590af21dac336831f06de0dc41dc855b1c1d0e1e1ec8159192505de08d8177070e02f41c8846b08b20c7c19183250af2108c6fc83d71c49108e1918e2a870f02f4058866d072211ac22c831f06460c94211842106b210d42bc88250ab60e1c703442382361dac05e866d072211ac22c831f025e15e41dc855b1c7a0dd470343b990e60d6c429412f887a04bc08d43878652228208dc3b9064a0c8c058811b10420d6405e866d072211ac22c831f070e30b421e857910f6156c7208e3706f638221c3c11b08460e1c425442382360c9419180b110420d6443580bd06b60c7c1918f29106d0ee605e811b07220ee442587bf00520c7c00b80fd0f32405c41b43b982360c9419180b110420d641c883b907970c8c19089dc87731efc012831f002e0c8c19280990ee6022c1c38c2d185230cc1b78c3a870f0c8419183250771046e08d82f5863e0c8c17a8d6d1afe0dec74242f5863e0bd46ba836f1b0d0bd618f83231d3a0dd46b742418b8e0bc42f8411b817a02c4336839108d611641908323064a046c2bc8823048e08fc1208359104a1f642ad84f710d2388c7188e3d070e205a120c46b08b20e442bc80bd0cda0c7c19182410ab613dc71885e51c1d09063bb813f812a10fa08dc0b1086a046c40e80bd016219b418f8323047e1f644348ac9102a339c40b411b887a171c17a823f086a02c4012831f002e0c8c19285f106e6026408d88d30fda1f841ad83a92042336c6f18df91c4a11f401a8303027e36fc1358d9a817b02c433683910df6206405e885f0482216c30d82f50796091c11f876d11a61f921e5c423064a0c8c1ac8857079613ec27f8ea70fc9108e1d888288797110418f8323064a35f46c18d6f08460dd426d4241872202f442f8177887a04be012831f002e0c8c1b98099017f035429840bd8cda0c8c1c88325016220641ac88570df6185423584590baa15e405e80bf025e1dac420832506460d6442b85bb088239cc3f285010e0a1b3c58083a7105104be3db85bb0882208c42d80890eaa))))) (q (q (q (ReplayFast.packedGroup 6 0xdca006cc7705c203b417c87f705da1f5c00b85bd0c32003401287a5030e007422d84690332118c8258e550a6202243ef860d09f624b422286450c8e1a3c380869f15e20c3c15182890da61f4a076c02500e31414825402585ee31da006c00d004a10f43d24025801a05a43eb80ed0fde187c0ce818702460b8c17c828104fa039c151830f0d4a192c038400d8fee08343d282e9030e03b40ce822717ce1a94325800d0502039c0a587d7004a23bc3f5414b85d2061c0918071828a0224479400d8fee08343d2822701da1fbc17687d704ca1dec0c38be70d421ccc30f819d033200343e985a7056e0ad43f387f3097a1f12006c18717ce1a743478f2b15e216f4091869f0e2a1a9432586a10d120ba430f8759031e09341278101057e03a40a585e70ea201c456e874d0cde160c00681af05210afe0c38be70d4a192c75f4265830e2f9c352864b033a09fc0738ebe844f06740cc82a30ef60ac415382c90fe50836076819d041a0a8c402420d8fee0afc3eb85bd05ca1fbc30f84f70ef6062c2e640ed844e1fdc07682e905ca1e9415f87d681db1fbc11387f70aae187c0cd82650f4a0afc17b87d709ee16f42f1874b0d4e03b4749818d0ec2025410640ed833a0664151827b01f61dec07682a705930a6c3e942658fde089c3fb85570c3e061c16487eb024a16ec13242c9830e1fbc11387f70aae187c01287d7024616f4132c26506810afe0ce819b05e61382113c2f9044d0996044904a844f0afc3d2819d03360b643eb81230fde099430f820d01121dec0c38227028a191c34f830f056215bc3f942bf85f631da132c557033a066c17082d90fae0b8c3d2856f0fe61dec15882650ec2091c2d084bb0fb5099604a88f2844f03ac2bb87e282ef0b241474025827200920b4c19d03360bc416c4079802e02b417f81110b2a1e5c5588fe900f2031a09fc5eb0be617a208cc6af1671035e00b80d6820f15f4080863d0d121ccc08c8ad30b3e039c7c140b18a2640da034c4090bad00a630c8653061900960ce819b0ba20b7a00fc3b50752222200bc32108c20c7c233845908d602c4012810712360bd41228017083a0f2c3c3878b0ef21e3c15d8329083604fc550401782d205dc0148437123602c41e5841b020e0bd41228025063e0c9400b88450f9a211c19482bb077a36c200bc16902ee00a4058841b020e007c00b83ad04ca089c15d806884cb041c17a823f12360cdc77787e8844f00941908db882ef246c1e580b1083a106c08382f5048a0094190885510821f3c19b83ad057636e2014c0290162107400b80fd12360f2c20d8169020e0bd41228025063e0c8419281770f721ed43d18337057631b46dd83d91b5505de0b48025201a03ac0588025063e0c940bb856f07760aec113417792360f2c058841b020e0bd412280250642214c43387d1066e0aec6364169820e0bd41228025016200a418f8017064a1f2c20e82bb105205a407e87b1077640342b7883e82d3246c08382f5047e3bbc3ee413f866e36aa08ec4810655041e113811d01620aec083813f106e07ac7658e4a827f041c058822705760094190831f1349041e05882270b5a0aec0128029063e005c1928107027e0f545fe83ba827f02c411384d3027d041e058822709a6041c09fc41d10b5041e058822709a60f5420d832506460474014846b04ca0d64125880b004a218c6168585020e2aa208ec0b1056e089c09f879906420c940c9891b10c6040c0c5802501620c841918325023a20dc31c86e7083a0f2c4258337169636ec2fa8c2d17260d6421b84350d7504fe05884d30a69046e2c2893c804b089c0bb801f002e05a403280250f32046c0588597063e0c84191832513ba34e43c585ad075a35ec6588d831ade14ec01a813e844f007c00b806882ef046c0b480b1063e0c842698d388237246c012811b02ee1de411d877c82ef046c0128e730ef209143cc411b816205a4012846b08b2119c18f84610642046c434878b02ee1e641d6841b083a2a843c783371e8505de05884d31d95046e0b48025054602c4235845908ce0c7c2308321064a1df411f87991246134c3c581eb1c96064c2c58aa102360cdc2b9878f16863d0a0b4c0250f0d046e26985b4804b00940bb8017003e01a4153811b1cd239cc405411b8162107448d83cb083600940bb82a3002e007c034811b03d6062c23081cd0b162e442da855702d20afc431884b10b61fc41c48226857f05dc29a4227874e40520b4c3cb0162106c0c58815107e20b40b487dd104e186417285bd02063eac49d402582ee0a8c00b801f00d2046c48d80b1054e07ac0d481c7031611ac0128467063e118419085170c3e0f2c20e83150412073480082bf0b16184c5c885b50b6e174c2ab8437044e256411f820f1a720b8440a883f105205a428c4315816210741e5841b08d600a418a831f06420c8c1928e6904ca1ff43ad88070ffe200c19b83291be237b46f98d93077e0d7425884b90aba094a15fc0b1083a0f2c20d861f0a2e005c00f806903d606a40e3818b08d6119c18f846106420c8c19281cd2002162c3098b910b6a16dc2e98557086e089c11f8d391b0635dc6be8815105a05a41c58826844f062c3ec87f90fca1e9c17281230a3105de151811b123602c41538017003e01a40f3818b055a12bc26985ad02ee187c014841d044e) (q (ReplayFast.packedGroup 6 0x3f1421f87430be604e42158463049605b43af83bb1392270c47f89ab12ca26ec0c3802482db269c0eb859f06120d8c1d3838b120223e40b688f687170a9c4d5900512b90d8e4e188fd1366258c1b189c683af169c2c481d703ba1acc37a42d381be134c2988f7705a5037e29885031caa39cc7dd84711d0e037c150c7850b3d037e739855d0a62127406f8471018a023c04985d302e20e2c150875508e2025413f871b87e61c6a150cb55054111c629880c7014e0b4e739874081bf14c430887690126023c062846f00be398423880df12ae0b3c16940df8a621da404780c5012611bc0278e7301be095c1338635041d1da629885031ce6031c05387688ed70a747fa83be8ed30844166820885a70b4c10747638ec6305c6098c148ec71d8c6b783811b0d1d8e1bf837d1ae9176e3b18d5c81bf023c0ce8093077e0bfc06f85da859b0844166821681bf0674062805101be06023b3c1df1b890cb630a832c88fb3fd423e40df81be10123b2ca61056224e23b1cd6306f6356a3b0c2b105522492102c20504211d7e2d385bf06f6342466181d11ac51c1e38388fe83a7071c0e981d7160d0a9615682a512391bfe37f81c68b7f16fc6ad475b98ee02a23acc75b0eb11d766b083511ab51d6e17482e3136d1a160d78dcb03be0744342834b1a291d664af89688cd7372c335836f0d090b5e098840484bb097416b47558a6a07a47f94753830e173630c85cc8ea311b404146698c3219a4749474d85c628aa3a5c0610772043c7bc84148107020c10447418a060d822c8c5910c251bfe5ac81d1161916fe65e81d11a05021604283688b4f16fc2d386fe8e6f0f941f980e48ddb1ea437689228e6303d407c802a861b1874186471b80721c9c07e4717838e3ada18dc45d1cfd069e18d81a6855f0ab4157893685430bfc1df802b0302037c1504019803206021b3c13306cd1c4e5a481a48e0f0a9c4d545f39cc217ca1a1c2b106851c161f28eb28e03040c0c746ff996233cc0e98d5c802f31dc00b85f08df70dc461a46f18c4e1bc22bcc45308be15e237cce1b1c0a0d3471c429f857a13c414f46f59a42311c68846f39a160dd468b46f19eee0efc14f46ed80a63eda372c36b06e501b60368f8f0a5e16d428185228917122c19846d58222165436a46e39fc224dc15489188da709741dc46ad818a034c1dc40d981b201cc7bc46758b2a11aa2e5c5cb0b9e0baa278c60709e112ae25585b50b160732278c4f10d5906be0d78ec70ea6336200cc0190ce91b3e59a8e650bad0b0e7a782c28d9b0adc29185b48037006400d429f853e099c15046c98f5218e2362c58b056e2e4200dc00f0035164679f859107491b0e2e783a48d83320c64846bf92920a9c50a4347894a0d1a356c5930b1e0e9234bc4eb0c2519de291827e8ceb0084089466f81a609fa336c5ab0c25194e1a28b21082239d40c0464793aa0a9c489433b867637846f2834d1bb919160878abe8c87350c6a346419d9e308231cc70d06e518ce3168607172118be0d481c703020efc724462d8ade17c200dc01b0971181630385b48c0305540c045f780a63b4c39445f58a8a153414045f3822606022f5c03b1e6d17a615a8b348bcb32646c345e191760aa446645db853e174e30685308b93117410444019442418c20045c589062c122dfccbf1aba074468245a783ae077465145a1915a08ec452459f9e96162674e8d7f02130dbc6ba40e582120392103c2b91eb5019e0e48066826b081c09a8f2e8b0f14ec1e2411d823a1ab43128ea3089a2412235c2b508d51616117905c8b0732b42bc458188fe06822bfc6151f41159e0c382e30b923afa2aec05103ce3ba226bc45f08ae135a24dc49b0ca9156632d86251fc5154629d871287ff120c1ff454f92ee261a29fc031167d148e2b885690749035e17b80d6878b03341ec83c48a2f155c13f42f1827217441768ff883e70bc410181f3074914162e285f089fb18342da44a5894a35ca25bc3bd096d005e00b856680db005c03644e5802e3daa26dc017135d12f600b855881b3005c06c42eb802e0baa1b2c01706c9127e00b849e8267005c09944b9802e33b2259c0170b0d12c600b858888fb005c787446f802e1fea236c01710e911ae00b905e88cf005c4da4463802e2b3a230c017162d02a600b80a888b7005c3194459802e3e02211c0171409101e00b8e9e880b005c7834403802e1d021f0c0170d890f7e00b8e908797005c74443bf802e394a087c017021d0ee600b8e4e8057005c01543a5802e11ba1ccc4bb1f210e4625d83b10a4618042ce41778d421a74344868f02ed0e3e1178210853706740cc82b705350e2e22d846309b1007630c801c87131864372438785d20f7a03ac03500e90d762438c48859f037c167435988f23bea1abc18d1cad0d561788db68047008c579433380462d9a195c023175d0c960118be88647008c59b432180462dfa18fc023171d0c560118b1a85f7008c56342f580462fb216fc02317a90b660118be48593008c5f842bf80462f12144c01704320034760426585ce2b82127c80d039109360c185f6844f18747e3420d888618120e5c6191f4d06be5718ab4831f0ac45d1414b8a9214fa02cc4a700b101c60118b9c804b0cdc2b6401d85ca32d2006c00d002b3e7478f846d08b6072c038845b0336005421d83331f82) (ReplayFast.packedGroup 6 0x189e07680251091186e0768025103d184607680251065181e076802510b103660298652804f009c06c41078556041a1c8c61b07210b0e2c586cc83e70664317416982d207ca11cc60f058505ee5a2817b04710bfe17f8eea8be706e45c045e98f5e022c47645db951a0ba44ca4461837611822dfc1e9002d16ce5c1841e8b4f0ec41d383b311a1168604786ac8b230ba482283e08acb15f40808cd68abf07f4144455d8576005a2a7c00d047e20ca1b2c0ed20060d92272c6571d623da43c244db966a015e7418056868b341c05980b70689015e02b8ed308a62f5a26bc2e3146112e67e784b889931abc7e74289851208c2122ca5f047e27a2121c949048e222a0e9c1d30486091446544b79492091c463439f82a60e7a24fc1a9038e066c11681bb03fa1a1a22cc091012e00aa0a8c1a9038e0542224c5e91145074e45282471379015e7418ed303a6015c118442f8352071a215c5f919610fde2a782e90e990f8652f82e91305015602a83a282a7054c0c0402985ca00a21e7c00b17de0f5c5f143cb87c604821d6c8cf076a297a1cfc00f164900be0178c0c859f181c306860f0b210af624f8430854b180c781429f879617c212dcc3b07b2302211dc2a7142d080e49c82a71421075e17688dc8357021c2f9415582b23c0a04cc077013104ee09d8154834f15141f64193840622f20aac6e11149054607a83e0826f175427c411f83ae36d408f8dae826b2b5c1d2413381a63f12097c5650892157a090c18b1c8904665cd83511741037e2a181a68037006c1a4408589920ba41718a3480cf274449540638266021200dce990949005e1fb8fb700a601ac01b80170c22019c17f8301004a006c4328063026a199c2728b8c80c701ac01280170602006c1fb8fb710ca014c01b861100ce0bfc04482bd0b2e2d440e3800b00de01cc7eb848500ea0ca413b81d10cbe199c3848b7d1f462fba00dc3f71f6e014c0358037002e184403382ff004a2d9400d813516b2269c5ca83ad09b5006e00b83f71f6e014c5af8b6505fe0af42cb8b51160e0224005806f00e60d2c01a8b5704ee2dc429e890507ae26e45b44017802e0fdc7db8e6102a21c6a00bc3f716a2037c1fb806b1f6e3984012801709ae16cc2d683f7006e189c7db804f017d005e1fb806b1f6e398406f8155083a048402780530086031401280370c4e022400b812f0c76006c69c81af134a168415281190cce0ca46188e031a1600c423c8ae5047e04da00dc9a711f6258475d89ba802f037c03583f70b620a8c7db8e6102aa10740908053018a009401b86270112064c03181af0d0a2acc08c8667186206ac2e2801b0cba19f400b41ab8476157425b4119873e0724285897280c701ac1fb8025006e189c4328b3900c60464105866b137a26c4355419381be0fdc2d88fb71cc2014c01b86271a7206ac0c983cf1d39064e2cb82ce802f182403583f7012a02e401b86271d7a086459c845900c61444124820b0d56005c3ac40df87ee2d44215806b07ee025401281151f6e014c01b862701be064c39a89a510ca04640eb85bf0b4d064e1fb8fb7009e00dc3138f7717020a6420f84330d2d037e1fb8fb700d6009408a804f006e189c15e825b012a3af40c980df0de2082c13a860d091a0a7a215c3f716a201ac1fb8025022a3edc0298d39055e176c1fb8fb7009e00dc31382bd04b6167c06fc06b07ee02547db8e611eee064c21782ed01bd064e1fb8fb71cc2014c39386c1083e10ac0c946c187ee3ddc1f8843305021a5e12b80de80c70fdc01b81fb00c511ee63b815708f50a96151812f05491a3617f80db0d1913c630684f08477240c122823b1221157675d855c8d0f036c015466d8c720842275c6c106f20e0463e43cf879e25ca273c36d09ce1a5a1e7c4e709d619b20f1c429079d07760f181dd19c1143e3248b030a1e3a5a0d5cd6f196236240d58c5e8c6b4174168453f8ece32fa25cc39f073a3d040bd863488af3da41b043f78d0e3e9422b845500761c9c7bb8f5307ee0fd429f821706c212e415e8810817f04bc05f46c98d920842343c6871eee1bd61b086ed84221ace27783728d0f01ac7bb821103fe1ea4372466787620e9c4e246458b7a1d4a2fec5fd1e4d18561088f410c7113962728b948be708cc28c45d391323f3a25bc4b7048a256a216c42d0c25169e5cf89a5137910ae21583d2838707fc0e142d38b160b4a2d0c04f00a204bc31d8b948b1339942d1819285a3184c2ee82d08abb390c4e5453f883a3d4a167cd8f18c632dc1678cf88a33112c08b8fce89731c9c7bb80150972183437844e5847e267415388f689b723f415389a8854b0a9438344cd9ab6316c1ec8d5e899325e41728992897b119c1d142af855e26fa25bc95b047625ba132c18301d609920e1c1c30749127630e84b686131854184447195be19121ccc61b0731118e7ce84e488b7005426d445988aa12f2201c3dd0ccd0eee00a845a83a70054201413583a61bfa057c0af02690e2e0d4871686c7060c28c430985564072169cff508b10b3e24a853e83af075c1bd903883af37041b78dc682db1a1c453823d134104ee12185a0817f09fc1678282804b02fc01240df9f6e1c9c09d8e60804b14d4298861101be134c37685b31ce6132477685ad099a16a420e841b1f763af43938f77206e0b4c04a8093018a))) (q (ReplayFast.packedGroup 6 0x11e46c740738cbe1c2425a403d87362ab2005c03d07de002a01ecf530017002c044803c8017002c17e830111ba03ba01ec03d00e50e2e2f6838a894f102454b43cd804e029c00b85d90771078e20483e503c600841e6449b87fa150c1e240f187ba03c224cc18708a103c624080cb0a7a03c218cc319093510fe29d852a884711fc24c427d84fa07e60fc837516a20dc470141f99c4e1a4c13e8f1b07de1a4a0a7c1f9029d09f613e837f0df509f613e8c3c874700f4356429b8ade10fa131c29b04c5046618e811884bb11dc5bd4245807a108a098c13104b90806193859e838f066c3a841c38336070a09cc1390ba222f209dc3b50756290200cc13b02c604ec0128201048a006482083a3208e00940e3902320861c0420b89e08403280409d802505f22194253854f041e08047ea845d08aa1452100c2f908da080475a44a78aee10f4253827701fa2802253c13b004a071c21e9047208603ac09d802510ca10f482380191f6617b401290430aae1e140e38a010aea022403986130f12107c5b1859514ba283430e88f4803300642b7813b004a0064432843f85760be42a343a3827600942c88244803304ec013801884c7162c23540198276009443282bb0031071e484823f1269006620d813b004a153c432805f00c207ac2558205038e11740e08019012a411a0e3c13b004a09141748187027a15cc7d985570bae2194030805f0c32153c102845d094e07041c585b70032022404780c507461a5c1b585d10682047c0918bc7047e275a00cc1a9038e085c10882ed0031081629181cd05a6023c102413b84c604ec21f858d8a1214c21c9c2b5072510fe09d826301da104626982bb00d908060cd82010da50b3e13f872b1f790af601a847903be069479c8b7a84fb0de471341978f662ccc026804f0c0105e61f9815482af043c1674119832e2f22086c10d053101be1f98f32807b01047eb89b9023200f402083d504fa3fdc0ab808900de05642c6815902ae0224020806f007a182c0bc8301091a083c2f88fd1057a10fa08cc27d1fee0f2c0ab8041001600f430582fd0bf20fcc08c81590be2021213ec15701120104037803d04f9055e1f9815704e603f201ec0170b96009c2e585ad07f209dc243860f007a03f4208843d1f85172e13b85ca81fb00f407e8af9004e10ba2e5cf49038d08267e982088b5711e4387871e885f0314099842f07c516a63d985a180a20f8a2c1c3451e8115462d5841e896b14ec25a4547853e18ca264c79f09130a042ba83ba83ab121c7ed41d19976154468081d11b4e07546d485811b4607446d385511b5235646808659000a199400383711a6e13246ce41d183a20f542448e711b2d12266d1837b1b5107460e88da30912365c1be8c1d004e1302244c4890d06151a0e8ccbb1b4615446808d991ab207442c18fbb1b2d160e1a585f8899306ac17684c8866b00e419a45519b52160c01d80511fe215422c1cd9706f6368a2a8c0170ab2369c6ac8da90a3632ec0ef8199170e368c29a85831b320d3c58a8551119630742d08c688b0707942ac8da71ab236a428d80511976077c23c84ad069239946e68b348a8f30742a38da88ab3079c00b455188f2156458244db8bae399426d4545804e01aa1f6c1e5002d04d624385ad07e204d41f6429f98ee132c268829e826b17b42a28134842739fc1094431804a01aa1e7c577079d0f8e0f58016879f15bc20f43cb839e005a1bbc31d0aa10d5e12383b704f105d603f817483bb091c0ee835683b3172c0ec42d18206326a160c2b1079509e60c4861d0562030e72f80c283d3017c00b40ef86ee03bc56140a9810e0dca03dc08706c1009e013807b0421009e047801703d2009401383b9033a0b0420e85ad08f609fa013c0a9002e031402f80891f76009c03d820f03d2079c3468b39039e0b4400580731fae09e41f983cf016a106c2188ffd07c61b8a1e7c00b11c61964332800b08620f3c7fe443196ca0dec5b643cf8016071c1f185ff079e0dec5a9906517990f8e0128329071a1afc27b83b117d50b4605480c5002e07a401280d301b609fc1f885ad090e160a054c8db00f702a40628089002e066c03d802100be02541058fbb004e0b44044802502f2182c0398fd1155e10c41f981ad0c5a10fa168c017015203140cd807b041607a406983e28153005c0cd807b0042079c3d48ae71d2a3fac05484cb0b52085c1688634815300940d68e950cd6031a03dc06101520ee403d80c68b670dec1ba8e108b1b11d414044118b66019202dc41100b5015659a8055039912fe0298f6c82a724c425f40f981ea03e40a9451598ee0a7a168c211004a0b3410081fb0b1a145416846ab9c6a0dd47124697883a10fa089c98314ae0e1c52f405b80b6044a343ca151506279c4a440af815e00aa342c51b049106de798824882b712540db415382b61d6c0a9466b814e0d8225ec455097917266628371198d0af663b81170b920af2314cbd3199910566378daf07b2370a167c2cf082914fe105827a87c7036c13d42c3994e328c10d8cb083bb12ec1f141759b0a05d46bb408383723da203fc07f03ba14fa03fcd85196207846ae40198412020c03f801882ab18a40aa41d985360b0a003c1d9000d0d96267836485a70adc16941938b9e064a329c2b5002d18ee076802510f118be07680250f79) (q (ReplayFast.packedGroup 6 0xf6c62b41ad8b1a14c4817859e81c7038c40841a787e210c42d68261035a069a0f1ccb706f632aa0d6cfbb0a0e16b4284859f205e1d8a09ac5ad06ba06b42a58134801b086400684068047008c35a417380463e7a05dc023017505760118f5c829f008c38140fd80461942070c02302e50376011862a811b15ac1604075857618ca038cc3d0a3630fa011c02300ea01c424384a10b5a13540b8858d0665008e1c4808d00e2008c03a82d90b620fa4204841e80eb053c15f4023829e0afc15e807100a60c547db827703ca008c199832305922cf403a408d863e0af401b83250712053c03882bf062a014c046802306b2196436b82c905b20fa420484a70c920374070860f00c9023615e801700e20fe47b6847b01fa02341d1414f829e0b640f1832b05ea01c41f48549057a0dd416f807d0852057458c414f8712053c1ec82fb049e1b6435b82ac85f701c401182710641053e22284410886053c778824f07860f04004844d067e1af4331802300e2005c13881cf11c62c2a0a7c6d90d6e053c156c2ad06160af4038832515b2009c56d83f902a9053e0a786d90d6e0c2c038832315b20c92164c3d91de10b062ba8466857b0e0417d424f8a8603441e441e387ea01c20aec40b09cd053e1a682bd0e7101c61c082c905f601c40ae82d9029e0cac1ee89b9004505761eb8b51065501c61c082fb059201c4195815d05b22efc36f86631e360fec01186fd062905761c082fb00e20cac01f8c0080e30b2417a838105f60c540ae82d903c601c41ba82df16561194801852a83c70dd416f84291d16078c127415d806a0d7a038c13d02b2057401180710bbe100c19083e50b460dd416f414f85920e0417d803f0082008c1978441062a053c160438185ea0e041c4cc3706550d7e2118bbe8617111422187f485830f9c16c42bd9cda2cba156c34d165d09f628d82bc847713b42e54205855a24e20b6c27d1c7104ce2cd8b490ac504ae17b812a80db08140b68133057604cc0068205010a22fc0368205010a04cc0b684d3117d081604288af121604cc006823b05460b0415382ad139e26842c5830b13de187c1af84af099613441c489f30b5e0f7c27d85290e4608143538cb487130d7c257830b13de0214457890b04760ab44d08133054e273c16082dd13b20074351871d09ee14921afc133121608ec15389cf0d8a27cc18589ef0c3e0ab44d08085115e0b744ec82e5003a16f434f871506be155c27b85e286bf04cc11d890b054e273c2c582a30b690c2e099823b12160ab44d0800d08210b0604288af0766277a11dc085115e242c0c4813304760c2c350863d058108ee11d86a10c7a0214457890b02660b06168841b13d908ee1708085115e242c0c48133062618644f982050b8e18b2099c9f1010a22bc4ef890b02660d5c4f7413393e2277c04288af026627ac1d7890b04f216340b6420593b2312c172843d13e504ce0998e5513dd04ce04288af13be27c41ab890a810b005c102813305c20b5c0558163010a089e10b808f0a2a088e2ba856b077506ee05585dd09d208c2099c2050156058c0dd88e111be0be406a8217012604cc24f85f5091106ee102800d02c615cc31f802503761a1c11d8223129a23c449384f70c89088e0c5879b0d421a7c39987150582088c1138a03078e2862111c223144a0e2452642c194660f1c54341bb81560aec0dd81ff0a2213a406d80d30a8e1772102c025001a242c4f7861f004e0b041af82bb083607ac4f6805f00c2040c2558b93054e273c0e0820486bf00941af82c105c2058c15d896d042e03f4174846307190d7e01289ef13be0ec46c382c1004a27bc27b829b13e50b0633589f1004a27bc4ef84bb1216199c160802700c20cbc71c835f09ee09f47458435071919ae4f8802513de277c25d890b0cce0b043c2802700c2072474b841f065e0d7c207808f0859199e4ef8025076227ba31fc0271cd10df631f837d0702348231fcc1106f6303a005c00b1fb9065e0058196826b002c09a40f9801603e2099c00b026502660058098873f002c1cf442d801610b20d3c00b034d006e005801a89cf002c27340db8016036a31ac00b0e9517d600585f4868f002c1a340d980160362252c00b0949113e005844e80ef002c03b461380163922307c00b1561182e0058f668c13002c56b454d80161532300c00b1ef10f7e00583de81a7002c06945ff8016184a0c0c00b030117467c4868b0c7e3b9a2e5c00b1c8d14ce1d180168023004429945b784962b4a179c2f30b2307ec1074577856241aa2b9c2ed05ad13a6012851309d2009c0f5455f857606ea2a7c6a10d3a1a243478b4d05210b5e055801505ad14460fe8015077106ee00580ab046206ec76d850d0a22005429182111662024c202846f0cdd151e0de867688fb06e47ad81fd08f914ce010855e88c70be470e446188c2118a28ac00b18ee0e8c062851484c3009417c8a010c0610f45074013802609843b542dd85760bb416e414b801610240a5452b87ca14ca003c0050cca001a28ac3b901b60a0212ecca504b9124e14f86c485bb31dc2c582db10de20e40e085710ad21b0a16bc1fb046a08c40dd860910da0b5c16e439b85461732180c24715d9094629d83db04a10a260dd828885fb199c42642a99b0a124c6bb423b84760ac4154891c847708ec4a540ef88fe) (ReplayFast.packedGroup 6 0x3a5c56f8b2100be07940628729006e023c20284710c16060473a846d041e0be474c834681bf005c59984af16a2034c03c805f018a0794394850f08360a8203cc05f134a07ac2878ed31d2e1b6c03c903281a72ccc5a8801701a6037c07c8109002e2d4406980df01f2073c1b7811f03ca344424a85aa81f300cc6e381e500322ce403b820b1bcd037e0698e2901a6005c5a880df03ca370206fc01700be03140e78d7f0a42006410c87291bfa346c12e8e1481a703145a8801701a6037c08f837b1d3a079400c8b3900ee082c6e840df80be36fc6fc803303ca09f400c87290b65034e00b805f018a2d441b880330a36047c1ba8611080a079430080d301b6342c7008c7f1b2a125401880de81e30bd41b040dd852608b40c0406b892a077a017c1ad00d500b60178035005a309a017c02f199901fe1b0821108ca142c11d407781560b8416b822707ed01d606983b880e715bc14f807480df186416a88e4809301ac5c2805103d5011603985c480131a04332828703b61d3c004815a80830f941e840338082317c02283cb0b7e36146588031009200cc0248d6f008a010462f83d507ba36242d8841f008a0f2c658804118be00c42df8d85009235bc0d286590c460f646c183ed19e60ff42048d771a720cf2024c03b180201141e5804118be32c41fa8d890b8a197c38486590dae16fc6c284791b060fbc1284045808a3eec02283f51b1232c4241804118be357401d8d8506b2166c32f8709096a30046c140458082317c6b7804900890106026804102b2401c07c40419962013401c8017004e01bc6c480411ade00d46c281cf066a360c1eb803280df09dc24580451add013601c806507e60132022c327008a016c0ac805b064e01141f9842f00dd016e1938762808b01fc0998c5e806735bc257804518be10ac69c805b1b1200cc099405b895e35bc0228c5f085634e40298477026615741358cb11aa2069406586590ac21b5c09a87b307e2031420f814b07fa3eb46c140459ade10ac2578d39097e12bc6b780451b1209dc1fc8271010a32c41f182190bf21b3c69c4045895e35bc0228d5d0b36047469c8cb11aba12bc0d283e30cbe01a4384843f1b0501161398269196235946a881a50a7a197c384873d1b0d00ce1f68d6f07ba00cc24083cb008a016c65881a50cbe1c247d180dc80b735bc1ee80331aca32c40d2865f0e1204bc2ef8d86808b05c41e58cf31ade0f740198053090232c400b81a5008a1964330865f18ee359434086370e1203c46a88167028630543d982430042016c03b41679c1a15846c180c90aa6102438240459ade00d40d286610c6e011437b80dd84ce3542022cd6f07ba166401a81a50cbe1c2432c8681088e0a8c0c88481062e099c6a880cb0a7a0ffc58e8255161e19541458123030613d406e8efd0e1601140b34171895e0f2c3298132826b30540a182751ac9012602480e3002e35bc6c484811b060f6401381cf1962383409e8b330ec5038e01380ed01c5012601380ed0092038e0d3813480930f2c6588d6f0b7e35740d88d7701ce238c0b8865908be128c3328cf3065e01246a8828501c505c66b78cb11aba05c46c488e30cb21b5c0ba8d770402360c332802701ce156400b8af919e608840248553050a2042100c8e307ba197c38486590cca009c2428e0d096a109c09e82ab16661564024837c82eb02d40d883fd0b0e360a099c133196235bc471865f0e120ccc6c486590c4605d410083d507b2360c59485491aee34e4154859f0ec62c64214807d07fa0da41c28338840335746b785f91a722ca46c182b1084d05d66588d6f11c6196436b817516522dcc5818d8307fa103c06683d9078610843b1820100ee139a199cd851aba35bc65884850b3612d40ba8b291b0504ce6c28d5d196235bc471865f0e121214019848f066636242cd813307ba227c0974333866612b41f143339b0a32c46b788e30cc21ac407381751aee165c39c83d507b215e46c185ef0b46167a110ccb11aa20a8c6b781cf0442238c679866103ce1ac46c28333095a05d46bb85970b361ce46c483d5071615e2199cd85196235bc47186590dae0144151833f02ea166c1998d88867f2ca42eb849b1b050cce6c28cb11ade238c33086b11aee1ce41ea83d91b0615242cf8763163210a403e85890aaa0732110cd51050e06a415180cb039e07ac6588031044236241fa832f850e35bc47186590cca1a0402482531aee06c46c1432b854e22ea192c8cd048e2972121c3b9018a036a11fc243047e2522121c08504850c8e6548d5b099a17e2190c2b112910c7e05182d8862b001c32c42f588ba115417a430b8c120bd2011c4ff00450bee1d983b111d108de4ac83b1074e29b453b8941204a29e20a8c151096208da17ac4d9035a1352160c2c1108500fe01f85a4803f007c4a083ab11210b7e7a084b885b3048c07086950595077e0ef84790e25075663782d903aa31aa16cc37b18e90b36124821900310046008823283ab31d4637837f16a2301a0b8c1d5035a05c206ec0dd0cfd06ce0d9828085930bdc4948603012e11aa160c2b1122d0afe0d68016857b17b42ff410d837e0432090c9070c8d03f67a680fc809f040c0c582a71d5a0482026c04d009e0e7a11dc23b05d50ab61c78784835b134c2c68fbb1caa06b43b14261859a113a127cd411a7a)))) (q (q (ReplayFast.packedGroup 6 0x34e400b80f901a6176402f80d7035e07ac0188ae701de031c74a8613014e11743724031818a1014300803081f33d043c281c881a7157406940ef802e018457380c70bb20f34053867504b21cdc20f40d3835e03bc7a080e501de3d04591819701a60842077c0ef1646065c37a40ef802e1e140e481af01cb0a8c33680db812a0002069c6b30dc9034623f8cd4819f0ac452e40cd85de0b6c7fd81c10b9e0762014c5bd005103261558564816311d401c8262813f05843ab409d97e60ba47a3400f801e0a22010c3b30275000e001801680270084009407d831615da036c08500d901e617d83ac80eb195c01940638bfa149a02cc3550b26163c0b440558cb2027c04e862080972bb41748f450499011e17c89990b5e0d542c98168808b0edc0ee4031802e000415180270bb20114018808f0745011615180270bb2017c06280db080900c60478001054614fc00b80010546009c2ec803700be00ac0028031077e0a745a882a3004e176427882a31cca03140ca80271ffe1232018c01700020a8c002802703d6136c4ee8031006e176402f8025039e0734229845d091e0cc40ab804508e60be40d0865b0c4a011c025859700aa131c069405581f201e2025c2370dc5011e0e7803302da006437c851b1242130a022c2a304f500c600b80010546009c2ec81eb018a001436d8ed3006208d43068635054609fc2af8ffe80630a8c29f4005806e01f41b28027018a017c00185d903d600ac1d1800508961c34079860b0216160a002c4db000a02c411a4005800a117423281f3097a018a002c02b06d60d9c0e480e500b1000600b807500fa0d94062805f00aa0794119800301e6083c002827300010016300840508d22caa001c19d0485000603a836500fa005c02a81e50466009c0e780f3041e000401980ef0006001462a8d2f1a4e34ac0188b0506f60fac32c8109025e34a2002c0ef006e001467c8c4d19d633d40188b0507d6196467886d706f6032477a8cee800b03bc24a8045160a001432c8d531aae0ddc1bd81d11f2a353a022cc6306f62d4462e4005892a01f40c88b050cb21b5c0028d8d063a150c32a84df06da108406783d507b23d4c6ba4005960a196424a819109c60dec5a88d71063a2cea001c0ef0322363c6968cf71aaa362c6308f9909c6150c32c83190dae35e406483d51ea61c82000c07500fa0d9400b805503ca08cc079820f05c2009c01280b9039e006402283b1000600046d28c6719fe34d423f8b05043606da000c3b106a200140008b511a6100165a88cfa800701d41b2801700fa01540f28233003201141d880f3041e0b8401380250172073c0c880cd023a11e41a78351000204cc18e80d10a86000c10e800500622c1432c868104a609540f781f102321954082804b09221a2c148400596a2313a001c2490cf219ec002865b03462c140018c528003125410d812912220004023818f03bd04ce61b8d0c823b01f411980190762047471f8d2508fe086c6c0411d80fa08cc00c811d11c60d2c1bd83290cb2387c097c6d70191047600c83b1023a2d44640411d8062067c32e867d0492086c5a88d0e819b01d41b2801700fa01540f28233008a03cc01380cd1a9a0dec5a88d3e819b01d41b2801700fa01540f282330032083c0e7834f06a2033408e8b5118ad047623c80cb160a196434086d704a604242b08b0f1f5a061c2b6410987aa3d4c13a824e819b2d4469e404580ea01f41b2801700aa079411980f3041e0b8401381cf021201146a48d4719d231646a2847f0a3612540188b0503be1964340825316a2279c2138d3a808b01d41b28027002e01f402a81e5046603cc08480190172073c0c880451c66347c71c8c9515d60c74066854308fe138c0188b050282196432e828d000a1b5c18c86550cfa07d470c849704920b14064851d06a6053a022c07506ca009c00b807d00aa079411980f30212083c0e78479034201d41b2801700aa079432c8045192e001c62840458cba19f423c807506ca005c03e805503ca08cc00c80b9039e04742f28e35049212ec02282751c790476065865d0e2219f432c86d70d02146c27180070d0a13e468e821f0c3215042a18253041a3eb41e283d51ea6342a084cc651b3e33f46d08d3300620c5435440f384161462064cfad019e0ff4210831b1605015602f80c5004e02e403e81cf006e17640f5802b04860e8c0d480c90c0204245a880551b5e10546e18d9103aa0acc58286590dae3eb433086370d0200c421380f304a6060c2e8405583aa0acc582865d0cfa04744d283b10bae12b476983950492399410c8054823b07541598b050cba19f416685211b661ba42fc4109839e00cc5a8875d064501d65998b5100ea009c06940df83ca2ce400c40d382da01e60fc8e2f06de382a03ac017095e2d440698b3300f2037c03a84af1a72005c0f280c5004a02e423c81cf006e023c07c86f90de6146c2c086590cba001c33e87110c861a140cd820b0432043c19d8181038e11b426f81370d7501d62578b5101a62ccc00b80df039e03e437c80750cb2160207cc351069e37b41b88df480eb023c2578d3900f2079402f80c5004a11e40e786f915ca1bcc28d80070c86066c03a820b080a30c419d80c90062077c2cb841f0a2a0f5421c8305060e176c2ab87931f61037e00b8b33095e2d44069807901be) (q (ReplayFast.packedGroup 6 0x3c03e812305c600ac10881ed1e561a54347864b0d3a09343c184b7083a0c92007c1d3003203b400780391181003e2128097001d00e6465843d119e13dc06a85bd05ca0e6c21e88cf05ca16f446584f7005603540e9801901ca00e407a84610c1a11f419585cc81cb10f446782e50b7a0bdc01588cb0c3e03540e98019201609ec2ab824b0bc619a439f82b1054e1a3c19288bb058e07b410340d5831600aa057c3250072039c0e9801901da003c0578075031a091c5068e7d01aa01f4171812320d61a94325808b02890356073843d01f6297c0158309096d02be076801903a600e400783251176178446080af113610f4467878d005502be076801903a600e400788c1064a15f4824818705c641ac350869d0c7a02bc23080f7005612dc0808f08815f13ec0b9845b119d003e0fd82ed0262003c05740bf84960b8c09187911f1502e61768591003101d61238a26806f01fc0f5402b926a091c4434001800230dc0034001864e01d401b8017018a07a404a808f000202e40cc81e50056180400240b9864e0f2c03a8001011e000c0198017004e02e411980f303d60a8c06d8ce119460b0c6538ce301aa1a12000c095002e009c05f8629000207aa05fc09503d206640188628813314cc13d4075864e1b2202bcf350bfd001e03f85350066147c04c800700ae0dcc03a80a183ca004202bc0070142380c04c8c2700ae07fc1a28075039e086405f80ed006636bc2f98ccd005a07ac34c8053037a198432e86370cfa09242008f6d0a4631fc167808b1c0e398c700407580ea0282003c007042e026605080bf0981001e00381d706e5001e6668e05002e073c701820b1a7602640508033072e196422480071a1502661058017014202fc0f58037166a0bdc26d829501310356003867881430284019807f01e101ee1b982110dda01ea050c017039e185466682191bde02fc06a85a90142079c5fb8d0a81ab073c702847f1bde00cc2df83ed1c0603bc28f8e3b1a1502fe00b8ccd017e025405280018546000205fc027199a00cc57390071d2a183c00c80ef1da603941f140a5812a009c02f85d90061028623f8e04810b34841bc8d1680fb260c123889a807f00fc10b4047802e002e023812f054602144c8800b11aa181c4a486bf026e162c08e82dd11ce28c41718123025202845424047808e2a0c15d80471506181c03e80a185f215bc08585f080fb02144a4807d14fa264400588d5150a2fcc350863d05a1011e4a4807d14fa02144c8800b0c3a029435086a50d121ccc0508fb5008e12bc09a8a8480fb002c46a8085132206144a4841b150602943508689017e04cc03e40bf88362a0c05286a10d121a944a48a85008e028600588d5010a26440c28133056a0282023c949001623540428991030a04cc17c80470143285408080a101c1029630e800b11aa02144c8818509322fcc18788bf02822a12042c949002e10f454286190c0e021415d80bf14fa040c05280cd14620b9408c8b92814b040c524800b11aa10f45428619031a285435f856d0c622e4c19b88bf05ca029453240bf88360216005808511aa2a0c13c88bf001610f4542861911aa062417b8119140e083c51881ed05ca0c3c34e868f1df210dc53f40a59eb228c2042c00b02762352005c00b150a25240c5808502c626445f986a10c7a02947738a7c814b106c20f80a5002e02140058a85056a058c7328f111322092c518869117e502960058a8502c626441748686810b0a8c005894905621afc00b8a83010a04644c84085950a25240c582e9010a0b745184085950a16f44a4841b14fa040c2c58ab7010a181c05f809b014a065453284050f5102fe09182d91d0203f2005c0bf01aa10f44c889490316021421a8a7f024a002c5328501014a0d6c365825f1462040408185c7142a0bfc53e400b886a035400540bf81aa292421e83a7086a2994005c1c91d2e002c3d484131cfe139c232840f04723d3c0a1841f079e175c05f400b815a00e40054143881e15420a0ca2309ad04ee1d98a4880fb022c04e404780fa011c518407d887a2644171807d0d3a1a3c10781ed1df210d453f407d929201f4541807380e6005a050c16502d62354050806d014629947ac8a311ed206a474181ed0276264414282e30d7e153c749906b150a0a6c541413b823210f4542861905ca153c18741358d421a2435282e911aa06340998135142a04dc070810314fa17cc7888595117e04a451841378142028c036808314c904d635086891e923dfa099c123024a28c453f82ed05e2045c2db8a14825f0c845414129831a16f400e815d0d3900365a7800c823b181c15182b1002e2a0c7348f5b180607fc17541198c0e1afc4a482b1002e2a0c2c582c88217170c2e082eb0c0903c6077801880ff15140858fbb0cda079c7b4807f004e2c8c085841b01e101fe0f38f69004e2c8c085807f083a03c203fc41f03ce3da40138b23021603b403f410b804e065a043c373042218e404384ef08ad024604b809105a504260b0801c813f0ba404f838706f23c92082c5bd05ca0cb2025c1230095027e04f8aec81df034c69c40d79ad2276c11e88c281a7029c06b87b301a6168206bc211042e0bb416f8638814f34e400b805f01a6176405380d7035e07ac0189007042e1854082817f04de13f40774105a06603be0e4866c814f) (ReplayFast.packedGroup 6 0x1a7c2fd87150afd00b649a802d005f0bdc4c18005008e003c17c82ed14be012c513402d800a24d42ae8a5d005a297c21e8983086a295c092804701d6060c151800f209211442b3803d0d4a289c080864b0482171c506814704ee3ecc593805909ce13aa016c005008e24d4151800f0316186418986a10d3a1a7c3398715000600b452e8343020e072c5288a0d144e095c088812d0daa13847ba81a903da037404d822513c900b649a82a30316003c30c83130d421a2431e8935056e283408082a30b62106c5568a5101ce06ca013c00f086e10f452b806f14bd0016002843914bd001621d80048023061c04f40038316186400785d507c20c44352864b1306000c0a68047000b003c00185d50866044a001c9830116232c000cc3700221d8c00b808f0006001401380010bb214cc13f400196a2004415180db03c60002002c001002200b47ca80050546036c0f14005805a005c7ca81e9018a02540008011004e02942ec8cab080a18040028850805b0fd43644025804a00bc29a40098012310401680e30a6900262ab802d00aa0afc004402d806a00b401980010efd00266108c0d187a1904004402d802e08640208c2f039e00dc6068485064e00b403080328083073c02e8597006e30342428327005a00d401981a3068a1064204823f10ee16c4020405d8066086401b8c0d090a0c9c016805d185e017c0e780618346196433284c5181e003c01b832703ce03ba02fc037064e003c08a80ee80bb195c01b8c0d090a0c9c0168035039e068c32c86d700220d141fe84091876017402f81eb00a23db42138c0880bf30ec01b832701c6310443b82170b0e3eb4604826d1835017601b832701420dca01ac03500aa0ac46104055802e00dc193803983ca021a01ac03501c600e4610803501c630f460681e1006e0c9c01684770346196c3128faf185e01546048c21181a00dc0718c3d03c211dc193802d0346196c3128faf185e196436b803307c601a42eb8c3b07fa0f14226807103bd015602980011ed9010601b8c2101c630f460681e10cb618947d78c2f00a600dc01983e3002201a47b6825a806b01fc01a8039802e00dc193802d181a30f40f28033181e01c40354035987a30846068009806e310424080350ac6078427986590cbe30bc384803900d2102460780090082306a01ccc41006e0c9c61d88770db900de6138f5307de309a00dc01b20c100c617782da80370abc0d680250dc60a8c00d8e670a5e06fc281883d0952019200dc1ad1cd10066077800e802b120c068401180223a540088015011e024c00c8f691d061b6c7a0858300ba07fc08783670c1d006600880ab001e009c2fb8b5101a50046008801700c208442e98fc906e500460478001001e0ec40088095003218bc00d40198022009c000800f0762005c047808900320bb417c8031003714cc00d4031830e176431d861b0546054a00dc0170032082c0478003004e02b404a83b90c02006c0f5800509b6277200dc0ad004a000400783b1002e023c1dc8601012a017c018801905f20bb415d878501f23a5c5a8827500ce011c219801b0057103c2164019811e000c01380ad001e31dc28a85331f2a09ec05383ed0576139410781ab074100460128001001e0ec400b83a70126023c04a808912b2189c01380c50a66090c00882811f2a083c06c80a68023061c17082ed05f228b453c81230b7a186404e80b30681003e1e5802b042e003c0158019006e0fb40008eef18ee00947b4801105fa01dc02f80310b9100de00780190002009401b8f6903760bf201bc037001e00ac00c81fd18ee02ac00b8051048a090c13d4037801e00ac63b801901563b6c59c80c7002e014406f8061011e11bc04c402b801e006401b83ed0056003c00c800101563b6c741850d018e30dc7438017014a1ae2015c00f003202ac0154037815608c4015c20b018d003e00c8e7301da00640e9800f031a091c05c8075007202bc52f807d006e1a3c34e8e93014607fc067802a806f01f4007824703a600640418055014608bc01b405581da00640e9800f048e015403e8083017201d401c80af14be025c051cf5b178d025e2de81ed04163cac16389830496054413d4083801e02e403a8247015e297c2de80390032020c16581ed1d062904051801903a601f400780b900ea091c01c80af14be16f4041818d0c320c3c352802b01c20b2c08081ed1eb62832041c00f048e02e403a8123024e260c21b8a5680fb003c05c8075048e00e40e982b5057600ac50689e7064901560078247015e297c30c80b900ea00e40c6892900fa01541518211012e0c3a02ac00f048e00640e9818d017201d401c80af14be16f4494807d017e020c50680d50246186441a8831039e00ac5e38101061e306460580bb0d4a032c7cc80e900aa0382041c1b901063d6c14c8a4103da03fc18f40cf978e033c7348c0305d50356045800e81670a8c28b40af85f2085c21e800f048e02e403a803903a6006414d8325005602cc15a89e7141900e617282e314be10f44c1400f8032003c50388c0801f003c03e80d5119600e404480af1ede233a057c039001e01f409182e30056035446581d300320be405982a3056a0aec3cd88bb015e1a94080817701c2092c04d84c88167039411180b30f65039617c82a5050500e601c8a01119d025e0f684dc8073))) (q (q (ReplayFast.packedGroup 6 0xc60168033048e00ac30f803712e200c431889d4806300ac0168247002e0ad400e89f7007a00c401a403d82121cea00ec017056a00b41238f131cca00d412582e50e5a007201bc02d0066187c326855b0d3e1c544a24033831600ac016861f002e00f4158803300da408c2ad806b05ee10dc03785bb093a0cb402382e500ea3c4c03484f7020e1d147554033805600f421d806b204a017a017c9ff06ae27a2015c037006600bc015806b005a13dc008802d0c3e005c132900d00ea0a9c16e8068805700fc016804b076213dc20e806d065200ac17b8de68057005c18182bb005500fe016804b076213dc00b80110316018c172807505ba01a420d804f008d00de20e806c806700b41da8247006500be03980c5002500b60168007014d00b601780ab05ee00bc055843b005e02ac05a8619005a06340368037015e0ac42ad803f0082041401a404180da02bc00b855b0082039c1848bc101523c4c0594041825a3d54095900b086e057c1b6811e807f005c05a803700da02bc2ad8619005a063415a80c9015100de00b82bb002e02ec001402f816a00bc05482a717e61a8431e8b09005900be32982e9027a02d430c802d031a005c017806d204603ac05782dd016200d42de81231ec60d8c1258516805f02d420e80af0e0200ba01ac09f00ea02b41da80328063095c0be8393021a0262017c417016500a60268282804b245406088ea803f00943974011800e018403b84f7003e00a4018802f05d200447708089006e019200fc00700c200c4017801f01122bb434f87150d3a19cc352864b0d421a24174809b00ee185c02084ff007e01c409c82ed05e2045c0f68035049608a40b5816f09ee04fc0a485e70aae039c2fd828305460a3a01fc00700c200c4017801f01122bb434f871505d20f1c03b401f803e001c030401f803e1034038401f803e10cc018802f05ce01dc1e387490d8e185c27b870b03da016403e8e770705007e03b801f09ee00de28980b700ee185c018802f1d063bfc0f6870b00e100c600380610062107403e841b006d00c6018803f087601f201fc07709ee00fc2ad8f190e8a1d1c399871d0722016201bc03700aa01c401f8077078e1d2434d873b086e00a202ac2f3007e01dc020808909fe10dc01487190762016201fc2e500e202945038088804b0ef437386ef0179001e17c843d000e015401f802480ab0be42f885c3086a112c109402585f2001c2f88439087a0dcc04080a105020a0c3298ec2800f10e421a843d0ad6009403c837301020f4c1b98055087a022c2f6809701c602340108347000e32340778ecd0d5501e617c843d007d01763b086d0802724e4009805d0eca081410182dd1381004e02e8003001e28ac00989870eca0814101852d13821a8434e841d0c7a19cc52680c701d629540818d1280bb0174001800f0c3e01e406140c780ba000c00782b9170217cc0d4822b13d1030e0c580c2818b005c05fc2bb002e02ee04e841b00fe0014077401385ee004c10b408d87e202ec0468fb3001e167a046cfb301760dcc7d9856f0bda02fc07784a5087a022c1a4808d01760e7420782bc817f121c18540bb886a00962258fcc80070094001409f804a027a00fc025003d01e60128078817300942004089804a022203bc02500ed02d60128910816700944fa40af804a27ea016c025005902b601289da815700944b740a9804a274a053c02513f9002e012800a8043009401040a5986e028e0098762805701fc61b8d5b023e005c00780ef131a0014041802a813b3eec000407385f201ca010c09d0042000a02fc417008d015635c8628809308b41dd402180420ea402a400b80160ec41da805e8003000402440a18002055201fc001007d027e00080d6809b0004026409d8002169a013c02704750236013808c803f000400f409b800228ba04cc0270e61025e0008178812b00045c24093800217aa048c00115f1023e00085e880f3000403c408b8002133a044c0010efd021e00087b28107000459140818002400a03ec001111501de000889080eb0004455407180022212037c001116501ae000889680d300044544067800222e2032c00111110186000889480bf0004463405d8002233a02cc001110d015600088c4809700044564047800222c2020c001110100f600088b6806f000444640358002220a018c001112500be000887e805b000445a40298002223a013c00101d9006e00085a8802700040cb4005816a175c0f54003926a00bc01a8a5f005a24d400d8611001e000c01b85570ad215c40138029144e04b40c983a5096600145068031002605f40e284590e623b22002c935031600d452f8619001e0c4c35086eb00360014023841b14a210dc08d8a56804f00dc2ab8935005a00d452f80030316006c3088bc7002e033451382e5004d00de49a802d006a297c001861900360014308800f083629440818037178e162c00b85b51d8a2adc73880910e6202a410a4037900200f201ac93500360014023800f087a260c075856f0836294408182f90a0a295c0928081007a2f1c24980168037297430e8035130600b40028047001e24d400d80eb068600f45288101141a3c442b38a26806b006c52e8005008e00b449a843d14be156c007841f0316193c01a857d05ca28347888a26806b0014023855b126a003c186818b0c9e) (ReplayFast.packedGroup 4 0x5400f827f05da1e741ee85370b7214ec29c80191f7a003401183e50015000601382bb0001009e05f800f004a0aec00d805a802300a412c8026801b0034008402980920042013c2190411001e0038c24804b001c6554021800e311200fc007197100660038cb2801b00342c5802702f5005607180288013003c0524007803200ec00383cb002e079403f8083012a122c7d28043002a11540d086590cca2d44108845706c21c34010821902da00240da80848033001c00b807f010602940f2800f01a6014c043866d0dda115a003c09d00fe001600d821705ee001c03f801b1132001400c86710136023c02e88ed05823dbc05c4019802e01fc76b801b00f5001620d8017000a0064052401d84221614246827f04c215340e1829700ad0046017801f003a004421d88ea802300bc008802d000e04f4012401f805e00ac489401d805e00b400e801f008a004200fc02f12110076015812100da00c42ad802f005a004448484bb006623ac21b890f003a24342bd801f073100ce30f830105d2156c350869f0e661c542ce85fb0afd00c60038915005f001c018802d00ce00ac0174031805a00cc0608031005a00cc015803506ae10ec4b84035806210ec4b54031805a00cc060806d005a00cc018803506ae278c21b896a806b00ac4b8843713f1)) (q (ReplayFast.packedGroup 2 0x1fc0008003001e0fd400282750e4a024410781f701dd001600083f50009000661b8003001e0004043805301dd000601c801b03d60144041821103d6000c00082ad091a0a0c176827f003a153400840038012028c04980068003005c02680bf001e008400180730026185c0008fbb004a0aec257859701c6) (ReplayFast.packedGroup 0 0x17009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24576 : (runProg 6 (evenMask 217) (s24576,get4 s24576 0) p24576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h68 h76 h82 h86 h88 h90 h100 h102 h108 h110 h112 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u104 := (R u112 (R u110 (R u108 Z2491 108) 110) 112)
  have u128 := (R u112 (R u110 (R u108 Z2492 108) 110) 112)
  have u80 := (R u112 (R u110 (R u108 Z2493 108) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4442,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1057 86),(R Z5588 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2204,Z6706,Z2204,Z2204⟩,⟨(R u63 Z3241 63),(R Z7748 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4736 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5845,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2549 49),Z7134,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3553⟩,⟨⟨(R u15 Z518 15),(R Z4931 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6166,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),Z7331,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5152 u100 100),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u38 Z1943 38),Z6426,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3035 63),(R Z7545 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4504,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,Z5650,Z1141,Z1141⟩,⟨Z2295,(R Z6975 u104 104),Z2295,Z2295⟩,⟨Z3317,Z7795,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z308 15),Z4762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z5927 u104 104),Z1393,Z1393⟩,⟨(R u113 Z2623 113),(R Z7180 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩,⟨⟨Z618,(R Z4988 u76 76),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6222 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2878,(R (R Z7381 u104 104) u118 118),Z2878,Z2878⟩,Z3831⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5215,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6522,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3095 u44 44),(R (R Z7616 u104 104) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4624,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,(R Z5765 u100 100),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7021 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3439,(R Z7842 u118 118),Z3439,Z3439⟩⟩,⟨⟨Z377,(R Z4839 u100 100),Z377,Z377⟩,⟨Z1452,Z6067,Z1452,Z1452⟩,⟨Z2668,(R Z7235 u82 82),Z2668,Z2668⟩,Z3654⟩,⟨⟨Z683,(R Z5033 u76 76),Z683,Z683⟩,⟨Z1808,(R Z6294 u88 88),Z1808,Z1808⟩,⟨(R u49 Z2930 49),Z7452,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩,⟨⟨Z952,(R Z5276 u100 100),Z952,Z952⟩,⟨Z2104,Z6570,Z2104,Z2104⟩,⟨(R u127 Z3151 127),(R Z7665 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4676,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1273,(R Z5788 u100 100),Z1273,Z1273⟩,⟨(R u113 Z2532 113),(R Z7092 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨(R u65 Z450 65),Z4893,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,Z6118,Z1500,Z1500⟩,⟨(R u49 Z2706 49),(R (R Z7275 u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3708⟩,⟨⟨(R u15 Z726 15),(R Z5063 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z6367 u88 88),Z1897,Z1897⟩,⟨(R Z2989 u26 26),(R Z7509 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3990⟩,⟨⟨Z985,(R Z5467 u100 100),Z985,Z985⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6623 u118 118),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3198 u46 46),Z7702,(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4452,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1075,(R Z5611 u100 100),Z1075,Z1075⟩,⟨(R u108 Z2217 108),(R Z6894 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3254 127),Z7758,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z247,(R Z4743 u76 76),Z247,Z247⟩,⟨Z1345,Z5854,Z1345,Z1345⟩,⟨(R u113 Z2570 113),Z7142,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3575⟩,⟨⟨(R u79 Z550 79),(R (R Z4956 u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1623 32),(R Z6182 u82 82),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u127 Z2841 127),(R Z7341 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3774⟩,⟨⟨(R u15 Z763 15),Z5165,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1983,Z6454,Z1983,Z1983⟩,⟨(R u127 Z3049 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4564 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1153 u31 31),(R Z5670 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u110 Z2326 110),Z6995,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3324,(R (R Z7801 u104 104) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z331 79),Z4800,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1401 32),Z6030,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2634 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨Z643,(R Z4999 u76 76),Z643,Z643⟩,⟨(R u38 Z1723 38),Z6234,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2884,(R Z7402 u88 88),Z2884,Z2884⟩,Z3848⟩,⟨⟨Z917,Z5239,Z917,Z917⟩,⟨(R u38 Z2033 38),Z6538,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u108 Z3105 108),(R Z7632 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4638,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1205 u22 22),(R Z5771 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2511 49),(R Z7047 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3454⟩,⟨⟨Z406,(R Z4863 u100 100),Z406,Z406⟩,⟨(R Z1470 u31 31),Z6078,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2678,(R Z7248 u82 82),Z2678,Z2678⟩,Z3680⟩,⟨⟨(R Z694 u46 46),(R Z5039 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1815 u100 100),Z6314,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2946 113),(R (R Z7472 u104 104) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩,⟨⟨Z965,Z5292,Z965,Z965⟩,⟨Z2109,Z6590,Z2109,Z2109⟩,⟨(R u127 Z3162 127),Z7675,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4204⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4698,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R u90 Z1317 90),Z5822,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2536 113),Z7106,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3501⟩,⟨⟨Z470,Z4902,Z470,Z470⟩,⟨(R u32 Z1516 32),Z6131,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2739 113),(R Z7300 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3718⟩,⟨⟨(R u15 Z731 15),Z5072,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R Z6378 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u90 Z2995 90),(R (R Z7520 u88 88) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4020⟩,⟨⟨(R u68 Z1016 68),(R Z5472 u100 100),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u108 Z2165 108),(R Z6643 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3202 u46 46),Z7722,(R Z3202 u46 46),(R Z3202 u46 46)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4466,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5616 u100 100),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2224 108),(R Z6930 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3261 127),(R Z7769 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4748 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1366 u31 31),Z5867,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2596 49),(R Z7150 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3591⟩,⟨⟨(R u79 Z557 79),(R Z4963 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6194 u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u127 Z2850 127),(R Z7360 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5175,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2001,Z6470,Z2001,Z2001⟩,⟨(R u127 Z3061 127),(R Z7571 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4577 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1176 u88 88),Z5690,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2347 u111 111),(R Z7009 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3397,(R Z7817 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z341 79),Z4807,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1413 32),Z6042,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2653,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2653,Z2653⟩,Z3639⟩,⟨⟨(R u79 Z656 79),(R (R Z5015 u76 76) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6254,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),Z7413,(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128)⟩,Z3859⟩,⟨⟨Z938,(R Z5248 u100 100),Z938,Z938⟩,⟨(R u38 Z2042 38),Z6546,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u108 Z3113 108),Z7646,(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4646,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1256 u26 26),(R Z5776 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2524 49),(R Z7061 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨(R u1 Z426 1),Z4880,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,(R Z6095 u118 118),Z1482,Z1482⟩,⟨Z2688,(R Z7254 u82 82),Z2688,Z2688⟩,Z3688⟩,⟨⟨Z702,(R Z5048 u76 76),Z702,Z702⟩,⟨Z1830,Z6338,Z1830,Z1830⟩,⟨(R u113 Z2956 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩,⟨⟨Z971,Z5437,Z971,Z971⟩,⟨Z2133,Z6598,Z2133,Z2133⟩,⟨(R u127 Z3166 127),Z7689,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4704,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1324 90),Z5827,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2541,Z7112,Z2541,Z2541⟩,Z3525⟩,⟨⟨(R Z483 u26 26),(R Z4914 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1533 90),(R Z6142 u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2750 u118 118),(R Z7311 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3735⟩,⟨⟨(R u15 Z737 15),Z5100,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1927 38),(R Z6398 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u90 Z3006 90),(R Z7525 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4032⟩,⟨⟨Z1038,Z5492,Z1038,Z1038⟩,⟨(R u110 (R u108 Z2174 108) 110),(R Z6651 u104 104),(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R (R Z3225 u118 118) u128 128),Z7735,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z5637,Z1129,Z1129⟩,⟨(R u108 Z2271 108),Z6959,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7779 u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4756,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1388,Z5895,Z1388,Z1388⟩,⟨(R u49 Z2609 49),(R Z7170 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3602⟩,⟨⟨(R Z588 u44 44),(R (R Z4981 u76 76) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6206 u82 82) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2871,Z7374,Z2871,Z2871⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5190,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,Z6495,Z2019,Z2019⟩,⟨Z3082,Z7604,Z3082,Z3082⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4582 u100 100),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1181,Z5706,Z1181,Z1181⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7015,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3432,(R (R Z7830 u104 104) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z353,Z4812,Z353,Z353⟩,⟨Z1429,Z6058,Z1429,Z1429⟩,⟨Z2659,(R (R Z7214 u82 82) u88 88),Z2659,Z2659⟩,Z3645⟩,⟨⟨(R u79 Z660 79),(R (R Z5020 u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,Z6270,Z1786,Z1786⟩,⟨(R u49 Z2914 49),(R Z7427 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3864⟩,⟨⟨Z948,(R Z5269 u100 100),Z948,Z948⟩,⟨(R Z2055 u48 48),(R Z6562 u118 118),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3125 63),(R Z7653 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4662,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1264 90),(R Z5781 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2528 113),(R Z7075 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R u65 Z441 65),Z4888,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1495,Z6106,Z1495,Z1495⟩,⟨(R Z2697 u100 100),(R Z7262 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3699⟩,⟨⟨(R u110 Z715 110),(R Z5056 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1871,(R Z6354 u88 88),Z1871,Z1871⟩,⟨Z2968,(R Z7500 u88 88),Z2968,Z2968⟩,Z3915⟩,⟨⟨Z977,Z5447,Z977,Z977⟩,⟨Z2145,Z6607,Z2145,Z2145⟩,⟨Z3186,(R Z7695 u118 118),Z3186,Z3186⟩,Z4324⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4726,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1333 90),Z5836,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2545 49),Z7127,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3545⟩,⟨⟨(R u90 Z502 90),(R Z4924 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6158,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2775 u22 22),(R (R Z7318 u88 88) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3741⟩,⟨⟨(R u79 Z749 79),Z5131,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1934 38),Z6414,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3012,(R Z7536 u88 88),Z3012,Z3012⟩,(R Z4056 u76 76)⟩,⟨⟨(R Z1048 u22 22),Z5501,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2178 108),(R Z6667 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3235 63),(R Z7741 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4444,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1058 86),Z5591,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2211 u44 44),(R Z6710 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3242 63),(R Z7751 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4738 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5850,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u49 Z2550 49),(R Z7135 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3555⟩,⟨⟨(R u15 Z519 15),(R Z4934 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1617 32),(R Z6170 u82 82),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u127 Z2834 127),Z7333,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3769⟩,⟨⟨(R u15 Z759 15),(R Z5154 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6438,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u63 Z3036 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4508,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,Z5652,Z1142,Z1142⟩,⟨Z2312,(R Z6980 u118 118),Z2312,Z2312⟩,⟨Z3318,(R Z7796 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z309 15),Z4765,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,Z5931,Z1394,Z1394⟩,⟨(R u113 Z2624 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R u15 Z621 15),(R Z4989 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6226 u82 82) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2880,(R Z7382 u104 104),Z2880,Z2880⟩,Z3832⟩,⟨⟨(R Z887 u22 22),Z5219,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6526 u118 118),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3096 u44 44),(R Z7617 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4124⟩⟩,⟨⟨⟨Z88,Z4626,Z88,Z88⟩,⟨(R u32 Z1199 32),(R Z5766 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7034 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3446,(R Z7852 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R Z378 u4 4),Z4846,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1464,Z6070,Z1464,Z1464⟩,⟨Z2669,(R (R Z7236 u82 82) u118 118),Z2669,Z2669⟩,Z3660⟩,⟨⟨Z688,(R Z5034 u76 76),Z688,Z688⟩,⟨(R Z1812 u100 100),Z6298,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2932 49),(R Z7454 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨Z961,Z5285,Z961,Z961⟩,⟨Z2105,(R Z6574 u104 104),Z2105,Z2105⟩,⟨(R u127 Z3152 127),(R Z7667 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4188⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4684,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1277,Z5817,Z1277,Z1277⟩,⟨(R u113 Z2533 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩,⟨⟨(R u65 Z452 65),Z4895,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1503 32),Z6122,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2707 49),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3710⟩,⟨⟨(R u15 Z727 15),Z5065,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R Z6370 u88 88),Z1911,Z1911⟩,⟨(R Z2990 u26 26),(R (R Z7510 u88 88) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3992⟩,⟨⟨Z988,(R Z5468 u100 100),Z988,Z988⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6630 u104 104),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3199,(R Z7705 u104 104),Z3199,Z3199⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1110 86),(R Z5612 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2218 108),(R Z6905 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3256 127),(R Z7766 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4744 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1355,Z5855,Z1355,Z1355⟩,⟨(R u113 Z2575 113),Z7144,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩,⟨⟨(R u79 Z551 79),(R Z4959 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z6183 u82 82),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u127 Z2846 127),(R Z7355 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3793⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5166,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1989,Z6459,Z1989,Z1989⟩,⟨(R u127 Z3051 127),(R Z7554 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4566 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u31 31),(R Z5671 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u110 Z2328 110),Z6998,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3325,(R Z7802 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z334 79),Z4801,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,Z6031,Z1404,Z1404⟩,⟨(R u113 Z2635 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u79 Z646 79),(R Z5000 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1736,Z6242,Z1736,Z1736⟩,⟨Z2885,(R Z7405 u88 88),Z2885,Z2885⟩,Z3849⟩,⟨⟨Z922,Z5240,Z922,Z922⟩,⟨(R u38 Z2034 38),Z6539,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u108 Z3107 108),Z7643,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4140⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4640,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1235,(R Z5772 u100 100),Z1235,Z1235⟩,⟨(R u49 Z2514 49),(R Z7052 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u1 Z414 1),(R Z4865 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1471 u31 31),Z6079,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2682,(R Z7249 u82 82),Z2682,Z2682⟩,Z3682⟩,⟨⟨(R Z695 u46 46),(R Z5040 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1819,Z6318,Z1819,Z1819⟩,⟨(R u113 Z2947 113),(R Z7473 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩,⟨⟨Z966,Z5295,Z966,Z966⟩,⟨Z2125,Z6591,Z2125,Z2125⟩,⟨(R u127 Z3163 127),Z7677,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4700,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u90 Z1318 90),Z5823,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2537 113),Z7108,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3505⟩,⟨⟨Z472,(R Z4906 u76 76),Z472,Z472⟩,⟨(R (R Z1525 u22 22) u26 26),Z6134,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2743 113),(R Z7307 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩,⟨⟨(R u15 Z732 15),(R Z5092 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R Z6390 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u90 Z2998 90),(R Z7522 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4022⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5481,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u110 Z2168 110),(R (R Z6646 u104 104) u118 118),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z3203 u46 46),(R Z7730 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4468,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5630,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u108 Z2225 108),(R Z6949 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z7770,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4749 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1375,Z5879,Z1375,Z1375⟩,⟨(R u49 Z2597 49),Z7151,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3593⟩,⟨⟨(R Z562 u76 76),(R Z4964 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6195 u82 82),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u127 Z2852 127),(R Z7363 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5177,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2002,Z6482,Z2002,Z2002⟩,⟨(R u127 Z3062 127),Z7588,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4578 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),Z5691,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7010,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3399,(R Z7820 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z343 79),Z4808,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,(R Z6046 u88 88),Z1414,Z1414⟩,⟨Z2655,(R (R Z7209 u82 82) u88 88),Z2655,Z2655⟩,Z3641⟩,⟨⟨(R u79 Z657 79),(R (R Z5016 u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u100 100),Z6262,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z7416 u104 104),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,Z3860⟩,⟨⟨Z939,Z5250,Z939,Z939⟩,⟨(R u38 Z2043 38),Z6547,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u108 Z3117 108),Z7649,(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4648,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1259 u26 26),(R Z5777 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2525 113),(R Z7066 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3463⟩,⟨⟨(R u65 Z434 65),Z4883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,Z6098,Z1490,Z1490⟩,⟨Z2691,(R (R Z7255 u82 82) u118 118),Z2691,Z2691⟩,Z3690⟩,⟨⟨(R u110 Z704 110),(R Z5049 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z6342 u118 118),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2958 113),(R Z7495 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3883⟩,⟨⟨Z972,Z5440,Z972,Z972⟩,⟨Z2134,(R Z6602 u104 104),Z2134,Z2134⟩,⟨Z3175,(R Z7690 u104 104),Z3175,Z3175⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4708,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1326 90),Z5829,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u49 Z2542 49),Z7115,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨(R Z484 u26 26),(R Z4918 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u86 Z1534 86),(R Z6143 u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u38 Z2756 38),(R (R Z7313 u88 88) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3737⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5120,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1928 38),Z6402,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u90 Z3007 90),(R Z7528 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4040⟩,⟨⟨(R Z1044 u22 22),Z5493,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6662,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u63 Z3232 63),Z7738,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1130,Z5640,Z1130,Z1130⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6964 u104 104),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3269 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z300,(R Z4758 u100 100),Z300,Z300⟩,⟨Z1389,Z5903,Z1389,Z1389⟩,⟨(R u49 Z2610 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4983 u76 76),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6207 u82 82) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2872,(R Z7375 u118 118),Z2872,Z2872⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5191,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,(R Z6506 u104 104),Z2022,Z2022⟩,⟨Z3086,(R Z7605 u104 104),Z3086,Z3086⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4584 u100 100),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1187 32),(R Z5761 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7016 u104 104),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨Z3433,(R Z7831 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z356,(R Z4828 u100 100),Z356,Z356⟩,⟨(R u90 Z1435 90),Z6062,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2664,(R Z7226 u82 82),Z2664,Z2664⟩,Z3647⟩,⟨⟨Z669,(R Z5029 u76 76),Z669,Z669⟩,⟨Z1787,Z6282,Z1787,Z1787⟩,⟨(R u49 Z2920 49),(R Z7446 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨Z949,(R Z5270 u100 100),Z949,Z949⟩,⟨Z2083,(R Z6563 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3127 63),Z7654,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4664,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1265 90),(R Z5782 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2529 113),(R Z7083 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R u65 Z446 65),Z4889,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,Z6107,Z1496,Z1496⟩,⟨(R Z2698 u100 100),(R (R Z7265 u82 82) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3703⟩,⟨⟨(R u110 Z716 110),Z5058,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u38 Z1873 38),(R Z6362 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2977,(R Z7502 u88 88),Z2977,Z2977⟩,Z3922⟩,⟨⟨Z979,Z5451,Z979,Z979⟩,⟨Z2146,Z6618,Z2146,Z2146⟩,⟨Z3188,Z7696,Z3188,Z3188⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4728,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5837,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u49 Z2546 49),Z7128,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3546⟩,⟨⟨(R u90 Z504 90),(R (R Z4927 u76 76) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u86 Z1546 86),Z6159,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2806,Z7322,Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u79 Z751 79),Z5135,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1936 38),Z6418,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z3024 63),(R Z7538 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u86 Z1051 86),Z5506,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u110 Z2180 110),Z6670,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3237 63),Z7745,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1059 86),Z5595,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2212 u44 44),(R Z6711 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7752 u104 104) u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4739 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z5851,Z1341,Z1341⟩,⟨(R u49 Z2551 49),(R Z7138 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3561⟩,⟨⟨(R u15 Z529 15),(R Z4935 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u32 Z1620 32),(R Z6174 u82 82),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u127 Z2837 127),(R Z7336 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3771⟩,⟨⟨(R u15 Z760 15),(R Z5155 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R Z6442 u118 118),Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1150 u31 31),(R Z5665 u100 100),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2318 u46 46),Z6993,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3320,(R Z7797 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z320 15),(R Z4774 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1399 32),Z5943,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2632 113),(R Z7185 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u15 Z622 15),(R Z4990 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6227 u82 82) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2882,Z7385,Z2882,Z2882⟩,Z3842⟩,⟨⟨(R Z888 u26 26),Z5220,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2029 u111 111),Z6534,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3097 u44 44),(R Z7630 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4628,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1200 32),(R Z5768 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7039 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3451⟩,⟨⟨(R u68 Z380 68),(R Z4860 u100 100),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1465,Z6071,Z1465,Z1465⟩,⟨Z2670,(R Z7240 u82 82),Z2670,Z2670⟩,Z3661⟩,⟨⟨Z692,(R Z5035 u76 76),Z692,Z692⟩,⟨(R Z1813 u100 100),Z6302,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2940 113),(R Z7468 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩,⟨⟨Z963,Z5289,Z963,Z963⟩,⟨Z2107,(R Z6575 u104 104),Z2107,Z2107⟩,⟨(R u127 Z3153 127),(R Z7670 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4194⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z4688,(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1287,Z5820,Z1287,Z1287⟩,⟨(R u113 Z2534 113),(R Z7100 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩,⟨⟨Z455,Z4896,Z455,Z455⟩,⟨(R u32 Z1504 32),Z6126,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2719 49),(R Z7282 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3713⟩,⟨⟨(R u15 Z728 15),Z5066,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,(R (R Z6374 u88 88) u104 104),Z1912,Z1912⟩,⟨(R Z2991 u26 26),(R (R Z7515 u88 88) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4000⟩,⟨⟨(R u68 Z1004 68),(R Z5470 u100 100),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z6631 u104 104),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R Z3200 u46 46),(R Z7715 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5614 u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2219 108),(R (R Z6910 u82 82) u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3257 127),Z7767,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z275,(R Z4745 u76 76),Z275,Z275⟩,⟨Z1356,Z5861,Z1356,Z1356⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7145 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3579⟩,⟨⟨(R u79 Z555 79),(R Z4960 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z6186 u82 82),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u127 Z2847 127),Z7356,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3794⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5169,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1990,(R Z6466 u104 104),Z1990,Z1990⟩,⟨(R u127 Z3056 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4568 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z5684,Z1167,Z1167⟩,⟨(R u110 Z2329 110),(R Z6999 u118 118),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3347,Z7807,Z3347,Z3347⟩⟩,⟨⟨(R u79 Z335 79),(R Z4803 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1411 32),(R Z6034 u82 82),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2636 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u79 Z647 79),(R Z5001 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6246,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R Z7408 u88 88),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩,Z3854⟩,⟨⟨Z934,Z5244,Z934,Z934⟩,⟨Z2036,(R Z6542 u104 104),Z2036,Z2036⟩,⟨(R u108 Z3111 108),Z7644,(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4144⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4642,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1247,(R Z5773 u100 100),Z1247,Z1247⟩,⟨(R u49 Z2515 49),(R Z7054 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R u1 Z415 1),(R Z4866 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,Z6091,Z1478,Z1478⟩,⟨Z2684,(R (R Z7250 u82 82) u104 104),Z2684,Z2684⟩,Z3683⟩,⟨⟨(R Z696 u46 46),(R Z5041 u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1821,(R Z6322 u104 104),Z1821,Z1821⟩,⟨(R u113 Z2953 113),(R Z7486 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩,⟨⟨Z969,Z5310,Z969,Z969⟩,⟨Z2130,(R Z6594 u118 118),Z2130,Z2130⟩,⟨(R u127 Z3164 127),(R Z7685 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4224⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z4701,(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R u90 Z1320 90),Z5825,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2538 113),Z7109,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩,⟨⟨Z474,(R Z4908 u76 76),Z474,Z474⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6138,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2744 113),(R Z7308 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩,⟨⟨(R u15 Z734 15),Z5095,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1922 u102 102),(R (R Z6394 u88 88) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3002,(R Z7523 u88 88),Z3002,Z3002⟩,Z4024⟩,⟨⟨Z1023,Z5488,Z1023,Z1023⟩,⟨(R u110 Z2169 110),(R (R Z6647 u104 104) u118 118),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u110 Z3209 110),Z7733,(R u110 Z3209 110),(R u110 Z3209 110)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4476 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5635,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R Z2241 u111 111),(R (R Z6952 u88 88) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3265 63),(R Z7774 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4750 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1381,Z5883,Z1381,Z1381⟩,⟨(R u49 Z2598 49),(R Z7155 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3595⟩,⟨⟨(R Z586 u4 4),(R Z4965 u76 76),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1659,(R Z6198 u82 82),Z1659,Z1659⟩,⟨Z2855,Z7367,Z2855,Z2855⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5180,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,(R Z6486 u118 118),Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z7590 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4579 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1179 u88 88),Z5692,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7013,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3417,(R (R Z7821 u104 104) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z344 79),Z4810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1422 90),Z6050,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2656,(R (R Z7212 u82 82) u88 88),Z2656,Z2656⟩,Z3642⟩,⟨⟨(R u79 Z658 79),(R (R Z5018 u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z6266 u104 104),Z1765,Z1765⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128),Z7420,(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128)⟩,Z3861⟩,⟨⟨Z940,Z5251,Z940,Z940⟩,⟨(R u38 Z2046 38),Z6558,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3119 u128 128),(R Z7650 u118 118),(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4652,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1260 u26 26),(R Z5778 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2526 113),(R Z7068 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨(R u65 Z437 65),Z4886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1492,Z6099,Z1492,Z1492⟩,⟨(R Z2694 u100 100),(R Z7256 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3691⟩,⟨⟨(R u110 Z706 110),(R Z5054 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1843 u4 4) u44 44),Z6346,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2961,(R Z7498 u88 88),Z2961,Z2961⟩,Z3885⟩,⟨⟨Z974,Z5441,Z974,Z974⟩,⟨Z2136,(R Z6603 u104 104),Z2136,Z2136⟩,⟨Z3177,Z7691,Z3177,Z3177⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4722,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1327 90),Z5830,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2543 49),(R Z7116 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3539⟩,⟨⟨(R u90 Z491 90),(R Z4919 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u86 Z1535 86),Z6146,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u38 Z2761 38),(R Z7314 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3738⟩,⟨⟨(R u79 Z747 79),Z5125,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1930 38),Z6410,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u90 Z3009 90),(R (R Z7529 u88 88) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4044⟩,⟨⟨(R Z1045 u22 22),Z5496,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2176 108),Z6663,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3233 63),(R Z7739 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,Z5644,Z1132,Z1132⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6970,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7781 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4760,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1390,Z5907,Z1390,Z1390⟩,⟨(R u113 Z2621 113),(R Z7176 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4984 u76 76),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6210 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2874,(R Z7377 u104 104),Z2874,Z2874⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5209,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6507 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3092 u44 44),Z7611,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4586 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1190 32),(R Z5762 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7019 u104 104),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3434,(R (R Z7832 u104 104) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z369,Z4835,Z369,Z369⟩,⟨(R (R Z1445 u76 76) u96 96),Z6063,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2665,(R Z7228 u82 82),Z2665,Z2665⟩,Z3651⟩,⟨⟨Z671,(R Z5030 u76 76),Z671,Z671⟩,⟨Z1789,(R Z6286 u118 118),Z1789,Z1789⟩,⟨(R u49 Z2921 49),Z7447,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩,⟨⟨Z950,(R Z5274 u100 100),Z950,Z950⟩,⟨Z2084,Z6566,Z2084,Z2084⟩,⟨(R u63 Z3128 63),Z7657,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1267 90),(R Z5786 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2530 113),(R Z7085 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R u65 Z447 65),Z4891,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,Z6110,Z1497,Z1497⟩,⟨(R Z2699 u100 100),(R Z7269 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3704⟩,⟨⟨(R u110 Z717 110),Z5060,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u38 Z1874 38),(R Z6363 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2986,(R (R Z7505 u88 88) u104 104),Z2986,Z2986⟩,Z3962⟩,⟨⟨Z981,Z5452,Z981,Z981⟩,⟨Z2156,Z6619,Z2156,Z2156⟩,⟨Z3192,(R Z7698 u104 104),Z3192,Z3192⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4732,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5840,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u49 Z2547 49),Z7129,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3547⟩,⟨⟨(R Z507 u76 76),(R Z4929 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6162 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2814 63),(R Z7325 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩,⟨⟨(R u79 Z752 79),(R Z5149 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1937 38),(R Z6422 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z3025 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u86 Z1052 86),Z5507,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2189,(R Z6702 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3238 63),(R Z7746 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4432 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4448,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,Z5596,Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z6889,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7753 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4741 u76 76) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z5852,Z1343,Z1343⟩,⟨(R u113 Z2569 113),Z7139,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3572⟩,⟨⟨(R u15 Z531 15),(R Z4953 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1621 32),(R (R Z6178 u82 82) u88 88),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u127 Z2840 127),Z7340,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3773⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5156 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1978,Z6446,Z1978,Z1978⟩,⟨(R u127 Z3045 127),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4560 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1151 u31 31),(R Z5669 u100 100),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2319 u46 46),(R Z6994 u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3323,(R Z7800 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z328 79),Z4777,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1400 32),(R Z5947 u118 118),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2633 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u15 Z634 15),(R Z4995 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z6230 u82 82),Z1712,Z1712⟩,⟨Z2883,(R Z7398 u88 88),Z2883,Z2883⟩,Z3847⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5237 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z2031 38),Z6535,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u108 Z3100 108),Z7631,(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4632,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1202 32),(R Z5769 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2509 49),(R Z7043 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4861 u100 100),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1469 u31 31),(R Z6075 u104 104),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2671,(R (R Z7246 u82 82) u118 118),Z2671,Z2671⟩,Z3677⟩,⟨⟨(R Z693 u46 46),(R Z5037 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1814 u100 100),Z6310,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2943 113),(R Z7471 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3877⟩,⟨⟨Z964,Z5291,Z964,Z964⟩,⟨Z2108,Z6578,Z2108,Z2108⟩,⟨(R u127 Z3154 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4196⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4692,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u90 Z1315 90),Z5821,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u113 Z2535 113),Z7104,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3500⟩,⟨⟨Z459,Z4901,Z459,Z459⟩,⟨Z1510,Z6130,Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3716⟩,⟨⟨(R u15 Z730 15),Z5070,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),(R (R Z6375 u88 88) u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2992,(R Z7519 u88 88),Z2992,Z2992⟩,(R Z4012 u100 100)⟩,⟨⟨(R u68 Z1006 68),(R Z5471 u100 100),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u108 Z2164 108),(R Z6642 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3201 u46 46),(R (R Z7716 u104 104) u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5615 u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2223 108),(R Z6925 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3259 127),(R Z7768 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4746 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1364 u31 31),Z5866,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2594,Z7146,Z2594,Z2594⟩,Z3589⟩,⟨⟨(R u79 Z556 79),(R Z4961 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6190 u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2849 127),Z7359,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩,⟨⟨Z811,Z5170,Z811,Z811⟩,⟨Z1998,(R Z6467 u104 104),Z1998,Z1998⟩,⟨(R u127 Z3057 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4572 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1168,Z5688,Z1168,Z1168⟩,⟨(R u110 Z2330 110),(R Z7002 u104 104),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3395,(R Z7815 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z340 79),Z4806,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1412 32),Z6038,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2647,(R (R Z7207 u82 82) u88 88),Z2647,Z2647⟩,Z3637⟩,⟨⟨(R u79 Z648 79),(R (R Z5014 u76 76) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6250,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R Z7409 u88 88) u118 118),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,Z3858⟩,⟨⟨Z937,Z5245,Z937,Z937⟩,⟨Z2037,(R Z6543 u104 104),Z2037,Z2037⟩,⟨Z3112,(R Z7645 u104 104),Z3112,Z3112⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4644,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1248,(R Z5774 u100 100),Z1248,Z1248⟩,⟨(R u49 Z2518 49),Z7058,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨(R u1 Z423 1),(R Z4867 u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1479,(R Z6094 u118 118),Z1479,Z1479⟩,⟨Z2686,(R Z7251 u82 82),Z2686,Z2686⟩,Z3686⟩,⟨⟨(R Z697 u46 46),(R Z5044 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1824,Z6326,Z1824,Z1824⟩,⟨(R u113 Z2955 113),(R Z7491 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨Z970,Z5436,Z970,Z970⟩,⟨Z2131,(R Z6595 u118 118),Z2131,Z2131⟩,⟨(R u127 Z3165 127),Z7688,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4228⟩⟩,⟨⟨⟨Z194,Z4703,Z194,Z194⟩,⟨(R u90 Z1321 90),Z5826,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2540 113),(R Z7111 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3524⟩,⟨⟨(R Z480 u26 26),(R Z4913 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1532 90),Z6139,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2745 113),(R Z7310 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨(R u15 Z735 15),Z5099,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1925 38),(R (R Z6395 u88 88) u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u90 Z3004 90),(R (R Z7524 u88 88) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4028⟩,⟨⟨Z1037,Z5491,Z1037,Z1037⟩,⟨(R u110 (R u108 Z2173 108) 110),(R Z6650 u104 104),(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u110 Z3222 110),(R Z7734 u104 104),(R u110 Z3222 110),(R u110 Z3222 110)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4484,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5636,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z6957 u88 88) u118 118),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 Z3266 63),(R Z7776 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4753,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1382,Z5891,Z1382,Z1382⟩,⟨(R u49 Z2607 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3596⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4979 u76 76),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6202 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2859,(R Z7370 u104 104),Z2859,Z2859⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5184,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,Z6494,Z2016,Z2016⟩,⟨Z3071,Z7596,Z3071,Z3071⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4580 u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1180 u88 88),Z5700,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z7014 u118 118),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3418,(R Z7822 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z346 79),Z4811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1424 90),Z6054,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2657,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2657,Z2657⟩,Z3644⟩,⟨⟨(R u79 Z659 79),(R (R Z5019 u76 76) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R Z6267 u104 104),Z1770,Z1770⟩,⟨Z2912,Z7422,Z2912,Z2912⟩,Z3863⟩,⟨⟨Z941,Z5257,Z941,Z941⟩,⟨Z2049,Z6559,Z2049,Z2049⟩,⟨Z3124,Z7651,Z3124,Z3124⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1262 90),(R Z5780 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2527 113),Z7072,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨(R u65 Z440 65),Z4887,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,(R Z6102 u82 82),Z1494,Z1494⟩,⟨(R Z2696 u100 100),(R (R Z7258 u82 82) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3697⟩,⟨⟨Z714,(R Z5055 u76 76),Z714,Z714⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z6350 u88 88),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2965,(R (R Z7499 u88 88) u118 118),Z2965,Z2965⟩,Z3886⟩,⟨⟨Z975,(R Z5444 u100 100),Z975,Z975⟩,⟨Z2144,Z6606,Z2144,Z2144⟩,⟨Z3182,Z7694,Z3182,Z3182⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1330 90),Z5835,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2544 49),Z7117,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3540⟩,⟨⟨(R u90 Z495 90),(R Z4922 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6147,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u38 Z2767 38),(R Z7317 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3739⟩,⟨⟨(R u79 Z748 79),(R Z5128 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1931 38),Z6411,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u90 Z3010 90),(R (R Z7532 u88 88) u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4048⟩,⟨⟨(R Z1046 u22 22),Z5497,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2177 108),(R Z6666 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3234 63),Z7740,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4502,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,Z5645,Z1133,Z1133⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6972,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7794 u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4761,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1392,Z5915,Z1392,Z1392⟩,⟨(R u113 Z2622 113),(R Z7178 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4986 u76 76),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6211 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2875,(R Z7380 u104 104),Z2875,Z2875⟩,Z3830⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5212 u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6510,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3094 u44 44),(R Z7615 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4588 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1191 32),(R Z5763 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u110 (R Z2399 u102 102) 110),(R (R Z7020 u104 104) u118 118),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨Z3437,(R Z7840 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z375 u4 4),Z4836,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1447,Z6066,Z1447,Z1447⟩,⟨Z2667,(R (R Z7231 u82 82) u104 104),Z2667,Z2667⟩,Z3652⟩,⟨⟨Z677,(R Z5031 u76 76),Z677,Z677⟩,⟨Z1791,Z6290,Z1791,Z1791⟩,⟨(R u49 Z2927 49),Z7450,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩,⟨⟨Z951,(R Z5275 u100 100),Z951,Z951⟩,⟨Z2086,Z6567,Z2086,Z2086⟩,⟨(R u63 Z3140 63),(R Z7660 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4672,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u90 Z1271 90),(R Z5787 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2531 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨(R u65 Z449 65),Z4892,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z6114 u88 88),Z1499,Z1499⟩,⟨Z2700,(R (R Z7270 u82 82) u118 118),Z2700,Z2700⟩,Z3706⟩,⟨⟨(R Z718 u80 80),Z5061,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u38 Z1879 38),(R Z6366 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2988 u26 26),(R Z7506 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3980⟩,⟨⟨Z983,(R Z5466 u100 100),Z983,Z983⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6622 u118 118),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3195,Z7699,Z3195,Z3195⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4733 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5844,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2548 49),(R Z7130 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3548⟩,⟨⟨Z512,(R Z4930 u76 76),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6163 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2815 63),Z7329,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨(R u79 Z754 79),(R Z5151 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1940 38),(R Z6423 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3030 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u86 Z1053 86),Z5508,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2203,(R Z6703 u118 118),Z2203,Z2203⟩,⟨(R u63 Z3239 63),Z7747,(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4440⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24576 ok24576)
