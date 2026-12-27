import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864786796906020910) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 1116998268757737512) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510664) (lf 1564760) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 141304224653533)) (node (node (lf 2885787659) (lf 1117015865977405536) (lf 2885787659) (lf 2885787659)) (node (lf 136902151184567) (lf 8264979113515059462196) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 945830694041911304) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 3691175955) (lf 9298059812248247402512) (lf 3691175955) (lf 3691175955)) (node (lf 13490495621) (lf 9298239979323086733370) (lf 13490495621) (lf 13490495621)) (node (lf 16980484331) (lf 12348489748) (lf 16980484331) (lf 16980484331)) (lf 3539277)) (node (node (lf 6510092321) (lf 1135012667535654940) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 9150666047623862812768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 14764703832) (lf 139104664461493) (lf 139104664461493)) (lf 3359103))) (node (node (node (lf 1335431) (lf 1008905283517022260) (lf 1335431) (lf 1335431)) (node (lf 31339638579221) (lf 1008923970718318632) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 107758515585092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105535)) (node (node (lf 9731940491) (lf 1134986279256293392) (lf 9731940491) (lf 9731940491)) (node (lf 138001260109995) (lf 8855337974269622157364) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 990868890009632780) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 12349259912) (lf 100059182333980) (lf 12349259912) (lf 12349259912)) (node (lf 8486466157489772093634) (lf 8855401031261475225664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 115459861659686) (lf 16040943823) (lf 16040943823)) (lf 3359067)) (node (node (lf 127005875364007) (lf 1117012562409111580) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101141137) (lf 14966423564) (lf 15101141137) (lf 15101141137)) (node (lf 16577650871) (lf 882806687940509752) (lf 16577650871) (lf 16577650871)) (lf 1008913528579162128))) (node (node (node (lf 107761535877253) (lf 1008908582051905594) (lf 107761535877253) (lf 107761535877253)) (node (lf 65424633258007) (lf 7379508373079091216430) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353243) (lf 990907373118521426) (lf 16980353243) (lf 16980353243)) (lf 8658034785)) (node (node (lf 13892968591) (lf 8855220860888101011472) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 9298276004821570879540) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098341) (lf 801717703512834060) (lf 8121098341) (lf 8121098341)) (lf 3359031)) (node (node (lf 51131384569877) (lf 1116988373152940060) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490512069) (lf 8855401035659521736776) (lf 13490512069) (lf 13490512069)) (node (lf 7852679251) (lf 107764488110136) (lf 7852679251) (lf 7852679251)) (lf 3260771)) (node (node (lf 11745452171) (lf 1080959575597105192) (lf 11745452171) (lf 11745452171)) (node (lf 16309248211) (lf 91265840758804) (lf 16309248211) (lf 16309248211)) (node (lf 140754200461496) (lf 129749620555836) (lf 140754200461496) (lf 140754200461496)) (lf 123156241842204))) (node (node (node (lf 1122313) (lf 1080973872671359048) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 9150548926545760272430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 990866690986377224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162371)) (node (node (lf 3422724115) (lf 8264979093723850162192) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705601568) (lf 9298239977124063477814) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 7453376395475658784780) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 1826977) (lf 1116992771199516700) (lf 1826977) (lf 1826977)) (node (lf 7315480645) (lf 9150566958536455831630) (lf 7315480645) (lf 7315480645)) (node (lf 13724936103172250681396) (lf 108864805060676) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539313)) (node (node (lf 11142328850567594852366) (lf 1008906378532012072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 12348809272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 9003074065242245660740) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 119857706909736)))) (node (node (node (node (lf 548869) (lf 981880387217866798) (lf 548869) (lf 548869)) (node (lf 102816619602099) (lf 981894675969933352) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961242) (lf 14764728412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606975708)) (node (node (lf 10403029131) (lf 1135039058432458864) (lf 10403029131) (lf 10403029131)) (node (lf 16711622837) (lf 7379562419573154644020) (lf 16711622837) (lf 16711622837)) (node (lf 1925315) (lf 7453367386077380771848) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 1499287) (lf 8265105194513416765456) (lf 1499287) (lf 1499287)) (node (lf 47834058006599) (lf 8043681241621995257920) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484325) (lf 14093533204) (lf 16980484325) (lf 16980484325)) (lf 3490127)) (node (node (lf 15100813457) (lf 1008916274136809500) (lf 15100813457) (lf 15100813457)) (node (lf 13893197967) (lf 630578720997998600) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 134155183489116) (lf 8121147479) (lf 8121147479)) (lf 3473791))) (node (node (node (lf 1597579) (lf 1135014320561684532) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 1008926169741606952) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 1062972120760156228) (lf 68725987057755) (lf 68725987057755)) (lf 2056383)) (node (node (lf 1140973579) (lf 837748699420753936) (lf 1140973579) (lf 1140973579)) (node (lf 1126004372998078634) (lf 8855364995867386429492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 3959660571) (lf 113254932480028) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 9150566950839874437184) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 134151559610406) (lf 16040714415) (lf 16040714415)) (lf 3277149)) (node (node (lf 1035927981531652258) (lf 1135030259721961500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131955221397648) (lf 909832137485139980) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121131097) (lf 945863679390810172) (lf 8121131097) (lf 8121131097)) (lf 4496621596))) (node (node (node (lf 4764917767) (lf 927848738507571264) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123407757334) (lf 9297969756748374245422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1062970465587028060) (lf 778331) (lf 778331)) (lf 8657838145)) (node (node (lf 1224996691971784716) (lf 8043591143241168617488) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516155) (lf 8855301946572114755638) (lf 516155) (lf 516155)) (node (lf 7583899689) (lf 882782497342455820) (lf 7583899689) (lf 7583899689)) (lf 3359035)) (node (node (lf 85837127663781805736280084) (lf 900818886352863260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 110514207752328) (lf 8855419050058031251528) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846332147) (lf 12348751928) (lf 16846332147) (lf 16846332147)) (lf 3309929)) (node (node (lf 15771984011) (lf 837768490630152232) (lf 15771984011) (lf 15771984011)) (node (lf 16443482323) (lf 108858027065364) (lf 16443482323) (lf 16443482323)) (node (lf 8255332443) (lf 891820484265033796) (lf 8255332443) (lf 8255332443)) (lf 136350381572124))) (node (node (node (lf 40134926016521) (lf 1008919579315667022) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279136309) (lf 9150666020136072118318) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564941984) (lf 101164197019656) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 14161207443) (lf 7896071233846752313360) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231119008) (lf 7896071256936496496698) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 909804096448970764) (lf 16040943819) (lf 16040943819)) (lf 3293509)) (node (node (lf 1826971) (lf 963872580610506780) (lf 1826971) (lf 1826971)) (node (lf 7315480589) (lf 8265123247394833252438) (lf 7315480589) (lf 7315480589)) (node (lf 139104933028083) (lf 129755526299716) (lf 139104933028083) (lf 139104933028083)) (lf 3342709)) (node (node (lf 16040452267) (lf 864793387331960872) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 13154902084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68726792364093) (lf 1062960569982320714) (lf 68726792364093) (lf 68726792364093)) (lf 131952334995496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116988376039227438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213598867) (lf 1135017065582231592) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 15839518828) (lf 121510733439131) (lf 121510733439131)) (lf 1056891)) (node (node (lf 13624270987) (lf 810727101253779472) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 8265006135112823734324) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 8117459179931387346952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077)) (node (node (lf 12282159239) (lf 8265123208911926280208) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 9298059838636526469184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 129749620326420) (lf 7584211047) (lf 7584211047)) (lf 3277139)) (node (node (lf 417827) (lf 1008919572671741980) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 891787499385962504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 801731997163995174) (lf 16712130803) (lf 16712130803)) (lf 107212047613968))) (node (node (node (lf 1409359877) (lf 963877534855512118) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299797) (lf 1080987063388209192) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605853) (lf 1062958370959122502) (lf 68725718605853) (lf 68725718605853)) (lf 1958079)) (node (node (lf 5301985295) (lf 963849490866176016) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026805) (lf 8265123228703135580212) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 111060070252556) (lf 16040911047) (lf 16040911047)) (lf 3326251)) (node (node (lf 14698111123) (lf 131948911853596) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 9298167925027583557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723052) (lf 129753781469226) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3440993)) (node (node (lf 3825541159) (lf 810743593928343592) (lf 3825541159) (lf 3825541159)) (node (lf 63228026183699) (lf 76972190007308) (lf 63228026183699) (lf 63228026183699)) (node (lf 8120901689) (lf 1098986069003108412) (lf 8120901689) (lf 8120901689)) (lf 100066497314844))) (node (node (node (lf 11208302727) (lf 1008913531800387648) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 7379562416274619760686) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 7231754255613330292744) (lf 1827035) (lf 1827035)) (lf 17249050817)) (node (node (lf 1187983) (lf 9297969740255699828752) (lf 1187983) (lf 1187983)) (node (lf 1564859) (lf 9298059833138968330294) (lf 1564859) (lf 1564859)) (node (lf 13282196221107966115880) (lf 990868890009960460) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3350935)) (node (node (lf 221199) (lf 1008905279020367900) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 9150593976835685220424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 13153894460) (lf 16577880243) (lf 16577880243)) (lf 3260781)) (node (node (lf 1400973) (lf 981883680853491752) (lf 1400973) (lf 1400973)) (node (lf 14765670596) (lf 120952655151124) (lf 14765670596) (lf 14765670596)) (node (lf 16980599019) (lf 909834882774548548) (lf 16980599019) (lf 16980599019)) (lf 98966985670696))) (node (node (node (lf 9740205152083120300036) (lf 1008923977362178134) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 35737953542185) (lf 7084369478396991160372) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 111059801817096) (lf 942183) (lf 942183)) (lf 3416479)) (node (node (lf 945853788618670227) (lf 9150449830861283524624) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 680003) (lf 9298023806540972556346) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 8707809035685718540300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743)) (node (node (lf 1564815) (lf 1135009369000722460) (lf 1564815) (lf 1564815)) (node (lf 7315628045) (lf 9150666042126304673878) (lf 7315628045) (lf 7315628045)) (node (lf 16443662517) (lf 129755660517446) (lf 16443662517) (lf 16443662517)) (lf 3539321)) (node (node (lf 8781505959233624260750) (lf 1116994970222805032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 13288333382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672121417788) (lf 136347495456808)))) (node (node (node (node (lf 1335429) (lf 837768497676632116) (lf 1335429) (lf 1335429)) (node (lf 8929061900174174208146) (lf 1080977167783411752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410684874907) (lf 882796792805621798) (lf 120410684874907) (lf 120410684874907)) (lf 2105595)) (node (node (lf 7453250302387237781643) (lf 981863889643995152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550665754) (lf 7600959377255090946100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827461) (lf 8707854069482969071624) (lf 827461) (lf 827461)) (lf 3473695)) (node (node (lf 12416458889) (lf 9298167898639304491024) (lf 12416458889) (lf 12416458889)) (node (lf 113812943986823) (lf 9150512907644345892928) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194347) (lf 11140562982) (lf 16175194347) (lf 16175194347)) (lf 3178841)) (node (node (lf 1368103) (lf 1117010363385823260) (lf 1368103) (lf 1368103)) (node (lf 16175079631) (lf 990866691188293640) (lf 16175079631) (lf 16175079631)) (node (lf 16577880279) (lf 1062947375842558002) (lf 16577880279) (lf 16577880279)) (lf 864780748316999696))) (node (node (node (lf 4630683653) (lf 1116999922186387510) (lf 4630683653) (lf 4630683653)) (node (lf 16376045746) (lf 1135039055815114792) (lf 16376045746) (lf 16376045746)) (node (lf 8389369885) (lf 1062960575552520266) (lf 8389369885) (lf 8389369885)) (lf 8658067569)) (node (node (lf 11745222795) (lf 1116971880478474256) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860085) (lf 9150593965840568942644) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959)) (lf 3522863)) (node (node (lf 981886983751221386) (lf 864786790262095900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286981) (lf 7896134315027861192776) (lf 5973286981) (lf 5973286981)) (node (lf 17248952557) (lf 108863597101106) (lf 17248952557) (lf 17248952557)) (lf 3539297)) (node (node (lf 10994736881380318601250) (lf 900815587817930792) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470512453668770955282) (lf 1062972117002059788) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200477940) (lf 990902974870536252) (lf 140754200477940) (lf 140754200477940)) (lf 109964249595932))) (node (node (node (lf 11208417415) (lf 1116999922857476160) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 8265042160611307880494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 70925010313305) (lf 8707493781512778776584) (lf 70925010313305) (lf 70925010313305)) (lf 17248952545)) (node (node (lf 10805715081) (lf 8264961079325340647440) (lf 10805715081) (lf 10805715081)) (node (lf 70922862567457) (lf 8855419040162426601526) (lf 70922862567457) (lf 70922862567457)) (node (lf 7315742795) (lf 882782498684698636) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 1319067) (lf 864791188308672540) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 9298276015816687157320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056519836713138) (lf 720956) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408241)) (node (node (lf 1433647) (lf 1135006070465789992) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 12819185706) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 8707809066472044118084) (lf 16846315707) (lf 16846315707)) (lf 105564055535656))) (node (node (node (lf 13490004101) (lf 1008926176385433690) (lf 13490004101) (lf 13490004101)) (node (lf 106115288719541) (lf 9297978767246163886132) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 1243022085866012676) (lf 8043681215233716191248) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1728707) (lf 9298059835337991585850) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 9003074034455920082956) (lf 8389533805) (lf 8389533805)) (lf 3375437)) (node (node (lf 4362346525) (lf 981890277923356700) (lf 4362346525) (lf 4362346525)) (node (lf 1495254456089526284) (lf 9298167939321234718810) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16712114405) (lf 129755928952906) (lf 16712114405) (lf 16712114405)) (lf 3391869)) (node (node (lf 1581201) (lf 963875879145439272) (lf 1581201) (lf 1581201)) (node (lf 66526963769417) (lf 14966931530) (lf 66526963769417) (lf 66526963769417)) (lf 139105067245789) (lf 138546787147816))))) (node (node (node (node (node (lf 90117) (lf 878307492130979886) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 1135012667535654952) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248956297288) (lf 778328) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 139104664527069)) (node (node (lf 5033271307) (lf 1135030264486920288) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 8855274923874838855732) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 74772696760328) (lf 1990887) (lf 1990887)) (lf 3490065)) (node (node (lf 5838921751) (lf 8043708236831480463376) (lf 5838921751) (lf 5838921751)) (node (lf 15369543813) (lf 9298276008120105762874) (lf 15369543813) (lf 15369543813)) (node (lf 139104396091621) (lf 491540) (lf 139104396091621) (lf 139104396091621)) (lf 3359055)) (node (node (lf 1319057) (lf 927851479636181020) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339913230) (lf 9298240000213807661152) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549813) (lf 15838576728) (lf 16980549813) (lf 16980549813)) (lf 3383707))) (node (node (node (lf 1597575) (lf 1080962877555081268) (lf 1597575) (lf 1597575)) (node (lf 64325255864371) (lf 1080981565829988392) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 122608700555332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439)) (node (node (lf 9731940485) (lf 783705503087001616) (lf 9731940485) (lf 9731940485)) (node (lf 138001260109979) (lf 9150485879449511854132) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 1062926485121302540) (lf 15906676933) (lf 15906676933)) (lf 3227943)) (node (node (lf 101165808402568) (lf 102258474024988) (lf 101165808402568) (lf 101165808402568)) (node (lf 7896134315035445444742) (lf 9150548936441364922432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943791) (lf 11140792358) (lf 16040943791) (lf 16040943791)) (lf 3391835)) (node (node (lf 127005338427527) (lf 1135026961187029020) (lf 127005338427527) (lf 127005338427527)) (node (lf 16175079569) (lf 882782499154460684) (lf 16175079569) (lf 16175079569)) (node (lf 9150697582724241866934) (lf 891813887195267128) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080953530431176720))) (node (node (node (lf 2617319431) (lf 1008913531397734458) (lf 2617319431) (lf 2617319431)) (node (lf 93694038668630720082395158) (lf 8264952088618760306734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980386013) (lf 1098993770618060882) (lf 16980386013) (lf 16980386013)) (lf 8658034753)) (node (node (lf 7600842263877932630150) (lf 9150368766067990708240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570810909) (lf 8264979114614571089974) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584129065) (lf 8117369110137863028748) (lf 7584129065) (lf 7584129065)) (lf 3424567)) (node (node (lf 51131384569869) (lf 819754091852234780) (lf 51131384569869) (lf 51131384569869)) (node (lf 110514274869385) (lf 9150548940839411433544) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679219) (lf 108863999754296) (lf 7852679219) (lf 7852679219)) (lf 3178857)) (node (node (lf 15772016811) (lf 1116988373152940072) (lf 15772016811) (lf 15772016811)) (node (lf 133605361344659) (lf 97862910623764) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 134148203937852) (lf 2056315) (lf 2056315)) (lf 123158389325852))) (node (node (node (lf 22541129293831) (lf 1117002671837872200) (lf 22541129293831) (lf 22541129293831)) (node (lf 1515577) (lf 8855419035764380090414) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450662432) (lf 91268592222216) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3187075)) (node (node (lf 5570207763) (lf 9297996761853464100880) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705568800) (lf 9298276005921082507318) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 891789697939456012) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 1269911) (lf 1135007169977434140) (lf 1269911) (lf 1269911)) (node (lf 5033730061) (lf 9150666037728258162766) (lf 5033730061) (lf 5033730061)) (node (lf 13724918087124272316468) (lf 111063828348996) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178869)) (node (node (lf 11142328850567594819598) (lf 1080963973643681832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 1564732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 8707773038774536716358) (lf 2072701) (lf 2072701)) (lf 123151745089571)))) (node (node (node (node (lf 155655) (lf 1008901984982138926) (lf 155655) (lf 155655)) (node (lf 133602945179827) (lf 1008916274136809512) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357895706) (lf 14967079004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606910172)) (node (node (lf 11476770955) (lf 1135043456478969976) (lf 11476770955) (lf 11476770955)) (node (lf 16711688377) (lf 7600923348458071916596) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 8117450172732132589576) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 1761431) (lf 8855401004873196158992) (lf 1761431) (lf 1761431)) (node (lf 98531217821735768226848834) (lf 8265042170506912530496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399416036) (lf 720916) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539279)) (node (node (lf 15101075617) (lf 1080973869248479260) (lf 15101075617) (lf 15101075617)) (node (lf 16040714439) (lf 74773166194696) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 134156257230956) (lf 8121147447) (lf 8121147447)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 837769597188259894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286613) (lf 1080983764853276712) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 945864779774967878) (lf 53332555816989) (lf 53332555816989)) (lf 2023663)) (node (node (lf 1140973575) (lf 864770297587630096) (lf 1140973575) (lf 1140973575)) (node (lf 1126004372998078618) (lf 9150512901047276126260) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843847) (lf 9395732492) (lf 843847) (lf 843847)) (lf 3195179)) (node (node (lf 6107144219) (lf 117653515862044) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 9298140903429819285568) (lf 1646665) (lf 1646665)) (node (lf 8855513644349823500462) (lf 11408998442) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 1117024657037197340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131956429406352) (lf 909804096918732812) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121131065) (lf 107758045659196) (lf 8121131065) (lf 8121131065)) (lf 95668450738204))) (node (node (node (lf 4765048839) (lf 963877535526600768) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957927) (lf 8855256906177794457646) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 630578715964833800) (lf 778327) (lf 778327)) (lf 17249050873)) (node (node (lf 1224996691971784712) (lf 8264952072126085890064) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516151) (lf 9150449851752004452406) (lf 516151) (lf 516151)) (node (lf 8120770601) (lf 891789696731414540) (lf 8120770601) (lf 8120770601)) (lf 3391803)) (node (node (lf 85837127663781805736280076) (lf 927840484519739420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 120958627840056) (lf 16443662547) (lf 16443662547)) (lf 3342697)) (node (node (lf 102816082649227) (lf 864790088797028392) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443400389) (lf 111057050353684) (lf 16443400389) (lf 16443400389)) (node (lf 8255266907) (lf 8117459212916736180292) (lf 8255266907) (lf 8255266907)) (lf 136352529055772))) (node (node (node (lf 9740205138888510980100) (lf 1080977171206242382) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737953558569) (lf 9298239972726016966702) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 9127297032) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 12013756563) (lf 8043645186436697161744) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 8265006138411358617658) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 8117477196528920117260) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 1237135) (lf 1008908577555300380) (lf 1237135) (lf 1237135)) (node (lf 7315628101) (lf 9150566962934502342742) (lf 7315628101) (lf 7315628101)) (node (lf 16712114419) (lf 134153572876356) (lf 16712114419) (lf 16712114419)) (lf 3252619)) (node (node (lf 11745419407) (lf 900822184887795752) (lf 11745419407) (lf 11745419407)) (node (lf 999917328870719638) (lf 13154115652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419804) (lf 8707854105766852788298) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 131954482479144)))) (node (node (node (node (lf 1106053) (lf 1116999921649516590) (lf 1106053) (lf 1106053)) (node (lf 6863008549520194945170) (lf 963883575726948392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139083) (lf 16376127604) (lf 138003542139083) (lf 138003542139083)) (lf 1056879)) (node (node (lf 11476885643) (lf 837748699420655632) (lf 11476885643) (lf 11476885643)) (node (lf 67624059232299) (lf 8855301945472603127860) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876069) (lf 8117477194329896861704) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 14429642887) (lf 8855419019271705673744) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768159698950) (lf 7896134310629814681664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 93469628776486) (lf 7584211023) (lf 7584211023)) (lf 3293523)) (node (node (lf 1368227) (lf 981902372551442460) (lf 1368227) (lf 1368227)) (node (lf 15101190345) (lf 909801897895477256) (lf 15101190345) (lf 15101190345)) (node (lf 16712130791) (lf 828753594928267302) (lf 16712130791) (lf 16712130791)) (lf 89619861667856))) (node (node (node (lf 4630585349) (lf 1008906383028650038) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025331) (lf 1117015860944044072) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389402717) (lf 111057050468426) (lf 8389402717) (lf 8389402717)) (lf 9445859000902036996286)) (node (node (lf 9731956875) (lf 981863889644093456) (lf 9731956875) (lf 9731956875)) (node (lf 35738222026781) (lf 8855419039062914973748) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 115458116829196) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 12550627467) (lf 136347495235612) (lf 12550627467) (lf 12550627467)) (node (lf 5973286983) (lf 9150666030031676768320) (lf 5973286983) (lf 5973286983)) (node (lf 16175194349) (lf 101167015591986) (lf 16175194349) (lf 16175194349)) (lf 3473761)) (node (node (lf 2751782921) (lf 819750793317302312) (lf 2751782921) (lf 2751782921)) (node (lf 12470512453668972421186) (lf 990868890211549196) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950812216) (lf 909835981346619452) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 102265520603164))) (node (node (node (lf 13355786375) (lf 1080969474624847936) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 7305541231908302716936) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 9731940489) (lf 7084369458605781860368) (lf 9731940489) (lf 9731940489)) (node (lf 1564855) (lf 8855364996966898057270) (lf 1564855) (lf 1564855)) (node (lf 13282196226605658472488) (lf 7305793435686459179020) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3375425)) (node (node (lf 188431) (lf 1080962874132037660) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 9298167929425630068808) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 13288128572) (lf 16846315731) (lf 16846315731)) (lf 3342701)) (node (node (lf 1941675) (lf 1008905279020367912) (lf 1941675) (lf 1941675)) (node (lf 16376365266) (lf 129749620613140) (lf 16376365266) (lf 16376365266)) (node (lf 16980599003) (lf 8117477227315245695044) (lf 16980599003) (lf 16980599003)) (lf 100059182333987))) (node (node (node (lf 9731907719) (lf 1080981571400237142) (lf 9731907719) (lf 9731907719)) (node (lf 66524816023605) (lf 8264961099116549947444) (lf 66524816023605) (lf 66524816023605)) (node (lf 942115) (lf 115457848393736) (lf 942115) (lf 942115)) (lf 3178761)) (node (node (lf 29139004465171) (lf 9298023783451228373008) (lf 29139004465171) (lf 29139004465171)) (node (lf 1614019) (lf 8265042167208377647162) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 990868890010189836) (lf 1941613) (lf 1941613)) (lf 3293511)) (node (node (lf 8191210140627507527822) (lf 900825483422728220) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1495254456089526340) (lf 9298239994716249522262) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 139104933028069) (lf 134153707094086) (lf 139104933028069) (lf 139104933028069)) (lf 3187075)) (node (node (lf 1581231) (lf 1135009369000722472) (lf 1581231) (lf 1581231)) (node (lf 53332287348809) (lf 14966898758) (lf 53332287348809) (lf 53332287348809)) (lf 114852565098911132447113276) (lf 136352529055784)))) (node (node (node (node (lf 1597573) (lf 864790095440904244) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 1117005965339246632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 882806688410271800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105591)) (node (node (lf 1155085) (lf 1008885487810871312) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550600218) (lf 7896107282434980642868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 9395404812) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 101165808402568) (lf 9150666003643397701648) (lf 101165808402568) (lf 101165808402568)) (node (lf 127008023060679) (lf 9298086860234290741312) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194343) (lf 107763280150566) (lf 16175194343) (lf 16175194343)) (lf 3211609)) (node (node (lf 30239724216359) (lf 1135024762163740700) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101190289) (lf 76972189450252) (lf 15101190289) (lf 15101190289)) (node (lf 16577880247) (lf 101160975827000) (lf 16577880247) (lf 16577880247)) (lf 878307490117713936))) (node (node (node (lf 9463472261) (lf 864793393975787578) (lf 9463472261) (lf 9463472261)) (node (lf 16376070325) (lf 1135043453861691432) (lf 16376070325) (lf 16376070325)) (node (lf 12839492374438441861148) (lf 1062960569982378058) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067553)) (node (node (lf 13892706443) (lf 1134986279256391696) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 9298167918430513791028) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 134149814779916) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162419)) (node (node (lf 33537319477261) (lf 927837185984806940) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166948361) (lf 8043708267617806041160) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974509) (lf 11946098738) (lf 1974509) (lf 1974509)) (lf 3162467)) (node (node (lf 10994736874783047434250) (lf 927837185984806952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698602707) (lf 1564692) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 1062960569982206012) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 113262784528412))) (node (node (node (lf 13355901063) (lf 1135014321366990912) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 8855337970971087274030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695256) (lf 9002641686692668473352) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 17248952513)) (node (node (lf 1187977) (lf 9150404794865009737744) (lf 1187977) (lf 1187977)) (node (lf 11806208975238779568160) (lf 9298140897932261146678) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 8117450174931155845132) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 1319063) (lf 900819985864507420) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 8043744299713359953998) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007157) (lf 14764703804) (lf 2007157) (lf 2007157)) (lf 3457393)) (node (node (lf 61026049810471) (lf 864791188308672552) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587207) (lf 12819251250) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 990899676335767620) (lf 16846250203) (lf 16846250203)) (lf 105557613084712))) (node (node (node (lf 13490069641) (lf 1080987066810892384) (lf 13490069641) (lf 13490069641)) (node (lf 12416639157) (lf 7084387492795500675124) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 10182836931262867980292) (lf 8265042144118633463824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 11140382740) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391821)) (node (node (lf 6509830173) (lf 1008911876090232860) (lf 6509830173) (lf 6509830173)) (node (lf 1495254456089477132) (lf 9150666044325327929434) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 136905641205941) (lf 134153975529546) (lf 136905641205941) (lf 136905641205941)) (lf 3416479)) (node (node (lf 1974465) (lf 981890277923356712) (lf 1974465) (lf 1974465)) (node (lf 12691900407449987498056) (lf 14094426194) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 139105067180253) (lf 810743601377476654))))) (node (node (node (node (node (lf 155653) (lf 963865988708352046) (lf 155653) (lf 155653)) (node (lf 32439284424723) (lf 927851479636181032) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 1826904) (lf 1794139) (lf 1794139)) (lf 9445872513900345131228)) (node (node (lf 5033517067) (lf 1117024659922944112) (lf 5033517067) (lf 5033517067)) (node (lf 12953526453) (lf 9150422829054728552500) (lf 12953526453) (lf 12953526453)) (node (lf 1892547) (lf 990866690986704904) (lf 1892547) (lf 1892547)) (lf 3522833)) (node (node (lf 1237139) (lf 8265069165716397735952) (lf 1237139) (lf 1237139)) (node (lf 1026930679425286276) (lf 7600959383852160712768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177957) (lf 13153894420) (lf 16175177957) (lf 16175177957)) (lf 3408207)) (node (node (lf 1581217) (lf 963880277192015900) (lf 1581217) (lf 1581217)) (node (lf 13893198023) (lf 9298276029010826690656) (lf 13893198023) (lf 13893198023)) (node (lf 9298276040563618513076) (lf 16375513176) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3408255))) (node (node (node (lf 1204363) (lf 1116991674574110772) (lf 1204363) (lf 1204363)) (node (lf 33538661834773) (lf 1117010363385823272) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810525) (lf 990899676537126980) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 79174300680324) (lf 810727101253877776) (lf 79174300680324) (lf 79174300680324)) (node (lf 138001260044443) (lf 9298059832039456702516) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 91268860657676) (lf 16443547845) (lf 16443547845)) (lf 3309863)) (node (node (lf 12349341832) (lf 105557411561500) (lf 12349341832) (lf 12349341832)) (node (lf 8486430125394151096454) (lf 9298122889031309770816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 120957419880486) (lf 16040911055) (lf 16040911055)) (lf 3473755)) (node (node (lf 127005875298439) (lf 1080987063388209180) (lf 127005875298439) (lf 127005875298439)) (node (lf 131956429406408) (lf 1004410478438940684) (lf 131956429406408) (lf 131956429406408)) (node (lf 2039929) (lf 891820483057057852) (lf 2039929) (lf 2039929)) (lf 1116999919636250640))) (node (node (node (lf 4764803079) (lf 1080966176089964602) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 8855247898978539700270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553499295962) (lf 120952655151192) (lf 138553499295962) (lf 138553499295962)) (lf 8657969249)) (node (node (lf 1187857) (lf 7084360451406527102992) (lf 1187857) (lf 1187857)) (node (lf 11658900736126696767540) (lf 7379562420672666271798) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8121098313) (lf 828739303156154380) (lf 8121098313) (lf 8121098313)) (lf 3473719)) (node (node (lf 85835946946058649289785356) (lf 837768490630152220) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13490512009) (lf 9298122893429356281928) (lf 13490512009) (lf 13490512009)) (node (lf 7718199347) (lf 111063023042616) (lf 7718199347) (lf 7718199347)) (lf 3211625)) (node (node (lf 12550758539) (lf 1135002771930857512) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 101161445556244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 1062970465587003452) (lf 8389615707) (lf 8389615707)) (lf 131952334995484))) (node (node (node (lf 22541129293829) (lf 1135017070347386952) (lf 22541129293829) (lf 22541129293829)) (node (lf 35737953558581) (lf 8855446057362144362542) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 93467615510536) (lf 17248821469) (lf 17248821469)) (lf 3195139)) (node (node (lf 5570453523) (lf 7379562399781945344016) (lf 5570453523) (lf 5570453523)) (node (lf 12953526433) (lf 7379562422871689527354) (lf 12953526433) (lf 12953526433)) (node (lf 15906726091) (lf 8707754992490189996044) (lf 15906726091) (lf 15906726091)) (lf 3227973)) (node (node (lf 1269903) (lf 864793387331960860) (lf 1269903) (lf 1269903)) (node (lf 7315628107) (lf 9298239990318203011150) (lf 7315628107) (lf 7315628107)) (node (lf 13724936101522781798452) (lf 13154058308) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3277173)) (node (node (lf 11745452199) (lf 1116992771199516712) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164807) (lf 778300) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 8707854103567829532742) (lf 68727329366109) (lf 68727329366109)) (lf 123156241842216)))) (node (node (node (node (lf 155659) (lf 1008913530592428078) (lf 155659) (lf 155659)) (node (lf 102816485367955) (lf 1080973869248479272) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733439179) (lf 15839256684) (lf 121510733439179) (lf 121510733439179)) (lf 1139548161054703836)) (node (node (lf 13624254603) (lf 1135043458626453624) (lf 13624254603) (lf 13624254603)) (node (lf 1116998273120780468) (lf 7896071253637961613364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 12282159251) (lf 9150548910053085855760) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 8855337980866691924032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 15838576660) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 319523) (lf 1117002666804314140) (lf 319523) (lf 319523)) (node (lf 13893165199) (lf 12818907144) (lf 13893165199) (lf 13893165199)) (node (lf 7986896951) (lf 6567806593440074252326) (lf 7986896951) (lf 7986896951)) (lf 3539327))) (node (node (node (lf 1089541) (lf 864791194952532022) (lf 1089541) (lf 1089541)) (node (lf 64325524332597) (lf 1117012562409111592) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369947) (lf 108858027212870) (lf 8389369947) (lf 8389369947)) (lf 2023615)) (node (node (lf 3154255887) (lf 900799095143464976) (lf 3154255887) (lf 3154255887)) (node (lf 1126004372998013082) (lf 9298086853637220974644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843815) (lf 107761535320076) (lf 843815) (lf 843815)) (lf 3244331)) (node (node (lf 6107389979) (lf 119852807553052) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 8855446067257749012544) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 111062083518506) (lf 1974385) (lf 1974385)) (lf 3375457)) (node (node (lf 1035927981061849222) (lf 1135039055815114780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429357200) (lf 1004413776973873164) (lf 131956429357200) (lf 131956429357200)) (node (lf 66528305946681) (lf 990899676335603772) (lf 66528305946681) (lf 66528305946681)) (lf 98966985670684))) (node (node (node (lf 9597689991) (lf 981891934036115520) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957911) (lf 9150404811357684154414) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 76974940848136) (lf 778319) (lf 778319)) (lf 17249050865)) (node (node (lf 1224996691971768328) (lf 8855247882485865283600) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516143) (lf 9298023804341949300790) (lf 516143) (lf 516143)) (node (lf 13282196226605658701896) (lf 909804095509331980) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3522875)) (node (node (lf 270351) (lf 963869282075574300) (lf 270351) (lf 270351)) (node (lf 6107553867) (lf 9298140907827865796680) (lf 6107553867) (lf 6107553867)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515)) (lf 3178861)) (node (node (lf 129204361715851) (lf 900818886352863272) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482309) (lf 115455096930324) (lf 16443482309) (lf 16443482309)) (node (lf 8255135803) (lf 8707755023276515573828) (lf 8255135803) (lf 8255135803)) (lf 138551552344092))) (node (node (node (lf 9740205152082650513412) (lf 1117005970372755534) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023607) (lf 9298276001523035996206) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 107761266884616) (lf 876645) (lf 876645)) (lf 3326211)) (node (node (lf 14161240211) (lf 8265006115321614434320) (lf 14161240211) (lf 14161240211)) (node (lf 581699) (lf 8855301948771138011194) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 8707773006888699510796) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 1564823) (lf 1080966172666970140) (lf 1564823) (lf 1564823)) (node (lf 6241689613) (lf 8855446079352376918102) (lf 6241689613) (lf 6241689613)) (node (lf 16980549875) (lf 111063962566726) (lf 16980549875) (lf 16980549875)) (lf 3424633)) (node (node (lf 16040452263) (lf 1008908577555300392) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 14966882372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 9003074068540780544074) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 136347495235619)))) (node (node (node (node (lf 1138821) (lf 1135002774548742190) (lf 1138821) (lf 1138821)) (node (lf 8929061901273753084066) (lf 981897974504865832) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733373595) (lf 16375513183) (lf 121510733373595) (lf 121510733373595)) (lf 1007727)) (node (node (lf 13624369291) (lf 864770297587531792) (lf 13624369291) (lf 13624369291)) (node (lf 32439015923739) (lf 9150449850652492824628) (lf 32439015923739) (lf 32439015923739)) (node (lf 893029) (lf 8707773004689676255240) (lf 893029) (lf 893029)) (lf 3359007)) (node (node (lf 14429905047) (lf 9150566924451595370512) (lf 14429905047) (lf 14429905047)) (node (lf 118211393167559) (lf 8043708263219759530048) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 97867675353126) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 1400995) (lf 1008923970718318620) (lf 1400995) (lf 1400995)) (node (lf 16174932169) (lf 945830694914506760) (lf 16174932169) (lf 16174932169)) (node (lf 16712130775) (lf 891803990382575654) (lf 16712130775) (lf 16712130775)) (lf 819744752043212816))) (node (node (node (lf 1409392645) (lf 1080963977066709046) (lf 1409392645) (lf 1409392645)) (node (lf 12349513906) (lf 1135030259721961512) (lf 12349513906) (lf 12349513906)) (node (lf 6510321693) (lf 990902975072010314) (lf 6510321693) (lf 6510321693)) (lf 2105473)) (node (node (lf 11745239183) (lf 1008885487810969616) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311931) (lf 9150566944242804670516) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 9395961868) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 14698111115) (lf 138546786926620) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964745) (lf 9298239982621621616704) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974511) (lf 11945869362) (lf 1974511) (lf 1974511)) (lf 3490145)) (node (node (lf 3825541129) (lf 837765192095219752) (lf 3825541129) (lf 3825541129)) (node (lf 12470404365078690807826) (lf 1062954524816015372) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554745) (lf 108857557303356) (lf 136905775554745) (lf 136905775554745)) (lf 105564055535644))) (node (node (node (lf 11208351879) (lf 1080971125838446656) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 9150449847353957941294) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 7453115184498247565320) (lf 1827023) (lf 1827023)) (lf 17249018081)) (node (node (lf 9731940489) (lf 7896026197850478526480) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 9298086854736732602422) (lf 1564847) (lf 1564847)) (node (lf 13282196226605524254760) (lf 7453367388276404027404) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3408193)) (node (node (lf 778255) (lf 1116991671687872540) (lf 778255) (lf 778255)) (node (lf 120410416439435) (lf 9150666034429723279432) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 13556596796) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 1941645) (lf 1080962874132037672) (lf 1941645) (lf 1941645)) (node (lf 16376283332) (lf 12819152934) (lf 16376283332) (lf 16376283332)) (node (lf 16980598971) (lf 8707773037675025088580) (lf 16980598971) (lf 16980598971)) (lf 102265520603176))) (node (node (node (lf 13490004103) (lf 1117010368419266646) (lf 13490004103) (lf 13490004103)) (node (lf 66524279119913) (lf 8855256909476329340980) (lf 66524279119913) (lf 66524279119913)) (node (lf 106994141370981130044981282) (lf 9127526408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 1243008891726479364) (lf 7600959357463881646096) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1630403) (lf 8855337977568157040698) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 1062926485121859596) (lf 68727060930667) (lf 68727060930667)) (lf 3342663)) (node (node (lf 1318945) (lf 927847081589604380) (lf 1318945) (lf 1318945)) (node (lf 1495245658788495372) (lf 9298276023513268551766) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16980582645) (lf 13556711498) (lf 16980582645) (lf 16980582645)) (lf 3219847)) (node (node (lf 1433745) (lf 900825483422728232) (lf 1433745) (lf 1433745)) (node (lf 66526963769431) (lf 13557555274) (lf 66526963769431) (lf 66526963769431)) (lf 114852675792886373586534460) (lf 138546786926627)))) (node (node (node (node (lf 1138823) (lf 900827139937992756) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 1135020364117164072) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 891820484734795844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105583)) (node (node (lf 15944059559947) (lf 1080943082922541072) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124557991190806554) (lf 8043681235024925491252) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315693637) (lf 882782497342128140) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 10738647176) (lf 95660598951964) (lf 10738647176) (lf 10738647176)) (node (lf 127008023109831) (lf 8043744292016778559552) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 108862791794726) (lf 16175194319) (lf 16175194319)) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 1008926169741606940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932113) (lf 12818939916) (lf 16174932113) (lf 16174932113)) (node (lf 16577781975) (lf 1098979471933276216) (lf 16577781975) (lf 16577781975)) (lf 963877532305375248))) (node (node (node (lf 13221568645) (lf 878307492936286266) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 6862999539014284247086) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 1062972121162809418) (lf 15101305051) (lf 15101305051)) (lf 8658067521)) (node (node (lf 11745222791) (lf 7084333429808762830864) (lf 11745222791) (lf 11745222791)) (node (lf 35738221977629) (lf 9150666023434607001652) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121098343) (lf 747674507984289804) (lf 8121098343) (lf 8121098343)) (lf 3309875)) (node (node (lf 33537050976269) (lf 1008901980485435420) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899512329) (lf 8265069196502723313736) (lf 4899512329) (lf 4899512329)) (node (lf 2105585) (lf 134152364916786) (lf 2105585) (lf 2105585)) (lf 3195235)) (node (node (lf 10994736881380117200906) (lf 981880382318559272) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309215443) (lf 778260) (lf 16309215443) (lf 16309215443)) (node (lf 136905708437688) (lf 1098989367538040892) (lf 136905708437688) (lf 136905708437688)) (lf 117660831105052))) (node (node (node (lf 13356032135) (lf 963880284506996808) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 9150485876150976970798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600517664) (lf 9126969352) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17248821441)) (node (node (lf 1319057) (lf 7084387473004291375120) (lf 1319057) (lf 1319057)) (node (lf 11806492703664705601592) (lf 9150593966940080570422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960491) (lf 8707745985290935238668) (lf 7449960491) (lf 7449960491)) (lf 3522881)) (node (node (lf 1319055) (lf 1008906378532012060) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 8855401038958056620110) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867061) (lf 15838576700) (lf 68727597867061) (lf 68727597867061)) (lf 3482023)) (node (node (lf 61026049810447) (lf 900819985864507432) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106587159) (lf 14966734898) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250171) (lf 1062957271447437380) (lf 16846250171) (lf 16846250171)) (lf 107215269134376))) (node (node (node (lf 900799099506311300) (lf 1080987068958376032) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136901614297269) (lf 7379535397975390371892) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 882780298319200264) (lf 1876163) (lf 1876163)) (lf 3408145)) (node (node (lf 1243022086335799300) (lf 8855337954478412857360) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 11953940559313576148996) (lf 9150593969139103825978) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091627) (lf 11408850964) (lf 139104396091627) (lf 139104396091627)) (lf 3440973)) (node (node (lf 4362346513) (lf 1080969471201902620) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 14093582418) (lf 16712114357) (lf 16712114357)) (lf 3506557)) (node (node (lf 1974417) (lf 1008911876090232872) (lf 1974417) (lf 1974417)) (node (lf 1549291054346977352) (lf 14093639762) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 141304224719085) (lf 819750800632234030))))) (node (node (node (node (node (lf 286725) (lf 963877534318641198) (lf 286725) (lf 286725)) (node (lf 92487031319405306755432466) (lf 963880277192015912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104575551798932480008470554) (lf 14765514844) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1153060609606975724)) (node (node (lf 9597722763) (lf 1117024662070427760) (lf 9597722763) (lf 9597722763)) (node (lf 136902151184565) (lf 9297996781644673400884) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990891) (lf 1098953083654209544) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 1237127) (lf 8043744265628499492880) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 7896107289032050409536) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 13288128532) (lf 16980517101) (lf 16980517101)) (lf 3457359)) (node (node (lf 1843361) (lf 981894675969933340) (lf 1843361) (lf 1843361)) (node (lf 16040714443) (lf 9298276037806919712880) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 129757136912476) (lf 2023543) (lf 2023543)) (lf 3441023))) (node (node (node (lf 1335435) (lf 1116999922052169780) (lf 1335435) (lf 1335435)) (node (lf 64325524299827) (lf 1135024762163740712) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510321755) (lf 1062957271447494724) (lf 6510321755) (lf 6510321755)) (lf 2056415)) (node (node (lf 1171471) (lf 819734300642836496) (lf 1171471) (lf 1171471)) (node (lf 855786745484361882) (lf 8265069185507607035956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 134156258156740) (lf 97865930522636) (lf 134156258156740) (lf 134156258156740)) (lf 3326247)) (node (node (lf 1269787) (lf 109955994943516) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 8855419045659984740416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 129753513033766) (lf 16040911023) (lf 16040911023)) (lf 3490139)) (node (node (lf 819750800901554310) (lf 1117015860944044060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123159128375440) (lf 891789698409218060) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147481) (lf 909834881834975292) (lf 8121147481) (lf 8121147481)) (lf 10939072540))) (node (node (node (lf 4764852231) (lf 900827140743299136) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855638) (lf 9150395804158429397038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 129749620613208) (lf 794719) (lf 794719)) (lf 8657969217)) (node (node (lf 1224988445433233416) (lf 7896017190651223769104) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 532543) (lf 8265006136212335362102) (lf 532543) (lf 532543)) (node (lf 8121098281) (lf 9002839847275296391180) (lf 8121098281) (lf 8121098281)) (lf 3506487)) (node (node (lf 85837127537679366701088780) (lf 864790088797028380) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490495625) (lf 8265123239698251857992) (lf 13490495625) (lf 13490495625)) (node (lf 16577896691) (lf 115461069619256) (lf 16577896691) (lf 16577896691)) (lf 3260777)) (node (node (lf 15772115115) (lf 819754091852234792) (lf 15772115115) (lf 15772115115)) (node (lf 14832787653) (lf 107758515421204) (lf 14832787653) (lf 14832787653)) (node (lf 8389615675) (lf 7453376426261984362564) (lf 8389615675) (lf 8389615675)) (lf 131954482479132))) (node (node (node (lf 40133315338245) (lf 963883583041880142) (lf 40133315338245) (lf 40133315338245)) (node (lf 31339772813353) (lf 9150593962542034059310) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304993) (lf 97865662087176) (lf 15101304993) (lf 15101304993)) (lf 3219847)) (node (node (lf 12013723795) (lf 7600923328666862616592) (lf 12013723795) (lf 12013723795)) (node (lf 17248559289) (lf 7600923351756606799930) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 7748542315054057996300) (lf 15906726059) (lf 15906726059)) (lf 3260741)) (node (node (lf 1564827) (lf 900822184887795740) (lf 1564827) (lf 1564827)) (node (lf 6241738765) (lf 9298276019115222040654) (lf 6241738765) (lf 6241738765)) (node (lf 13724936103172250566708) (lf 120959433146436) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3309941)) (node (node (lf 11745452175) (lf 1135007169977434152) (lf 11745452175) (lf 11745452175)) (node (lf 118211661586583) (lf 1826876) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 8707809069770579001418) (lf 68727329366077) (lf 68727329366077)) (lf 123151745310760)))) (node (node (node (node (lf 286739) (lf 1080959579020197934) (lf 286739) (lf 286739)) (node (lf 133603213615283) (lf 1117002666804314152) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139091) (lf 15838576735) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609204256988)) (node (node (lf 11476787339) (lf 79167521783824) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 8043645206227906461748) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 7748524298456525225992) (lf 1990819) (lf 1990819)) (lf 3473693)) (node (node (lf 14429642899) (lf 9298122862643030704144) (lf 14429642899) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 16375513108) (lf 7584211051) (lf 7584211051)) (lf 3195219)) (node (node (lf 352291) (lf 1135017065582231580) (lf 352291) (lf 352291)) (node (lf 16040714383) (lf 882780300131205128) (lf 16040714383) (lf 16040714383)) (node (lf 7986667575) (lf 765703200144965670) (lf 7986667575) (lf 7986667575)) (lf 89619861569552))) (node (node (node (lf 872488965) (lf 878307492667850806) (lf 872488965) (lf 872488965)) (node (lf 64325255864341) (lf 1135026961187029032) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241869853) (lf 990900776048754758) (lf 6241869853) (lf 6241869853)) (lf 1958111)) (node (node (lf 5301739535) (lf 927820693310341136) (lf 5301739535) (lf 5301739535)) (node (lf 9224227823600260169882) (lf 8265105214304626065460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 108861046964236) (lf 6912794663) (lf 6912794663)) (lf 3309867)) (node (node (lf 12550627475) (lf 123151745089564) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 9150593972437638709312) (lf 4899528773) (lf 4899528773)) (node (lf 8657969261) (lf 120957688315946) (lf 8657969261) (lf 8657969261)) (lf 3408225)) (node (node (lf 8486322024707295297670) (lf 1135043453861691420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 945832893937762316) (lf 1728595) (lf 1728595)) (node (lf 8658034777) (lf 1062957271447273532) (lf 8658034777) (lf 8658034777)) (lf 107214463729692))) (node (node (node (lf 10134560903) (lf 1008911880586788928) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669491) (lf 7600896323561772761134) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 630578718649188360) (lf 1843423) (lf 1843423)) (lf 17249050849)) (node (node (lf 9731956873) (lf 9150395787665754980368) (lf 9731956873) (lf 9731956873)) (node (lf 1581247) (lf 9150485880549023481910) (lf 1581247) (lf 1581247)) (node (lf 13282160192310947151912) (lf 945832893065166860) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3326269)) (node (node (lf 221207) (lf 981883680853491740) (lf 221207) (lf 221207)) (node (lf 6107521035) (lf 8855446071655795523656) (lf 6107521035) (lf 6107521035)) (node (lf 16577880275) (lf 134152767569976) (lf 16577880275) (lf 16577880275)) (lf 3244397)) (node (node (lf 8633913991695749628042) (lf 963869282075574312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184259268) (lf 6376062996) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980599027) (lf 7748542345840383574084) (lf 16980599027) (lf 16980599027)) (lf 95668450738216))) (node (node (node (lf 9740205152083120300038) (lf 981902379597906006) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 66524279136297) (lf 6863008549512073887796) (lf 66524279136297) (lf 66524279136297)) (node (lf 942181) (lf 108860778528776) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 14161436819) (lf 8855301925681393827856) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 9002920912068589207564) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 1826967) (lf 1116994970222805020) (lf 1826967) (lf 1826967)) (node (lf 7315431437) (lf 9298167937122211463254) (lf 7315431437) (lf 7315431437)) (node (lf 139104664576181) (lf 13288276038) (lf 139104664576181) (lf 139104664576181)) (lf 3449251)) (node (node (lf 96218744414351) (lf 1080966172666970152) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 13289119814) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 1062970465587003480) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 136350381572136)))) (node (node (node (node (lf 1204357) (lf 819754099167117364) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 1008919572671741992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139035) (lf 16376389748) (lf 138003542139035) (lf 138003542139035)) (lf 115457138689183988937637950)) (node (node (lf 13624500363) (lf 900799095143366672) (lf 13624500363) (lf 13624500363)) (node (lf 67623924949035) (lf 9298023803242437673012) (lf 67623924949035) (lf 67623924949035)) (node (lf 958565) (lf 1062924286098604040) (lf 958565) (lf 958565)) (lf 3408159)) (node (node (lf 12416376969) (lf 9150593946049359642640) (lf 12416376969) (lf 12416376969)) (node (lf 127007486189767) (lf 8855365002464456196160) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 101166210285606) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 1466531) (lf 1080981565829988380) (lf 1466531) (lf 1466531)) (node (lf 13893181585) (lf 74773166751752) (lf 13893181585) (lf 13893181585)) (node (lf 16712130743) (lf 7453376409769309945894) (lf 16712130743) (lf 16712130743)) (lf 837759150552727568))) (node (node (node (lf 4630618117) (lf 1116992774085738550) (lf 4630618117) (lf 4630618117)) (node (lf 134152768102578) (lf 1117024657037197352) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057693) (lf 1062960569982206015) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577)) (node (node (lf 13892722831) (lf 1080943082922639376) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504349) (lf 8855446060660679245876) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 120955675049996) (lf 16577781927) (lf 16577781927)) (lf 3506479)) (node (node (lf 14698373275) (lf 810743593928343580) (lf 14698373275) (lf 14698373275)) (node (lf 4899528713) (lf 9298276011418640646208) (lf 4899528713) (lf 4899528713)) (node (lf 17248952557) (lf 107764085456946) (lf 17248952557) (lf 17248952557)) (lf 3514795)) (node (node (lf 1400875) (lf 864786790262095912) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 1062926485121916940) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283577) (lf 945866977925742652) (lf 141303956283577) (lf 141303956283577)) (lf 107215269134364))) (node (node (node (lf 13355835527) (lf 1116998271643877440) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 9298023799943902789678) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 8117197971152999383048) (lf 1843297) (lf 1843297)) (lf 17249018049)) (node (node (lf 1187981) (lf 8043600150440423374864) (lf 1187981) (lf 1187981)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7748515293456293724172) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 86441664369572614215221262) (lf 1135006070465789980) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 9298239987019668127816) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 14093533244) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 15839084684) (lf 1116991671687872552) (lf 15839084684) (lf 15839084684)) (node (lf 16376365252) (lf 14966636582) (lf 16376365252) (lf 16376365252)) (node (lf 16846315739) (lf 9002920942854914785348) (lf 16846315739) (lf 16846315739)) (lf 105557411561507))) (node (node (node (lf 9731907717) (lf 1135024766928781398) (lf 9731907717) (lf 9731907717)) (node (lf 66524816023593) (lf 9150404814656219037748) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 120955406614536) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 1243022086335799314) (lf 7896107262643771342864) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1663171) (lf 9150485882748046737466) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 8707854071681992327180) (lf 7584194661) (lf 7584194661)) (lf 3260747)) (node (node (lf 2214830097) (lf 963875879145439260) (lf 2214830097) (lf 2214830097)) (node (lf 1495254454881517580) (lf 9150593986731289870426) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 139104933028021) (lf 120959835799626) (lf 139104933028021) (lf 139104933028021)) (lf 3375485)) (node (node (lf 1974447) (lf 927847081589604392) (lf 1974447) (lf 1974447)) (node (lf 66526426882121) (lf 13556768842) (lf 66526426882121) (lf 66526426882121)) (lf 139105067245805) (lf 138549404860456)))) (node (node (node (node (lf 1204359) (lf 963877534721294388) (lf 1204359) (lf 1204359)) (node (lf 33538930286643) (lf 981902372551442472) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 909834883244310596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105567)) (node (node (lf 1946296333) (lf 1116971880478375952) (lf 1946296333) (lf 1946296333)) (node (lf 102816351084699) (lf 8265042163909842763828) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 909804095509004300) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 12349341846) (lf 98959536488476) (lf 12349341846) (lf 12349341846)) (node (lf 118211393151111) (lf 8265105220901695832128) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 111061815083046) (lf 16175194287) (lf 16175194287)) (lf 3342681)) (node (node (lf 88859811120682653817520134) (lf 1080983764853276700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079625) (lf 9396019212) (lf 16175079625) (lf 16175079625)) (node (lf 16577781943) (lf 7305793459875714990136) (lf 16577781943) (lf 16577781943)) (lf 1008895936393117712))) (node (node (node (lf 13221601413) (lf 963877535123947578) (lf 13221601413) (lf 13221601413)) (node (lf 31339772796951) (lf 7084360467899201519662) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218715) (lf 115455096979538) (lf 139103322218715) (lf 139103322218715)) (lf 8658034801)) (node (node (lf 13892706439) (lf 8043564121643404345360) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311925) (lf 9298239976024551850036) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584145449) (lf 7305658327697637818380) (lf 7584145449) (lf 7584145449)) (lf 3326259)) (node (node (lf 51129237020685) (lf 1080959575597105180) (lf 51129237020685) (lf 51129237020685)) (node (lf 5973286921) (lf 9150512912042392404040) (lf 5973286921) (lf 5973286921)) (node (lf 1990771) (lf 12348522552) (lf 1990771) (lf 1990771)) (lf 3228003)) (node (node (lf 12550791339) (lf 1008901980485435432) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 1826836) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477880) (lf 120952453791804) (lf 140754200477880) (lf 140754200477880)) (lf 119859854393372))) (node (node (node (lf 7305658333200028598407) (lf 1008916280780783688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651826838) (lf 9298059828740921819182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 74770817384456) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 9482761497348356702400)) (node (node (lf 1204243) (lf 8043618164838932889616) (lf 1204243) (lf 1204243)) (node (lf 96718788228421268288241696) (lf 9150666024534118629430) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 9002893890470824935436) (lf 7181262891) (lf 7181262891)) (lf 3547567)) (node (node (lf 1564833) (lf 1080963973643681820) (lf 1564833) (lf 1564833)) (node (lf 6241738821) (lf 9298122896727891165262) (lf 6241738821) (lf 6241738821)) (node (lf 13724936103172250681444) (lf 16375513148) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506545)) (node (node (lf 11142328850567594852390) (lf 981884780365135912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 12819300408) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846119099) (lf 8707854102468317904964) (lf 16846119099) (lf 16846119099)) (lf 109964249595944))) (node (node (node (lf 1138699) (lf 1117015863829921888) (lf 1138699) (lf 1138699)) (node (lf 12953526455) (lf 7896044232040197341236) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 891787497708158984) (lf 1876131) (lf 1876131)) (lf 3440913)) (node (node (lf 1237015) (lf 9150485859658302554128) (lf 1237015) (lf 1237015)) (node (lf 15369576645) (lf 9298167921729048674362) (lf 15369576645) (lf 15369576645)) (node (lf 16175177963) (lf 11945787412) (lf 16175177963) (lf 16175177963)) (lf 3490125)) (node (node (lf 6509830161) (lf 1116998268757737500) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 9298276025712291807322) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980549861) (lf 129756465823826) (lf 16980549861) (lf 16980549861)) (lf 3539325)) (node (node (lf 131954281660560) (lf 1080969471201902632) (lf 131954281660560) (lf 131954281660560)) (node (lf 1549304248956297302) (lf 14966997074) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 141304224719069) (lf 837765199141748782))))))
set_option maxRecDepth 524288 in
private def p26664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1617983049c4f1144713467185a219c20f8c2d503e10e4622a83908837114420d435985ee0d621abc2f706ad096e169825a84bf0b4c12f426185a60982157c2d1055d0aa616882a8854f0b4415341ad832606b20d4c193035106be0c981ae8427065c1094217832e085a1e2c2f90789069e0c981a6864f0bd419343f188a60fc21f7c45307dd0fb622983ec84b30b4c12c425d85a6097210dc197043508560cb82148433065c10c41cf832a073a194c2f506510c9617a832486430bd4190432385ea0c8a1adc2f706b50d7617b835c87d3114c1f443eb88a60faa234c44f08d1108e2288422883f114420f441d88a21072210c4510841121617a84849d130a0c74446ed88a61bb2708c1971c211d36169874c9d47015471a4ea18d2a0d2274fc109023906ae25c81aa9d3b00e417e46ad8d5a0bf274dc0e31d013a6624185848d871dbc3614e97837e0a9a74ac56305fa1ba43b34e9381c23a02748c6890ecd3a3e27e850309213a3609a86a89d17014402e8348890b017425c8328817b02f405c802a85fb0bac17e4023890a008c71a4e8985a6165c084825c88bf111c324845e9d0f110c2344dfd826637f273dc10b1cf53a160bc82b302520522059c135016605ca349c6df0d253a0e2ea82a888c7111c2314c618a3614642484c5f85a6042412c4c4f8e621db63b7876c9897313c62f81410286312a62fcc61027a315a627cc5f189e04fc6424cef86c20dbc6774e8185d600e407c86ad05f939fe17c82f307a939f632685070c0d39ee229859d06360fba73cc187023d39de1a48385065139d617b84ef092139ce22781870c9e11a2155c2d1055539c60c384688d631b443584e6f9cd639b20e5c21b0056072c09982ac9cdb01440d64e6b896e12cc3194e69837e0aa2733c5d50555385e3268e1685d319441744e65895601142688e6380da39863a486778e5619da359c2cf030a0ba2331c6630d65397e05681e2855b0b441564e5d85a217541564dc98c6e15742f74cf78a4e148c2484ced87b61002675c34907160ca266ec33d066e372266dcceb19ba336c1b08cf699bb33ac676835f19b933b61b28ceb99da33ac1b58cd49cb7188c30c85be9cb318e42f74e5782160fb272ac36706c6377a729c15902c60472565c2d10a921534154476b8a960f42374c72b0dd11cfe0ac816302451a2639586888d5b1bac345c6d10d151a8e24084830bc11a5625c8aca8d030b3c32e818b05d119ae328860a8b1b05fc32284470a2a0b34056828f0e5a1ccc3c1875d0d2a1acc3c086810eb639440f180c9019614c40db84ad0086020401784db092a06f435786ad0e561dac335873f0d46004423a819f020216340ab8617024e170c1564e518a2a0b3405681e09c9f18e42e284f9085a17c4726c5310ef21dec3ac4e4b8c7a0b7a724c4470c8a118235dc1f1012203041ad4085810a06ea092c7730d750486090815b0249391e07783c4848f0b2c1234e1f858e387a0d5c19300ba07b40d54e4584962b2a721c08d06b139063c186b29c7f111c23081471c7b1cbc71dc77b0d1938e608581229c6f17442e784909c6b064c0d54e33811a0d6a565c193159538c616782e89c5f05440644e2d8256102a715c5150336078a714c08d06b9389e2eb83c1083d389622381811c3e1184711c6db0e6b1cdc39a4e21859609ac70fc18105c53876084818504fe048a70dc5cd025a0a6270cc2d10bba385e28c86329c2b114416885df0c65384e2ba86089c23155c07782169c1f12bc02583108ceb1dd433a4e0d807634b22e0c5d50c6516f62e0861b0b791d3e1bb86e08dcb1b943b5874e9a5b034c0524cfd8bce15923a6c5a1022a0972388c0db00f91bce2aa85df04311bbe07180fa8ddb168408a83ec8d570bc42a080e307711a1e3aa86868d2f055c391877b0d2d0c1601f83048d53174c20f46a785ee13bc04b835a8ce317741544009801238340ea80311a19183e22a85290721183630686190c1d19be33786a68ccf1cac37946638f061d5a1bbc6630dd9019e0ea8d82801319c41798e0d015a019c05780c5006200b4052808b06ee33f46878003094a1aac182866706821bbc0048d0686ef383401680c5014a022c04684d9003a125433882f306ee02b403380af006233f467d80030d521aac68186630cce179c38c874d0dde13ec004852d1a0e0d0425c8327075a0f6422b83fd1a15136626d84d91a59001e3b986a88007001c00184db037519a6334871080130024000874589560c3a350c4d10d3f199c3a24671806600c468244dd85e60c12236c6670ddd0dde0628031005a0ddc70680a5011633f21bbc0ad00ce0194019802f000e000c00084ad033a1a7c35086630cce1d0c35581bb08da136c26e84df099e134431f85310eb219c437d83769c1b00bc0188c9a9c171dcc34f4e09895a1342703c0cd1c0b1ccc701c75d0d0138060878113005537fe0838105005537ee05680ca959701740d642e1858e0b824f2cacb04e6099413889e4959737ec5658267140137ee134827513b5187e30f861d05ea0bdc1c84df986de369a111cdf91bf6088c6af4dfd8c4218640e282ac9bf337e4116821f1a79088e1118d349bf734fc6fccd4f044e34ca6fbc05500b205ca6facdf51bee00bc64d4df798ba37d60188035189937ce6f98cf506da37ba6f9c36f06d633ca6f8c18105bd) (ReplayFast.packedGroup 6 0xaac2a8c5510c6529de28b81e0919f1b6c39a8462904f17741564825919e255472a88250a7a14ec1cc8aab1d6a05dc04f80af0192380c36c867b0e06145c1c0834d156a07ec54a8ee91582174c21f860a904b39544678955013e05dc55e8a77084a10e42178ac1156a193c2e9860b0c1213cc250856d150a291c79a8a950c8e0b54279864f089e209c41281d30a02275c2488e971cd6149c05381f0950b3cc43238ebb152929de55e8e55119e255404f8a8503e62a54323817713ae3a5470186d905c6098c1358a77030e3b06084811e9d2b05dc7608e951ded3a5e732851315560e4c2648aa2950b395474b8ac10c9e2af44678955013e05dc52380ad019219f471d8f37152a191c7978f31150a13cc2ea84430c153cde74b8ac11caa3cd60c58f338c9e1dea74bcabd119e255404f81770c7213e47988a4703e62a541608e971dd13cc605685151cc93cbe09482b302953ba61608ee89cab233c4aa809f02ee2ae421a8e55157a07ec54a864908c21ccc0fb8f2e9cab10d404f81770c8a3a94703872f0e66018471d8e031c5e03240568a471caa2a54793878705662b041318a85037e1cfc72e4e5582ee027c21a8ea50e66380c06480ad1ca93cbe5238e031e593c2615d8f089e5b02b40644f2b886e18ec2304f298e66380c3968e41015a14543b981b301953c9e1608ef49e4b171c14d4f238c7a3c861708f1f8be23c763b286d48e831c243a04f1b830239da762cec50a613c661dd8e569d5719147558ea49dff191c77f4f1782a23c0a78ac5cd069a102a789c1c309e13c4605883829deb05e477a4f0f8bbe108a786c73302a2380c06440a38a0a1242050c0a3014200aa785c58f02060f8a784c129086e05ec3978e3b013e052a783c10904b93b262898ec89e0b02b4781c2e11da20322780c5151dfd3a5e77f86d50c2a3a5a77fced71dfb1d842984edf89f218e421c812b0b8a0d342f88edf08153bee2f886938d261dfa347c14b0d1e032277cc56d0c093bde0348aa29deb10dc73b4ef3825a102a765cecb02393bc60ae816b02393bbe084825e9ddb014471a4eeb9d561182717ce2f02953ba631e82e09dcf144c1c04ee589720c9a771c12b08623b862e2840a9dbf1b443be4ecd82f63b3238fc68b0e3d3b7609b85df08413b6e31583ee9db305ec2304ed782f23b5632382e09da717c430a85309da31a0c36d4ecf8c920b82766cea51c7a052a73bc6491ced3b2e084828c9d9302bc1c04ec7829638f42304e9587263a5406447618dba1d820c4c1890ef53b1675e84629d8739a403e4ec1813e033275fc4611d7b1cd43af4ebb831611a275cc7030cf53ade0fe84c915793ad60fb8a469d67145c0f14eb182960334347ce030d1d3abe33486e69d5b17142044eab8be23aa63b2872e9d2f1d942f84e95815e2aaa743ce6f05bd39de1708e6f8db61cd42304e69809a013c0b94e079c0e3a92732c0c90a62397e34287609cab07cc5234e4b893e3a5271fc31507dd38b62e2875c9c4b02bc0654e21822a168437683bd04c203bc10c4e178eb614c2366c6cd0e71384e077855704311636168858c8397065c0e54dfb85ee39da6f8c3371cc91e360c98e6e8f1705ec71f46bb85ee1aea3c4c03101f11e1e1638e248f070b4474b477b889e3a1a059c45101651de61b48e548eeb174470b4773859a397a3b7c2d51cd1137e1638e4a810b137c042475d889238b23a2c2ed0e891cde3248e208e57164c2dc43518c96384a171c2c705c5078616681e08373063c0dc41bd831e06f20ddc18f03750bbe17783508e4f05f46fd4461888e1182185c2ed06150c46176831084930b2c124419f831a067a0cec18d0339078e16681e2848b0b2c12242438596090a0efc2cd03bd081e0c882068dbf0b1c6f842df858e0b7a16ec2c705b90b6e16382da876f0bc41db430d85da0c32187c2ed061d0c4e176831287670bc41d943b585e20ed2203c449080d102e224840a870311341c0466d8dbe19b236ec6df0db91b3636f86cc8d731b7c35c46858dbe1a120abc73702ad1a4639b86908dff1cdc37f47098e6e1c22368c7370e4d1a0e39b868280231b4400846cf8da21b3a33cc6d10cf11afe36886be8e271cac389475b8eba1d6a383c75d0e0d1ad63ae86b48e2f1dbc38b47658ef61de2391c77b0e451bee3bd86fa8d971dec365473b8f061cea390c7830e411c0e3c187028d931e0c36446c18f061b023aac7550ec91ca63aa87288e3b1d5438e471b8eea1c6a34dc7730d3519863b986608e1b1dcc38646178f12185a3c2c78d0c2d1e063c286168e831e2c30b473d8f0e185a39dc7810c2d11d63a084748d3b1cf423a469b8e7611d20abc69b02ad1a6634c81568cdb1a740ab40118cda0042332c6650021198633080108d1b05ec22384610e5e1dec346812902921de42e385ef0e5a1e0c364822905310a76164829c85330b2414c429b85920a6a204c44908110f8622583e087c7112c1f1437f889a0dfa1c1c44d07050ee617883b888b7111c22d445d888e1172746c4511d19117e0c0845e9d070b4474146a988a21aa2174c2cf05d139c62278e709cdb064c7364e5788a6395a73ac1951ce9399e1688e669d4f0a143594e4589723912752c17f1c91387e3248e1e9c870bdc7214e478aae391a714c2f71c511bce0cb86f29c370b2470d4e3385ee38ca707c2ed1c1d)) (q (ReplayFast.packedGroup 6 0x134619c84990b6206c42684563807a31747b18563046231aa2b1c6ef0ece00f42a08c75092e158a377c03d18ba00b434486ef18d53ed6633822918b93d8e01e8c7a99fb002c1884c439f720eca377c231027a1bba606c5d30835301e272835a97f7157c27c84cc97eb13bc1ae4bdb846233f409e87670d121bba5ecc24b03592ed62ea8606833f12b40cf47458e8a3ee41da4b9d8496085a543c7150d1603e2537c6230c3616043034a3d812a025c15647718b423d8a3a8c47908ee0e141928713803a0d6a374c1c502660a9a35fc64908c11af61b08bb489cf05e455c43b981ca15141dc42eb8dba1dc2070c2eb17b62fa45ce80e117762f8c1128be917aa0b4416982d509ce2f641488a3d14de066c4e440e181c22eea343c7550ea103865ed80e1047118a63b886dd05c5159632182e281c303842a28bfb1f923ed2070cbe3043a03842738bd9052200e410386bd0d7e1a242b280fb17f6050460344e79f8e139c5fa83611819159638a83b7077210147da836117ea390c1c28c0107b62fba23ac66f0dd50bae16882d31fae2fa45ce8629043a0bac609854d1776086c6218017003e2eec01c80f90d0e1b9c17e832b01ae11d403e8b8c88eb0cec60042eb973a3ed47d48bfb1fae2e74314821d17d215945dd82d105a6086c06f801f05d633f45f142eb8072150417587630ece1d5438686e9076e0bf41ec832b08ea1c4c7da447597aa063426b848108ea0c9c2578bee8acb3ed42b28fdd177515962438fa917f6150410e87130ece2a1c2b247138a821c4a543c5e717c518a67d482d105a6084c10a80df0a9a18a2389c713077210141b08e2917e918a66098bfb17d22eec5f18629150e3ed60ea8c0c8c5318a431081d50c0d2a1e01c82d1059e08c42f38cfd150e2a5c3b382b31f693fae00b80250149310e06f8c429fd3112c1db4cfd8a8233f2732c4f91cc93f9e06a807c9fcb005c0128fcb81ae0292273c2d105aa139c7e54fcf866e3f3a7f1ce61099d3f8625584ce9fbf121c0e74c4381c60b441698fa9043615346214fdd81c2038c5ed8fa917f53f6e1bb8fd98dc20bf27ebc49917d13f56240850a9fa7121c2c24fd185a20b4c16a81a7003e086c24181a89f9f01140364fcd842a084c241801f035d3f2e04581ce9f930dac603c3c9180d3f1e16882d51f8b13bc04b81ce9f871bac33c806c9f83136c34d4fbf802613727dac68901f53a46240835a97ab2f547c88f928f1303841148fb51d221e227dac49704523ed27dec31108e20eda7ddc3b71f7319a43784fb788da19927dac5430ac53ece00e80a49f6312ac1854faf80a60c9a7d6c4a51f5700f41a384dc8ac716a42b14fa985a20b4c7d3c0ef0aae086a7d2c4e50a151e1601e84dc8d731ae43c24fa381f23a442b14fa185662a1a7cfc33b05f925164a38945056a255a7cec33709563e6e02283109f333e541464f979c0a3db27cac6210c5a16e27c9c16d02be04727c8c2d305aa3e3e02881a69f1b14542984f8b857e137a7c4c2c90b8e1cea53ecf8915120ad453e4f8985720afc5724f87856a040c2c7820304ca091c26f86c10da53e163238f0382fa3c0a2a8c5550aa109a62c5820304d209122f8c5c70be13e0e04f817702953e0625283049eff15b42bf8cf69efb139c2854ab581622ad27a2c10b02393cae21485c50c7605ec79582c31e893dee09b85df083d01de32585750b7501ce03b807300553de676882e29eef04a42e382989eeb167c1304f738c7610a42304f718c923db27b7c17f13ad3db60bf84629ed7163c08182489df710e477d46cb8d961e02754cea90be93bee15d8efa9ed3144c2984f67898a28c27b2c4c514752dd65ba8f6507ea2d2c2148b589ecb261421b8b4496eb0fe41f98b6b08522dd27b1c11507e13bae2e28eea9bd716242d94dd399b61de46e9836f1bd503a607680e902e53d866f48cf506c637724d1c433086a109c4d14df387760fa26edcdf31bb53d0e0818f4285370a6c36586d49d9f06047674ef38b9a3bca70bc43909f218e40bd8f2b1c2e3baa4aac1770c72027c4aa4ef78e763bda717c1770d061a447174f5d813e3d727afc0af1ebb05dc7958f5b9c0a03227acc1bf05593d5e081858f02ae1b1c12346998d3203227aac3bb07d93d2e7a5813104253d4e2508584833f010c0cf4f4b9c223d2c10a4f5182f63caa7a7c5c50be13d362198439134d3d2e2aa841e8e0f1c1c3994e1b8406386a7a4c11507dd3d1e08583ee9e8b3aa42f74eeb8c763baa7a1c58f048d19b6336870a9e8304c40b94f3f8d26052a77dc1290b8e3bec0a54e178e66185470b468d886e1a3271fc10b1c7d3cf61dd86ec9e771a7c3714f398bba071c1564a8585a22a120efce4103bd062632781889e6f1c5c3984f2588c238147964eb78e461cba55ec27f0d012ae61708aab82962a8e34886da93af02bc064495589f23cc2412c82503fa2af4412895507422a8c26489d6952b06fc72e4a4782523c924aacab9104a25540c081f91529198e28a8e2b0cc614c24aacabd1572255479b8a950c8a209421a84610f0e1cb472081f5148e275c28a8eb703622a8c0f1839701622aaa79bc1f910493c9615d8f248d33380c34c4f2f8e461c1277bc7570a613aee32e84689d6b186c311860a9d2f073c0eb4e958c9e17543054e558b3218ca560c34d156b145c1c04a858bb2) (ReplayFast.packedGroup 6 0x228415e88d084bb09740a550b587163d1a859c019004e02927d9c0131f653be6312861d1df1368e31b8b309b43368c1978da0a1630adc57750af856e2b92827c6310c5e039c82750ad838a0262855cffd1c260f52854c97b15d60aec59850a78c0608e2852c2b512cd428e25883289dd713e477550a18a9a085a846d08d15262bb415b897ca13f19043218b2c95af16242c58ad6a13b11141e38422a1370ce419f8c7ca1330b0c59b4c839b560cf4641509789620c8284acb3512fa0aec5765093930210ac595497185620af415f8970a0ef153483b50918c4a1874220860a90c7218c42fc85f21220fd442e486390c62202848c3f910bd41ce321864716a933ae67584b106912f5e1f9899890c721d41f9886290bf21c41fb885e960f0fe41fa8b06954715fc5eb414582f20af48398aa30289423e15e82bf135d292615e82b112dd24de49b82c114914236846895305662a0a846c2bd056225b2845c4e906b54226044808702e5421e00980150185421651983f3144940de814903687c319040bd83e0a0db18ac7a384b120d9420e7a39081a1022dc41f98b54a1030fe41fa8b40a0ef41dc1ea507f886a1e2a83ec5830c0d41ee0cd8f6aa0e705e415e82de9e2b09ec83947818906121c2954693889a3c542e6878084bb1a4c6e4425b8882389a088c25d04b6044471a47818e461e027ffc5251ffd0f8623183e10e6141e610782aa87c31db41f0855b1bd541de0cb82f90aae124283ac20b04b90f862c781030c4a18ac38b86c307c141ce1058f06a0e308c46c24d3b845234ea837c32900b60982096c5cd025a10221f0c3e11e860ebc1008558877b0ef472b506da0523d141904e6f830219242198e6f04e23e2a835c17b11293a1e0c082bd1d0d41a61b88cd8a0cf3c54832cf2f15811b2e22486caa0c71904231474d84121d32830c11504c1417e08183e0a0bb187431585b88d970b2c365505b8c8228da82cc159083d415e22183d68ccb19d43324e87886a3a1a82ac6491d0d414e322846288b7191422d5051887e1082827c0eb02e512be2578312a09b045412f504b82f20b0426f50498e461b52823c12b1e7e3d3a346c63b0d1941164ff826d13c535ce02c81ac9a7335cc68382291a71410e70982609af335a465c83631af140ae8158d791ad20d7c6c3504180ba38d281ec05920793ed67da8c7aa05f28c481789fea07f33ec1148d14a07b09440d6503b99ba40ec636832d18dd40ee19a833b1ac140e61b48380a06f045c1f75035830240ba66eccdd18e940ce0188c6ca0630c241f1502f8c92233c36f502d81d20f12815d02b1ace0d946b1502b86c20dac6bb4c4f989e118a6f6cccd06c233226f0cde11ac60da46564de186de0d846584cf99bc237b41b18cf8a053014c1925027803e086a7abc44b1ead2f6e24d8bda9dd710a47754f9184f63b02780c6471e013c160be8f048d1b0ae4346478d9f221e3235dc2d50d753fde0bf8ff682df12640b745c185a21702268c4ad09a12b060588ac09e2b04b478a4f2d82fa3cb273bc17f1ced38ae1668e2a833f06cc0cf4f7785763dda774c1791dd102160c780848dbf192436f4ea78ca23a9a040c08109b606ea7cfc49f1f3d4096206835c9e9316847a45023886e3aaa810c58b048d1c1e0df8fc68707118438383829d53191427c8ea91ea1407e02d8322a03b015c0b950199a16089469d4db99cd637dc0d64dad8aa208622d7c3f50b5d369e6d3836b06c236e26d3cdad06ca369a809c2b105662542806c2b1056625327ffc52109213fde0568f5b1d491e1e32487869e8302bc28983829d77062c75d4c23812a10541ae4bd78c3a189430248e98c9616e2059c183016601cc46ac4511e811bae0bf8f728b5f19046f545a784522f720b7c32f1d39011e02384a502c305bc0b08ffe808f2efc0238c04809308cc10b404797ae386c0308bed1e2e308c24c803905fa1b9c38e86eb0d161b841bb80db008e0f6c7fb8bff201a406406f90131d01011e78b8661062210041fe800b0092011c2d785a70b6203d40bd843502de114c0b0878708c21cc439986c31c06092406588d511d2406e13f811ea033114c22890178a960f1280ac54d0b094036119900ca0272f741128be6a01b189c0b4854d0496085c10a801f201940462188994a01f000417e500d834e079415640fb856603ea805c24b05193c5e70d8bf3068a3c5a696c03b011634b27f3c03b1fcd40261e283d4a00f007c0d64e0b9c1619ca330c45308aa198267ec37719f93c5e22984551e2d401633c86f4a007113c22a853b1f83035c1d54c2386660cbc6114e0782fe381a5c1c18f092a3f025becb7d135913d627a84cc96fb2df42158b829e773cec17e419d895a010c0d9819c8d37036c1d34661895a12ac5eb848517e5117e0c0864905c6388c22f43b18cc20ec434d466d8cda0e0275ecebd0a6140061a28f169fff3eac08e4ffd8a9a08627fdc45308a2391a7fcc5830c113fde0b78161023d29de0588a769feb0ff438d86e29c3705bc0b0811c8d9717343658e1a9fe7191c16e4ff1830219242e28429057e3e2c7f7cf1d0bdd3fb61fb83f91441391e17c8e469fbb114422a8fc989ca0d5a78bc05306452ae621c809f02ee18e41608f1715713f1e2ef813705593d8e23582fc9e4318f42e28f209dcb017477246ef8ca616fa2e0c64d0b81))) (q (q (ReplayFast.packedGroup 6 0x3db63228f6c8c53190413986290b5d440e1aa8390a1f3192c30250e58216047a871c34505b9438664d8229194d437e2b488e8878716541f740718786108a037c071000201ba868c321212e430625a8632922b29f448a50438caa11a2818c4c513a9405e0c981f09c570f5c80b83d080af015c191491596220ac457c48d78206235a35cc44d059a145c35c81e292273de406448df8a263b5246bc58907ee40c207ec51301f922fe80f811c8e7b153410d46c5832e041408490d085bb014c03e426989d60d5a0aac5d302aa245413485750c32188c2dd42698ba60b744758155051624520aac5d305ba23ac0fd85d305ba23ac0aa8912822b04547a486ed2082410a0aac63f0ba622fc28a85d511be0b242e18ea711923bf413f88b311ae066c2c582690d8a1b0c35a873d02aa38aa77ec18505d1240e2c1860c8aef15dc30642dd85ba0b5c0ff42dd8ba622fc16e8915119f188c44cc57511d10b762e985d511be0b242e186431dfa233c212878712220e64481889921820acc16e4efd8ba609dc45948cf8c86174c2ea88df0592170c46788f9073e0e544888903088e387c28b8efc919f190c2e985d511be0b2430c85c3119e24441cc890321820b8c0ba8468a183145c2268efd8db61b4c384873b1e2216242c58307120e3d2446b48cf8c86060470f83f9119d29de53b8ab50e121ada07ec6471dfa0b7207bc0fd000a03da854c1510701429e15a8922a13f27ac49382b313e92b9e4ba8ae705762c6a842c92514060aec4f449ad856a26b257fcaff2151420e322863b166941f651a8431125d41d65a98b0b058226225edc03517b5368e3208da2a0a318fc84f504f8ba641423bdc1870ef53c4628b8f109f3f00cc7cf4f158b363c521dec599077941362d0904ca08312e482043b185e20ec2336c44d0cd9198e166866299d7437c675502f8b0608ea3f5c7eb205e09bc13b8ac4940f3fb4503502f959e09ac5874ec5898e132c5a78b490856262a66ec1b11a45312e1ea8e4704712b76049829f01d604e2563c11702e52b0e7208e2a92bb0c547a4402381b6008a3f9c05122051f7e0b1841e8c6332b409e8d048a57442c655402383fa430401143e19896050c88340238c4a1874011907c85b32b1c135827715b9008e0fa87df0c621894317861d09c20b6401183970a5639ac631402385b214240fa87df074a318c0118ac285b313cc0fa87df03f218ac131828904f63b1481781d321fe443c7a390e1084a0f8466e82d916162c7c1fb8b2e85b3189428682c71ca60ab44ae87f3029a0b640bc90e513493376286862b0f0e420c57d8b0702f625fa1f0c1f90fbe13cc284828904f63b14817910f074a18ac7a390e1084a43fc131850d210a337426e90750032429c1f090e3209e1fcc0bc89a4a10b421422d904f1615438e8718b2e87c3143422f845b10aa2ccc5648b2112fa0f847ff50e58cc624f283ac1830c4a180c729811d02d6074c87c504f8ec205e475ec4c7134d116e3228ebd08b53b160fa84b29d7f349463b4ac38a5218ac0c9910309663ffc02c9074896712cc0d4495d92ba0acc5614afb8c8a3afc29847f38ec22bea3f5c9f5141e09b44ee47df8b061f7a3b0c76121d51f7e11d86250c3a41f431590f5209e0e9488781d30a12098c0fc84f30fbe1fac74190a721c91fae312861d1d8a10947fc47df8fbe1fcc26287ea9d8b143431591111d8a3d1c7f64ec59d8a442487b504f8c4a187483e902f83ea074c1cb80d101ba1e042c18625047209ec729904e9d8b40bc87d8ec508be27fa87ed0fd13fd44464fa87871415345e68b8c78a21f0e2c1d2509b89620e2c2954c83a136320a76ac7611da92b1e597826f158d44364fe89e104da28ca884c18102f62492817d109205d1d863b090e8a21735441b18d54a2134424762892ea2133b1477f89fca20f06cc6524d2583663492882c1b31a3d345e0d98d2698d308ec125823898c7345c63181b118d1345e0da81b31a2d440e2598e34a203346c0d98c6ca1ff31ac0d98d18a1fb27bc1598930a1db0acc8765045a08a28da87dc9fd125e0acc4f65085961a1e1c5a74a07941e282c1fa8a069fdb3fb484250f98472413e156904ea1ef3d9c51950f58aee23a2689c1b31a2543ce01c8e4aa1e3160425350ef85921a4a876c12909cd43ae32382e295f726941598afa848b162c12250e98c8e14c2873c8cf1c3d43960cb8ffe9d8b191476250e3965a13145854e23830219242318e231d9d4386312861d1ff126664b08f431331437e17a82f306912bfe57f82b5058225aa57fcaff056626a286ec0ef07a9413e827821aa1b71bec39746cd9ea21b3452350d99eaa111286bd0d7056a0b044b750d7935e0acc58150b58c5642d286ac43308c1313e32083f5189e16ba869cdeb11e5434610b848d1bfd433e0b1816b013237fa763c4e9070e0d5a6eac4410c09374e23d821a99b705fc763477999b6374c3bc837106da3752763c09f086a3b1a866c8f3058623126f5cdeb112a0aec46e50cb887a3aea864c4f90be1429e312861d0ade182410790a6a18f0adc15c898091270af415888929b47190c6d150c58d6a1b12861c03b014937ae15a82c111250bae1758deaa183189430e84431ff142fe270850aa17b142424850bb8eca17aa743c6491d0d42e621f8604895f012c25750b7a16e0afc1608890a16f) (ReplayFast.packedGroup 6 0xaec41e8f0f219221241cc885512aa0e6c3cd50c9909a10e43758803069a41947164cd5a19221541cc884900520bcc00d82f707461e6c052809f0ef233541a6843d10994326375880312aa1e6c864839b10914326375880312aa1e6c27c843905e60bdc17c8edf109a3c3c41e90c90efa1c2478883a1108e0cbc1998ddc8dd707d437551a985e60bdc3bc51a79c061ccc23051a584a606b28d1c17f15f546862798530a33f345c75f85e921fd1bae0f986eaa33b0a1c340519b85ee0be46064f099e123d42797cee71e5e1d7266ac2f305ea0bdc6708cd5073e211c1968ce8a333027c75b51978882216a375c1f70dd5212e17c83f907e62164829884aa32b131442c4f8985ea0be43eec10b07d51bae3ee919310921e6c3758f89232a215442d863905e60bdc8b284f9191a32547b483630ebe1a0c06351958dd61e6c17982f5232917c615d85f09f13464c17b82f91f1221342e9841b087e0eaa7c4c6eb0f360bcc17a8f89232b01a41a488468ef7193c3bd4f8990aa464c42480af23291bae42a879b2326212405780610dd6216c7c4884d232b1edc0bb834d01963ae47734f8985ee0be42e987b70836109421f8851105f027c70346eb90aa464c4248513089a0bd417b82f90c7220bc4268f0f107a0b242e38f890dd6185c42c85870b123d1c4254f898c723e22417c8552326212431c85130b8a20bc3758f898eb613e4298482f90aa131c42c46eb8c7201848c988490a26113417c86eb20a63e244258283105e0b2c2c78616a32714a48c94f898c720be4829884b0896018417b8513232a214422791891cb616fc27c8df70b0e3da441787570eb60b2c7c48617107a1714787884ca32b02bc0bf80cb1c061ccc7a887b68dd70bdc17c86190c3a1954325919310a2216c424817f015e032c70187331d4a1bac212841b1099464e17a82f701820e426e5c3371b95183e060860e9d830a0c7604de189f22bea6bccde11af13e86160894492e325144b88fa0948f2cc45238aea9a7b34f4687822719fd34f611282311a79464630085fb0c65463e2bd85bc980f0e14603518d84fe317a856c133215930e61b783631871462e25a85951f5d44868908d6aa12b12842dc44e189c2138c3194b018bfa18041eb40778b2e01da4d6d095135a25b41608b00935b0acc4d64fd388f23f4a8c4c62b0c3a16fa6b4c499092a35a28c3c5ab1b09461616a80b9012a05ca578c2c315e12ed63288bb4a30712d42ca8328a303111420683d4a2ff16a46a7454b8a96450a897c8ab04da229a831c60322ad23a632586070c4623a2830c1bf03e1259609589649d2305ec21584609cc710d457d4c4384de29c25fdc17f20c51d560848d728d5b1ab407b47518b4241822eec1c70bba0aba38acc431f391a7e73184ce8abf007400a807c89eb0e1480f43a7874e07f41d2447389d6104c1ae4311a25e1bc2134c41304d1003e1ed84ab05da16a42a08473001e002c18886f106ee11b43aa87430d3a13d42af449b8ea20e1426e8013002a3a4419244738a8212ac24d83db0b520edc387870d0d3e1d8c5fd409d803a0054388401181c60bc401a8045066a0f6c38a847308e20c4437a868b0cf2004407a809d00d51c560718035008a0f6c1db917f0e291d16022833507b61d128bfc68b0cf203d404f806aa2fb05ac0ae8079023944562cb9114a2f73b440634f3182ee027c7985047858615742fa4ed785663b5a75bc1290576052a359c431208d195e32b86b292cb05ec2158e491d6e10223b5c76b0b0925164a28971218e25928bcc0c503fd45de0468fca9cab114c72a51758aa2086a812c6391cc93e8e23d850a829b0f5c81283d4819b15040718fa2818f031c0a680cc89cf18f4095843109cd45ce213834d22e3118475b840a85370acc76b8129053541e62ec9078a2df175433550c98c7243228b6c2771c3d45ae31587f304bd45a6272835c87e3188c1f85167832a075a8b2c48908fa142a8b1c477064d405e0ca9016a2c33d24820904ca2bf0f6c7ce4cd18c0633428aec4a31f49456e01f80a4a29b15e42b584908d5310fc3544135826a453289cc03b22710246048835a9e7f3cfc2f7515983a23f1a8abc4a10a1545568a3849106a610828a9c1370bbe0aaa359c28b0d6545463bf86dd05c1450e17b84a12285453e14581fea29b04c4015514b8512048278fcf1f05bd45260b284229e1f04dc78751478bae176c248514596da07f44844eaf893e3aba8a1c4e5092145060ea8b9ea27f195488947478e3a1d1a89ec03d06860b72757c2fd1d5e44ee2a0844908960eca89cc08d005544de334912ca26b112c22383fd225a44ce38687189f733ee489651318e3a1bc27d8c44d08963ec2897c71d07f944b6224844b01c60ed2895c3771f39414e2ca8e569e6f011418643e3a0a63cdc1f151298caa39c2893c5e7093613ea82ac18120a937de16985970c65028e27f80a297eb025c5fa405d80ba449a0d7cdf7035d338e66c832f19c5449e25c8324a24b0ccc69c51238b3a0fba890cd05045234da88fc551042944762a9854f0c6515262cc86330aa60fc22a3c5490a8e18ca175c17d0c860bac1714eb381623aca88dc51703361dca873c6490302439a88cc5930b22124285ec50121793de60be8f78a22f04240c38283023d44561418eeea22716542dc510f884a1e1a7bccf790195)) (q (ReplayFast.packedGroup 6 0x116e645832f19210f760c08628876f336c04f822b0f150e8e7f78ee8873b082411a437f8e121b441a690a91dc1019e85d872e8037006c033426784ce41ea00dc01b109104ee561867a80530b04273401b827600a400d8fca86130a0c03b42f982c6047a17bc2c11e350bce67683db01ca151489983b6827704ec179847d09120bdc28586031cfd0bde09d853b05e50bd61848f1085e70bcc17a82f9073a0dfc17b83690746335a1cec2f505f20e741ee836319e20f6c67243a387b6334a17bc2f305ea0bdc17c886286ff0dbc1b0837e873b0bcc17a82f91bb20f6c6e6437f85ea0bdc17c8ce107b6339a09dcf89073a0e8c22d837f0f7a04ec10084070bc621d4246847d05e60bdc40f8585058615746558db106c636f2203c28504690e8e3de837f10ea101c43b82c1027610941d1886f087a3c6c43843a384020e8c825826304e608d440f43a382560b040bc82f305ee1b6c348910b02950dfe3de813b084a195c22d837f073b101c43b437f840219b440f837f1d1220c21bfc63d05820bdc17c820304ca20fc8258f0f0db61b5443786910eca171442a82290bdd04ee7c4813b0f7a04ec1d1837f073919b62be8e7e86ff0bcc17c87c307ea1f2c1bf866d0f990f7617a82f705f20f721d1c443087a0e8c3df43dd9bce0f6c6f143a38f9a17141ce844b05ee0dfc3e583f70b1218dc3dc839f0f8e459427c83a107261e443dd80af0a260d347738c370e810dfe17982f90cae116c15f87af0afa0f5209dc37f07460fdc09d83dd08861bac43282c30582207422d8723850a1a02375c39d07450f7609d844305e60bdc1cf91651af104ee1bf83a307ea3e24212885f10520e74421812b0276027c3d0839703ea21a41ee880c87470dfc7c483a310e2190421282f705f2101c43b84451e1e20fc15d8f770b8e1dda203c2f305ee39fc3018d7887470e8c22188768747101c3ce83a310e60e84262885c880f101c439895515721bac4034407880e0b044254407813e0bcc17a8ccb19920e7c196885c86ff3e2417b837f080e21d4221843d10ee21bc39187a510ce0d3476f8ccd10e6027c1d1879c8f4b464c1cd8399100e1e744aa88728e470b0c160881f233a116a203c39d06fe110c39186eb08b6101c32b881303f607e444389550f49101e32b888c873b101c1ce885a86ff3e2421282f705f20dfc41c887110de3c3c220883f10ee171c7bb863b05761dde36487771cfe156c2f748399072210e17c884307b632ca421c2f5195d20e6421883890c7373c1ed8dc6908704f417a884307b6341a421c13d05f2342241cc407073b0d8c17982f505f20e72414c2f305ea0bdc17c88791e1e110442188830576101c42d8363073b36a41ed8da486ff3e241bf8829110221c4434865708b620e442d839d10c621f21cec39d013e1e82431c85b080e464c40683691e0120e617982f9058219b444148299f121014095837f1052109441c8f1b05e60be4336872290b70bd417c8ccb07b6333a41cc64902f61094431886d072e464c3d28813013e3c92414c17b0dd6116c42d865710c6204c4368397030a0b3441480ad10720ba4222483984c609fc7ab883890b7216c22d4971813e3fda42dc65710e920a632b87a48e470b0415e888d10521c162be828904750dfe2028f89084a11141bf88810aea39fa203c2f505ee0be46d983db1b6d0dfe0bd812b06fe116c203865707ba21d21bfc34d02f604ac32484610e5a1c84382870306fd1c1617982f910ea19b62ba83d4880f1bac22d865710250dfe20584070c2a0f6c1bf43dd869a0b34560851701621c14336872307ba101a42cc34d1c5921560bc812b029121462e2863d0bdd05a60b48632909b0cbc6da484b83f6116a3dbcfa112e11d767b0875d0f6e3742424c2f305f20f4241ecf290b19200e24c82fc8ebb0d843ae47b786d233623cdcd7506c632d23aec36f19d1187e0d98d2280cf0bcc17b8d651aea0d8c1b08067196917c613181208a1b188c303445b907a21443db817b0eba212c3758803086a1174396870310b22134560884908b61e6c1ce8855232a1d7222dc5f110b61e6c17a883d10a21d7442587b702f610d422e872d0e061bac4018859109a2b0442480b705ee0e441ce88550c4a143430f85750c0e13cc22d48598be2216442d4847884e419a3aec79b108e0e5c2f8885b0eba213442cc44123351d7641e884910a21bac4018427069a2b0438287030e461cb43db875d0c223a4241ec79b0be2062442d479b8dd607fc37588030f3602b46f284251eb621440bf883d10920e54423884b08ba1ccc70187b7013e032241ec79b1eb621440bf8de5084a17c442d864d0dd6200c28390c9109a2b048338703107a1cb42ea84610c0e19042ba8858a19317c48cb4f5b9bca17c4221885a9bcb379429d91a89bcb00a400d80a49bbf05fc0644cd582fe2ad67ad84608be31edc2f185f10a7645922f8ccd51bca17c46ef839d10a917c6428817b0c7610e4375880305ee0be442484610e5a1cbc3818e3b0eca2b0455a884d1e1e20f475b83690be1379666a885102f618ec21c85e300520bcc00d82f705f21e6c052877908c211143978f0f1c76466441e4ddf99aa21440bd863b0872178c375880305e60bd417b82f912aa13e4724879b0e5e0e5c3b288470be220f478784451bca0cbc6ef4cd58dd6200c17b82f919aa) (ReplayFast.packedGroup 6 0x75c0ed850710f61d6c76b48018302203c0104797886a1ed216fc80908fe00840ec819505be1e5c40081fe903b04241304797901200840fe879709e61f840c08f1b086a203e3e285151da91f8601087b510a605ec3e547978326065440742df90261f6211bc47f032e08da0efc1df03f6077c23f802105be1e9c3f287e903f2145432287931ca21adc72087350eae3a947488531084a1f8427985d30cd50b7e0ef8197032a11fc741879710821f0416f880d856e3a9c41042df8326065416f8d8e8f2f077c0cb819508fe3a0c01081f9101a21143cb85150c8a3944720875723422072406c47f0042065c0c981950cae3a9c404880d103e066c1018d8c903f20dc2638834902f1ec415b8816903b077c273c1f909cd077e0108027032a00640ef87b5109e05ec40a88530a2a10d44148afa83bf065423f82b503be207415987a705621eb4013819500321f1440f882989e6204240fc0210a2a1f040c0876104d61ff43d8481d832a34aa409c7cd0f4d1f2e28a8e6283bf065c0ca847f1d0621040cb819508fe3a0c3d981df004207643e548018a0e20020efc197032a11fc741883b004207f442287d50a2a05ec21a8e490f0e1cb40d881de846f160c11b47ef8db60b6a3adc6d90eb61b6c3418021032a43a43f78f2c8f9720540ff447f804e065400c88130f9600840ec847f091606540ff850b01ae075a40ac027032a0064409c53b10233f2c0eb480f83ae034c87f480583ae009c00c8fca8fef156c11c4663804202b40ca81d709e6198c40487b08fdf13cc3e8c09b03ad1f2e0fd848f08fe195c3e588090b0a203c3fb87ef0fa215744028d5e901f11fc2478585101a203c44584c71111203e0108197032634f46af855d100e20da406c8231017131c4124809832e064c8c6480783363462402c2c30f4d200685981d685bf1f9401081970326066c8c68832804300840fa82de8fff33746a447cb832e101a143c197050e1f2a3fec27b032e064c62f43c382160f0a3fdc28910ad1b562ba85bc85bf1b5401082df075607dc01047cf8252336a3e5c57d046d1f1e3e082b310811e663cc879705661e3a3bfc17d21d51b5601081f70efe1b523d5d10718991dfe23f848b0ef6142a36ac1f509cf42cc8b343a382fa237a16fc0c10a52405a157c61b1ce105261a68f2e80431eac3e3880105be205416082af101605240108193003207f43e790ff073e01f216fc149032a0ad628381d703fa42ca157c7ab02921f1c40081950c920abc40a87c30c9a141c3ff81d7013643b4212842b0c16174c40442af8f8e200432487ab02f2065c0ca82c1086e0ad43ff82af055220242e184e71e46026c2799166856b1f1c40087ab02f20ad404d90ec856b05243e3880122ce13cc2838815056a171c79141498f560e8c0cb823902921f1c4008179101e191c3fd82bd0f960b7c36d87350ef6202c72481490ef610d440544df8ba618220a4c3a30f8e200440a87ab02f20b043bf87fb09be1b6c36986910d92052440482af0ffe3ddc40382291abd05263e3880102f2137c36a87650db61b4434886d70d861f2c1608193025610c42e2880d1b920524204881104520ebc88a90530ffa3d0c40248078f8e200421c8e848f971f1c40388008eff0e8c0cb823887471f1c40087cb102a0e8c16087aa87471eac3e588150ab61f1c40083a310121dfc40643a38f8e200440787cb102a156c32382af0ffe171c21c83a28eff1dfc36e8ee8901b10c442844df8f8e200415f81970326137c131826518be1ff2403c2710f9d1f3621a8f1a8f971f2c3e381fe8f971f2c0c987cf01b643fa3e5c7c71002065c0ca8e830ffe0ac42c187fa8f8f07ec40787cf0cae131c40842af826e0aba3e1c197032a3a0a3dfc52303e117d63218f788be717d430885f28d271a4c7b847bd8a52422a3ddcb53131210c45a347b98a3e45aa3d7c59309751e9654f87871511177601e807c816f05ac05b838d0785099e052803b1e8902de2ee83950732099c28e80bf016e1154778807d002e00f43d085c10b6a19b23d0c4451c5517761ca82670a3a194c05f80b702e205ac0ae84550bba18cc2da8591023a01f400b803d2011177631188990bb91e760d98d208bbb11540b886530a3a0e5413380bf016e05ac0ae853b0bba151c2f084ed023a01f401d81d68bbb188c2dc426780361e7413386230bb60a0c060851d0ca602fc0d385b90bba4532309c2bb152d17761c684ba84cf0e243ce87a10a3a194c060828305160a2413180b702e205ac0ae8165014e115421084230c66109470885b507320f1c08e80610a76006c253911909e217740db82670cfe1e94065867b1c06390436487330db21ebc52384611ea2184c0f08a568f5f1edc16d47a58cfe1e943c389091196246446c8f8711c11e9647688f311ba1a34462467f82f605e40bb88ec84cf251433f826702fe05f44bd426784ce032a33fc88f1122228444d8e6f1129099e33f8e030d861b6416d8925127225dc4a3826712b11e860b285d308821082157c197032a177c157479d816e42cc0ca87918a76075a3bbc32f066e31f23a0c49f05f91bae32985b88d273814393466d8baa39f22d9c58b04da16ca332c6230c11122667c8cef1bae0da466f42c9859218fc244462985660b822f7cda71b7636bc1af8dc4891b199403644898a261a4a23ec26d1c3d)))) (q (q (q (ReplayFast.packedGroup 6 0x39a234dc0470ee919860238e6a8c67011c3c645bb808e38622a1c0470c6505ce023817288ab011c88e902c889f1e3c2dd42618906153c051ceed04c1011e6028bbf089e3c5c196845507b6028c0238c170b52150a051c0a318160f245ff4455977e113c24c8661065a011c0b78e8119fa1b82227c44f17d9003e1998497001d113e70d844f08aa0d1c34d4821953e0fd454d45438a8643ca103c545040d206e0f281d68453127c114445384ee435a228c541170505868028450808f206c70d804702c2028c605845308aa2ffc5df8c05079a2fb401c833909320bf4370837708a240045f9481b982e2f9c1188bbe902300dc17e41618146302c1d783c902c108a61148e928df310a449646ad80721ab2313c1f103fd11461ed8e0e82c3114422981611c8e2ffa2a1c5410a862ffc7fd8bdc8b4f131426489328917206c4c74161977e169c60b40a382c22fe41b380a320062e82051c0a302c3114422a8fdd02c20d5a051c0a3089e11547e086f88147114422a80a306ae2fe429d83651821028e3138481090e122c051462f808a2042313c62f0c4e058427881d10df31be45dc836718791be61b883651759058623c845108aa390c0b086f918520dc45d246f986d60db45dc440b84be098413d8218870304ac1a683750df21c0c39083810c2a102a40fc4330f0d1a5e0958449015e1a5c14b481ba14a25ca40cc58f20bd205e0498119158d205603d914a902710cc82a481187b6038c1fe871906ee1c347de410f9f8e086a07cc0f9021e0faa407ce111e1d203631e90ec901310cc78d48078c7213e47c6480580c20482400c4f90ec11ff60bf80ad0c8a1c2c38186850e5a1d5c064846106e23e323fdc43512e11fa61dd83ea8fcb061c08e47e1a0ca0a5a3ecc55302391f5602d901c8f97191476c47c9813e38ba2f6c6390aba09cc2f68f1d1fe51f1e3288ff88f8b094c2d147b79abe08a469a43b187623f623dac0bf00551ece46783508f63006c0e38a6f09211666095817b22e103e61f48f490b32085a000c001001603e23d6c1f71f890dfe216851306fd1e9e31c84f91e9d1e8e21e846902b63d5226ac4331bc1134e26a846b09a51e7e018806c896312c4860401b803642f23ccc01b22991e5e00d91388f2b006c8aa47938036451a09ac01b02691e3e00d91188147006c051475b8036433a35bc01b1ffd02ce00d80b28d6b006c7bf4073803601ca331c01b19ed028600d80a08c2f006c7474587803631820e5c01b039515de00d8e368aa7006c6ff451780363802015c01b0055124600d849089cf10b428984f90c7217141bf877d0bd5126e8708cba88ff154c20783c488fb036c08e42df9a2631920b4c5950ddd059e0b38168846f11ec11b42b582fa0b8a14bc42d10b10a5616b87b68527174c6ea4203830e080a098c08d22b501c60988070850f164486f42418c92420a11fc341093502f600d81d9004202f211bc48320ed080e85a906c83bf10cc75441898562431a0abc34d14ed009e01081d9004e20540ab81fe804f11fc0c4802683bb10bc833415788fe3cd4013c197032a11fc7418157004e0774420880d0f8107760ee8027102a055c0cb819508fe3a0c42287c5056e0a1a0eec1dd09ce009a0eec79f004e07e4010851509e62bec0ea8645086a1e3c33187a6804f009c427881510a606543cf880500421454279879715f5009e40a802702ae077c0cb819508fe3a0c01082cd0f8e111c3cf864903ba075c27982030f661f1414982b10a2a1eb477b85870b1643d43e4420380420acc3e5884483bb065c0ca847f1d06055c3e3802703ba0acc0cb819508fe3a0c3ea843504d61e1a0eec0d702ae065c0ca847f1d061ecc15887ad004220543e285150f8e026c013879903aa1d6c7fb847d084a15dc3e441db8db61a0c796402782ae065c0ca847f1d06076c0ee802703f620b43da883b056e1ff440d41dd83b6055c0cb819508fe3a0c42087c11066213c15b882104f208da013c1db02ae065c0ca847f1d06009c00c81dd04061e6441487e0840700840ec917883bb055c0cb819508fe3a0c404882b1d4e205a0edc19508fe055c0cb8e8303b61ecc3d882b10ffa1eb20edc19508fe055c0cb8e8305660af441587fd1031055e0ed82df02ae1ec40ee87cd105907760cb819508fe3a0c41587b1025207e40fd87950fca20d20abc197032a11fc74180210326055c40387d482af0b7c3cf844703be11fc01082cd032e064c0ca87931b220a5410182410a2a145c0ee829705ae3b3c36d8157047e364c15a802103b2208c43582890fd207fc44283970996218214bc47f102a214c143cea7104509060cb81930f26364410181df052e0a5401082df0f3e111c16687d90f46078c35b824102ae1904143823f03f6364c3fd881a84831adc35a81570482185a3d1c2df0f3e11fc01080ad100213cc28387e10f1e398c3d147e183f21f82400c19510091f6616f8027032a0064408847f09e6141c3e688008f270b7c3c987d90042066c40947938042066c0fc81fb0f4e1fa43c981290fcb191466d47d98042066c3ec479f830205fc0bd87b503f21e3a143c6490c8219144298885050e208a16fc1db106600840c988070fc9076e23f82df03b61e7c0fe887b0fca131c184887e83b70b7c404884f0f82065c0ca847f1d0621040ef80210326031404f90b3197a) (ReplayFast.packedGroup 6 0x3cc26f2cfdf0435378e2cf8eec993700dc64d4de18c4618642dc4dd997ea454c7e24dd785822b9269dc0272286183c1d549ab8c9634ea0cac19501de3e9c0e2802a8b4f169c4d584cb1261375626484c51401373e2438fa29b9b0f5c1ea843d0789359e263896e9a6f34dc68282251aa1358e6858035196932c66588d631ace0d9c6564d6386be0d8c65b4cb19962358c1b68d7699df16d4270879890b70f5411c80ef021e0f122ecc4570bb1166621585988817042420541938c36064a130c55704c11e9e21687a68b67190c2d94237890e08da290c52110b501262a680488baf15546774503868e2212038c5d700e113f628184fd1b93009c2484661833219821dbc435076d0536272814c9b8718dc82341158b420452108c12f0421161e0138586902f3e9c1ea408f811e205a6decdbd1b860afc160895086e70dcc86d84609b8f42644bf4dc59a26251c13a897e9b872a44161897a9b7b26a459882bd157536ee3208b368843108c1e384208dcb28fc53d8a8f1522211c54544fb8dca13ea108c02704220ab235cc6b902e536e607581729b6f33cc505905513e936ce4938a11058227d26d8c9cd124e282c74389f495d725fc1378958950336cc6d8496b92d62a0454882b715d52a0680982bd150125ae4bd901312d536ce84282c1056627ca6d8c935214e24926d7c20d054d36b60bc863d1e3d36a680c8d589b4f32d41b48d7497bb44945ee4da5946a24bc4fe82c10bdd36760708cbc95e342c44124211838e084415546138c2629ea0c4c18915e1327e54b8297151d2be61598af88b0f161c64f4d9b9b3631541b08c589b370dbc1b18c9494bb29740cd8ace9b3324ac1608a269b2b0f440748e2a88ff11fc1eb4d9392922a241608aa49b23103c1ea4d8f886610d44c040678c76019c2304bed97da150a662c5d5198936363c78898816b1d540c18059016a38d26b0c64d0c15064e0c986230b3618ca69dc78f191617dc2a14d23812a0d62690d18107ad346e0bc82e2998b160c6624d1384e209dc4124617850e15d444c86230b26185c6624d118ba6150a67ec6250c15187e30f8c7499ef34fc0d88d1898ff0ccc63f4aa3954633da67cc199035219865ea866099ef3be42c34b4d80b604723ddc7bb10ce263c2158b4c99e728445058437124d04d609a841c99e3109c21a892c99cb10cc6724cef854603ac10d485f855a04bc43782a88d7304d442f40b181621ae2605c209181533a64fe8a3313da24bc32190ec99cf28a4217892e99cb10e449745498a92448c2484c9b8072326a670c59d09752eb62ce8bac99bf06c468d4cd98a3e1fca4f2c2d102e51f564f287d4924324cc490826d1249016e02d810b0651335e07483d499a70aa409c4ccfa20a31c2088c2d30922166c2a88110999b27d48738a0a9993333c6f64c6185a20a7c6304cc1894a137254dca351c46280a114cccd199e330466482291535333e1b48df8999b36bc68882291b31310e0d481a708ee3efa3eac7d5104a09dc6214ccb93ce280c1368a3a88ff11fc1ea4cc58c9a181a65ec5470aa208e2037cfe300dd328e0b5815d023d327e2788490993b02341c84b7d8a8e20c41ea499f86be37a22eccb7d086e10a44cf45bb85a2150c2dd85d898fb188c63e4c9187d6168a645c78f0b7131f6278859a98c305cc073886e98bf12ec2484c3d8a8e3d4a61bc29306b930a60238326982f01640d341af8cc206ba608c59b0a85302e13d8f06980b19840d64bff84a6150a07cce1101f10e06217838097f303c40154bf38c46425427185d98bb212425f6ce550b3a12425f3d12106722f766858d3b1b092efe19c833319a52ee619c83331ac12eb618d84ba974b382c0364ba1872a12125c1c5b119e52b1e5fa8778958716a46624a9b993a328c1b08c9e950b12c4192459b8b3e166c248452783b20084293852314ef1e6482e4a6f89d6150a523c3cd0b79271e2da85b70a8525c66b2832f1add238663a833d1ac9237e19f833318a5237604780c28b5723742d585b11b85221e19c83331b491dde3bb88871b4923766ce85a91b35236625b91a4919f06645ea855104ae1384248427d84fa16f2446c64b0c0d222e50083f513f122262568d94910f0cf463f488589461e12108c2110921220e1c883aa9103046408b883290ff046408b8172845f08bc6af487d8dde16f4250878e90f704ac2e28f3e90f305940b580f090ef1e4c20d4875a2620fea439c71d07f52086410882490e30a7c0eb486f8aa2085a436c1fb051921ae0a1894488431e4c21042a5854a073a434c5d30271208641083f907ee2aba433c4370852261a432c0e90055218e0998861825e00aa42fc09506b92176169810902e502d60c180b502e51ede3db8d0290b70d4c2ed9149072121660c390e490af198c42ac0bd03e1016602c805502e5214e0fa81a6909f03bc2ab8b9c9097125c704410d9eea04341e24849893e3a72422c5950b7d210e099817290830d141f747d593ca271c412826d1395011e02387d48963011c2584817808e205a41fc047223d20ee023918489c3011c2704839808e464241bc04722e915260238548906b011c6d64833808e4222418c0472239151e0238546905b011c86841af808e06ba415c0471d8520a60238df69047011c6dc45c1808e17022a8c0470aa103a602380e88f1b011c5424775808e)) (q (ReplayFast.packedGroup 6 0x3f543df83a902ca013405c917d17f1072e141865705123f7406d81fe819f01cc3bd80a7094207547d28cb0814f01cc0e9811702321dec1ea8e191b9e029c13d872310b608e41df81cb019e210a0e5ce6d03fe3c5c1d4807900ea072c0a6c0bd1d31029e03981d3014e0a8406d83d70ef6386421e83d50abe07fc0a6841105061ae43db8e548d730a0c805824f1c8e3c5c81b44119faa0ea2150c0a704fe195c130cd751ca9036604f80c6814f01cc1eb843d07aa1dec08c811703a6075403c807500f609840ff82d505420a0c20887b7068a0e4c7a480d91f9237340538cd68823009c0e981d521ba402c70980bd00561ef485642a180f609840ff80730ef60f5c70c843d07aa045c0e981d5051a0e4c7088e6d1aea3f241a280d920ba07c4053c0a70a5625147de8295054205dc04f8ae7152e0fbe289902484c301ec039877b07ae10f41ea811703a6075427981f304fe195c1c98e111aea20941a28fc901b214ac150863f098e247c099c8a51e6226c206cc2a9054e1ba409783ef08fd028e24c881080e71ae441d827b05a6009c0fa80d9019e045c14180b300e6128409986031fa640546dc859b014504ce25082d30ed636545808a831e9101ce42e82d319ae0f540398261026604542084cd38942140435a8e6e90771ae41698027022e046413f81ff075a0eac03c8075068a20ea541c56d0bee12c400d46b981b61ae2421c02704720f5486e82371f52086c42180728d731ae414283ad03fe046408b802700f201d41a28a828f37139461143ef87de1fa43118cd28773355c1dc8d348d73009c0ea811702321e6c7ee81ff059e195c1d683ab1c5a01e403a86b919613f7616a81f3051a16dc7ec479b8232045c01381d51aea0eb41d5807900ea0d1454181ff059e195c35c88251fbe3f743cd85a91fc732ec1b18d7a9fbf27544e988a513621fec48f4fdd8c62131c4a94fd98b6a29ba6bac3d51c221eda316c6230c5618b45f649e593ca085a6b2ccb51aca0d8c6ba4fd59e2e1a543074a8385aa0eac41dc60f0d7313941c486b88f7b139435d883b0f790a864a98abf05762a0a0e7c0970542073a73fc917013e269a6dbc2091816188c1544cc789d638ca434c1a90cc217540cc8bd50352069c60b8661003a007c43449219392247c15989ca88471e4c211478d8f1a248234fc44117e912b602184ad0d3d2bae492809f115525866d98db68f1b2bac13b826b12c11c4e73f801d003e331a0e3c78d038e1c4a785c5770c0d017e2a9805e904f3c2c4fc47138f1a209a190c321064612043894fc1813e43b27dfc38902e5222625588888bc30a842f04f238b263c8a64ec08719393ef685b90cd1129364e7448d929f4722ac44782c111753e861aa802a9f1b188c25d4f8988622dda37cc4370df121f627f887c9f0f07dc8204f018ada15fc24843e787aa0f9c7804f7f9156415445a4f79813e24aa15acddf1ede02b44dd41db83b60ad2052c83301493dc601385771cf93d86504892713ea00a450844fb89f602920e3c1c7092113ee04681c909e1127624e84fb05f93c7678e89f5139a09cc5074f5b946627f413989d28b0f009c16885bb0c46161c2a882a89d0b435c7424ef7803e3bda7abc3cd1d75178627685e084bf284476f8a0880bb017412f4f4f9772085a79fc4430c193cd66758ef906913cbe61483908cb7061432d8e309e4b042c7a491230359055e4df8a1702ae28a2791c6230b22161a78fd12f11713c766898b0f04ea2a220e6c1cd03e1097e8268321203e12d412f4f178a523c5a6b7cc75066e35ba78bc0c103e1209e41384909e030f541eb83e521b12e865d083489df3150c25885a29def007409c80589ddb20e41eb4cc78272011a439c6e70b5221ca2b3cfa707a515862b3846f0ac12b0e5618cc69dcf12141a44d738dda1a541f483eb096e35ca770c5970ddd044e8b081a7208206a408991229db703ac15642199772086276cce1107a52c0e15b82c3160518c63188d509daf2a0474ec9ad1d3a131c7424ea9a1d60b8c8288b80883310641e94e859d0a2bbc15d8b369d133aa458882c312e534ee29d8e191a7607fa6c2c6a703ad35f62db85471d112f6e6ac8d831afa342c6c28bdb19693b0e58784c716193aa615f82bd131d39fe73f832694fb21c411c491594fa24545524e9d950226b426390d698bf198c0f881c30b36317a74cc62503e13a3e58c8a551652419c57747bf890239b43df4e898bc2271a6fcc5011bf11ede69e87b69d0b435c4bf4e7f8d4612c2737c5fd0bee3042735c1f10a52428a734d1570cbe1382705c7ad03ad10461eb841107a931f63158c7c9b7311dc74c4bb981ce36e25d6cbad0aed25c65dc89709bab165c2dc4da19baa382a6cfcd9f1b4129be2708a6e9cc7272c87389d29cbf42842a689e581d6039c4f282149cab209472a89cd098e2a8272ac4cb2061104620883c49ca313a41ae4e379c4a397c7b44e2da0c6180c7e94dcd87ae110c6e78dcc9a2319446884a6f8aea455a274c4e914dd388e7e991569c3720a460249ab850e198c4d54e1988ee3f52677c5b719dd152676d8548889f14242274d9f86660ce46cf4e0f886a263a6eac4cb1baa2cca705cdd513fd382630a8f229c0319542dc4c1185a630426ffc287003537e628489aa9bef19541d54ded804642fa6f4c5010b36008c41c4de78c7e) (ReplayFast.packedGroup 6 0x28c74c832b004e098467782812226378482e885f0e2640ea130c02300b6028c0538dcf1ea60cac55e8260852b253404f88c6814f008c6e78e1903a601cc02d802703aa029c8a18041030e2b7a053c29500e6016c05383d6852b074c039802300b6028c6418e99004e03741e784651c320a546778bf31c0241742cb885e849b093412782a302ce05ca1e7c02301463a640138e191b9e0f3c245ccef1ea50f3e0e9802300e6016c0518c8301ba1e041e78fc7109e075441d8fc9196104ce245876b0266375a053c43d030e3d1462540a38146016c01180a70caa14ac2be8fd9059e0b4406e452b80b6029c051802303a60a2432a85b90b2e41746f08f9510be195c06e4475858637fa053c1d500e6029c0e9802300b6028c71180410466128401391571f4a19c423a846715bd11d675d8ed682670a3c15d848a814f029c142805b03a601cc01180a3014e07541eb843d026636cc295883b0f563f2423a452b8046028c0ea805b014e074c03983d70266386481e852b075207d413d81a88f372c345ab82c1131514ae0cc8bd508ce0e6c0ff81eb02e61e6c63486ec826710f41c983491f9204cc2958829140228ec160893290531eac23acccf06c64402099cc690d29029e05388250146016c01184f308ea27544e689d9123e18fc1d082c1026607cc4e5447580e6008c02d8e19014e0f5c23a88250c3e16a406746bba11e371a053c0231c32028c02d807303a6075427983d7087a029c23a87b50a5613947638fc90d760e4c1cd8bf88a5735942d4852a8f6b28ec16189328a573f8c6b5447588ce40f408e40a780b6008c05183d71b9e386403980a6844f2d64161898c814f119c76581f3157a11d415080cf044e029c0d98d148147016c051852b0b6a19545f18a6e8a57016c051865503a6378482e85b9222620a42c8885b0146016c0e981d50cae195482e8f951bc220a442f9129030e10f4295883b0f6914ae77b8e1a8147008c01381d51c32373c05191430a551f166b987c4814725140ea805b004601cc0e98dcf19ae028c11e81871e8a216a051c0a31955335e70c903d0fc9251602d802300e6075414a81f903e63aec21e8e1909e611d487f8bf907261ed67e4852a88eb2af40d442a99ab216a46af429580b601cc0d5c1ab0519028e68c8d5118d6067c23a80a28357061c74f418987263b9a06ec613128a0a540c4405b8356195c0d582890046373c70c81d300e606ac02d832b075a037401387b505423a646418cef1bc20aa45f386128f6b0a0c0d5405b8356195c02d4095a082069c25980550721016e02d81ab004601cc1d681f505123864131809501a325846c990fe812b0a0c0d4405b83560a240d5802300e6335c6e68e191b9e0e5c0fc802703a607541a4805b1f2633ba02dc0d101ba098c02d80951b7a184c7e3844513461ed4603c7871395184e14a86131289025687f8e8b1396443c4e9405b9f2a3784141805b054205cc1548de9012a301a6f4c52b1bd22a026e6c1ab0cae3732745d0ff1ab627644e98437123d37fe15c89229b9b335c0e98b009b230b0c5014cd7835601cc5a6c34910af0a0c34a431986320e420d5c1ab004601cc0e981d51c32373c1d680dd10ae01040138adf2286460242bc0230356215c1d647b59d7e43fc3da8dbd1f8e268a0d5c0230356386406e839700e621ae5a6834890af373c70c80dd00e6009c0e981d507ae450c020802715bd1ed675f90ff10d61eaa18cc0bb0f6906ae039834903560b3c172831909c6215c83183ab071a0c5466b4857863218940d582e7059e008c1eb828518790c660d582e7059e01cc1a480231b9e0eac18c831510ad335e66b847e90af09fc79a41ab80e60d2401181d30cbe07fc16a885716023a2c0d588d91cd2150c5d6cd910889215e0ff82d50046197c1eb84a110ae188c734485783fe0b540398349004e074c5808e8b10ae236427040238046259e013864b0aea1cac6ff43bf8562259a011c77b0046009c2808f0100e60efc28bc58317590efe1df83ac80471dec1eb851700460e941d581f503f237341464517804601cc28b8bad83f20374068828d1ca6217228bc3d70c0217ec280850900e6009c0e983ad175a0d241df82cf07162df400d4023a0ae0f5c30085fb0a02142403981d300460eb401382851759008e300802703a6037401185171f263d1465e885a99cf33c46734b718c3a12ea332c61b0cc92b7e3ad811c903b20741464ad795ae2b7c2c78b709f7f1a5475f4ce1863a33827b2c5150a2626ea798c66100353a665f48339180138b66118fbe80e301c41094de98f5644841b18cce98cf34540d98c669b9b0b4c03980270a1214042fd86010b36150c84d834897f322b45068927141e379c4dc4bad8692215c580451785a614246f440998132145a211ce191f4a108a580c1ff1e2e0eaa57ccafd165e0acc4d34a8387220ea242bc69503563042151c17305460862421c62517591e0615482a70c320564234438f842620fc10a8bb9071e1e0241dc39b10233c5c0ff47bd9eca28e23b5caf916211bb67ea81fe8d73414c376828c83973f440e545d7841a215a208c5d5107d0efe1a4831707550a8610b81050239072e0d48c170bae1982067cc7b036634a2053cc7b044e319a039c02703a601cc05384a1022e1dec06783c91f4a418c0e58e2d04f61c8c11980db03fe))) (q (q (ReplayFast.packedGroup 6 0x16e21a8a348037006c0ea81d3004e1ec416781fb05ce008c251805b0f8a0c041e5829504f215c42c191571c323e9427085a30682026214ac7b1003607ec011805b079a3aec1e5830105ce1f1417281f3059e009c1518501119e15b478083e9004e0a8c2fb85010046128c17d81d503a613cc28183ab0d6e39bc42f84df052a2b7c3ec834b1d1a1dac87f861f1d7e0f8440e84591d7a269222cc17f08b22e0c1fa84c7132d207644e84c7113d1dae3b58ce71b02207404f8ca08f8b0b3c7ec405b8f6207ec32b805a8f6314ec3d8801b03aa074c013802303fe0c041e587c50b0615d4669828c8f8b0b542508dcf1c3242fc7d282a319de1d6c119827b02221f1473687e51cd11ec600d853b0cc9006e00d81d503a608ec11a857d0b0614ec09080790942009c8ab8e19217e3e94648875b023e05740c281ff0cbe1efc3d881f08a7319542df4533836a31da088c1f110f2215200dc945003607ec32b8efd1c45006e4a284a1004e006c29c81f70a0e13fc299887d1b7230f408887d517bd006e4a281d3004e2b5471185f70bfa1c4c4d0801b0cc22c024d0c5fd03fe0b544d04ad5928a15d44a284a103aa074c0138fa5192225146e78121068a34ea4d0c54703da2c024a2c53b0b7a016a04cc09907d5234e4bd842712f1233e2b685f70bfa3cc2227c5010c02113a3cbcfb30f2d21ee21a8ad48b3b07f46f641ef80aa07ba1f4c59d07d114962928ce0839f13bc0e748458caa21120e6c2cf1a2102e605c81cc907310943bc468f82ee1a3a210c79308411f0e218887a8f63065c467469782ee1a5a2f6c2bf0bd918b63e187b08c2f22147a245d7804e185a16cc2d9221914ae516842b1465138e27189a7135e10a44d0409982c605ac04c420f841e175a271c945086e10ac5bf44df842e3b6c10a40eb842e08540758e5c88eb193c21f84de845f11d4271822f1a05138e116822b1a1d11d669f8d4f046234021c7c07900ea00aa108c61b0c5905c60bf88c480b7016c23a838f02e20c041728bf282e311d4251838f0a16138c85f915d1b9e38640b8805b03e614ac41c8fdf044608441a38e1c90730d1c4418ea318c50e3e02d852b071e3bf223ac475004607540e9805b0a56009c0c28121023e01e4690875a88eb008c77e805a82e314ac11d838f1b9e016c13c8e1905ce008c251850b217e05c411c4257934e10bc5bb419388ea27cc15b893480b714ac02d88390756088c0c9865f1c3208ec01381d303fe3c5c16a852904ae401c437425785aa088c32f8e1904ae233c2a184a3175a0f5a41cc1930a56016c11d882500b616ac0e981d501ba3ef46de8fc716f2111441c88d3013e371466b419383fe14ac02d85090a02074c16a8121075614a478b834703263bb2417c435105d335e3c3894699a305fc8354b8386e62b0e21a842713412af604f89388423085c108821491a72e0c561452b8ef6373c70c818711a60b3c3408ebb157a008c25183471e8a14aa469c6650ef6061c6e788d3024201e4013811f02d605b408485531e9e088c37480dd0b562092469c665047509be13b826f11a5324673c812100f21d6a3c0cbb904250e3e332827f071d15266ac90711a150e3e3328c9103e6074c0ea81850ca2140416780270046128c1c7878102163d141a185488f0321a414a438f8f6e140c1c78e531cb90a5627988250f023f7c281861f052a1eaa661c03d199d3246142866495ab10e456a43e986360fa2471d0d31bd6238c15988a08ccb008c64884a30f0a016c332915d217e38640c38f451ca63e4c7788f2f07511aee35d88249923008c180866500b6061c5f9d15d03a60754013850315bd2f8e5b982c1132d14ae2d1852a9563027c4c049ab97e62f8c4c046658ef6016e1d6802300b645741a085fb8756183c0ff4171a2ba074c2718341110605940b58171055a13847d38c9080b7016c0ff45678f921b6a140c7871115016e16a850103a6009c01184a307562c0429489ab0bf619942b3900b051a0684248805b0f6e20941e082811ab6253e41c8ab1085e254241cc427086a253a140ce830502131c84645679602140c63482391ca639742b345fb894620e412985fb051932f60bb809f02561a3a658c0510bb9220e44183ac994324bc49983f51255025634a860f01292fe62d384390f792fce217843916552f8e21689788bf706645ea85fb0c0220e43308cbd17da168a53fca7f201a2a3218cc02706820c641d54b7993b2247c4e58ab913a907be0f781a691070d04441407380e60a32443c2d31f312136443884d1b5523765ce848317b12196013808f11ba2192581c2d104252bee05685f48f2f009c7f5879695b70af46c84a4f8566293a56ac42f16f1203e4078214939b084c2aa82ac80bf017c015429587ea0a524b7cad5069a2b6a4a6c61515f50ae658189af057225ba4a2cf89170920ee0bd8462905328ec5198437126520763018cd1194208946614819813e24723c0c8251486254455b8de711951dae45988b51172223c45485cd0c821662389c6031ce519c6499809f1171166e32a8c8a8a571194270850a821b120c723810c891700cc01c8c5c879f092c7e642a39b9e386424542819d0634f44904261903227e2053c2b11245028e2138435130d01ce2cd881c80b7006c2bb85588047029c142802300b6029c75d8e19087a0b9c17281d300e6) (ReplayFast.packedGroup 6 0x27a474789f713f627e42c782c8813301ec11c8183023a04147788e5310ba3e4c0fe80990946074c2ce83031f4e086c41b83d30c02373a181c02720f2397479c8e19092102660c1811d020a009c08380a103ae01ec11c8ef11ca6217404c8015038a374c26e4099830604740828027020e02840eb807b04723bc4729885d03ea069c0fc81fd0aa60c0c6f290791e72026424887ab1a2e43fc30f83e1074a1adc1b485170ed613d442d879b20ea0dc427c87871621145e11f8cc289eb345c3d580b3078e0dc475f43e18f560e6c3538369198502661818183023a0414013810701423bc4729885d03ea069c0fc8f4503fa41e479c849101320f845038ccd1b42439c87b43e1830604740838ef11ca621747a2807b03fa3ccc1cd8db306461dac23483c701660f846c14099830602645038d58813307f4799839b06461dac6ac8469077a10f404c44e3939a0a82247c0b31b2511f62448a9b206a13e44ff4423941a13e450843e19b42169c3de8ee909f21b5c51b89e31446286438b88d684bf35bc19f833318dd077e68f8d2706d23292059c333067e323c2b18c5281332814506825f124d01ee03d80db024101ee06d80b3079a44a4141856b0afa16d42db828b08fa01ec13183cb094a156c0c181fd1f26394c08e810709ba005400c83a50d6e02642b88e511ab602546de8ebf03bd026620e823f01310ef619f8c7e816b1ba406e40b388fa01ec1e684a5030607f40598233050a09ec1de8469060a1e1426e86190c423d1472982ab084602d476b8d5a816b07f41f08e19016a3b5c24743e1802607d40d384e3150204cc74283e1233e0fdc4cd44e383fa123e87f8bf9142210e4493442383fa3b5c6ac43bd81b611f40fe80b3050a197c03d827b04660f341e584a503063e4c7a28e53023a041c1de8a070846138c75f87551046069c35181e5054d108e0fe865f004e107420f84f50c46189404cc85301310ef61e68d8100f63e0472981fd08fa0f341e583bd083a45746c1837119690ef623e8570816711f42528585077a01ec1e6818301663d5c3c28eca816707f42528db90b0a123c7e990150ab6060c0fc828d00e60b4c08480b5023a059405985d91042281c28b90810992131c5ac84231e562632271c7bb09c62dd41fb8b6f20222da22eccd810f76138c2ec8ec51ecd176626285d88a2f281c2ed84c70a2d11f62ba81830b0607e4146810908f9176e5a78b6d07ee2e0228bc4c916a1108e5a583f316d501ee1e6851700f6394c1e58423083e10742ed81fd22ba0e5c7198d8488470f341d08517084601ec77881831ca6217408e810500920c042b887b5050a009c3ec86e915fe356a3dac517079a0e842b8842300f6394c7c981fd102a0a2c6dc8e23016a3afc3da48158a2e0f341d08571084601ec77881831ca621747c981fd051a16dc2da8a6f113e1ed62448d868847145c03d8e5306020f341e5818303fa108c20e915d004e221c3ec44238a2e21f4211845700f60c0413183cd0ab607f42b887b5102a0a2c44f81df83be28ac4ea89ff1fe228e20efd1091c921ce436e81df123e24d47c5892483bf077c4e5904b13b1077e74381de913f3bc40c18e5310ba047408388531d7d077e5018adb03bd1ed622b857100f63bc40c18e5310ba047408280491e8a3e4c3da8285004e1f6422b85710dd23a146ad47b588ae01ec2ad81fd1b72209405a8ebf19421ed451d81df146d21f62118457079a0f2c252851710fa15f41b98d8090fb01ec729887d0516161471384e31b0121f66c085711ef603746ac451780f615d428b4423830601ec08e81071ca63d1418083cd079612940fe887d113e0fd44678285004e1f642118b2116e62f8c2198d5a8847009c21183f5098e44244fc8a27143e366477548cf894a0f2c1e6807b060221f444f83f50b4a115c72981831e8a3e4c2ad81fd0b0a36e47138571016a3afc5118a27139e328416181de913f115c0c18e53023a041c0fe80270fb236042b88423884604d4443c08d012e075a43ec5a500f6145a213c435084e264a3e2c457086a234a244ca3109f228d2114c8b709f222ea08ac431086e28a2086c535106103b600d82290c9a0a4c33681fb07aa0e543e281f70a6a221c5be85d7051a04541e28025003e03b4061885d02320d2408684b5065108a60fd83d507ae0e7c3e2801b004e14f429a8887088a4604114840f03a23ecc2a184a71f8e13c446c8f231c2601ca114c8870a6a14f41eb83d5073e0cac2229181081e150c2448dd51c2208a2244c28d049e08a68a980dd04521222086c3491c8e2e84086906e90cb3afc3d583711a2d216e3038f8d1e151f161ea83d700360e7c29e8535094e09ec3e2809b03a2367443e885a8f8b07dc00d84a70a6a14f41ca839f07ae0f5443e827b05120f5400d823903ae43747d4847f0f8a0d2408c807500f2219243ece7b07763dc4222487b86c2333a43ccc8d19120da462840f99e9203e2437c5a919752186219909290632c0c437445f918a117c465481d8a520eaa3cec79d18e5204e1ea8441046e43741e247c590623be23d8c0750fb11dae30d8b7082e305c4548405b99ca016c49a457190f6268c4d4842d1339116615386e910c10fa682a888a853b04a414e43739e9a26bc21a8b84859f10d46c783f51026266a151c4330872254214ac17f06e502662a184bb0f25)) (q (ReplayFast.packedGroup 6 0x5b40af803d02391f462a080e30d7b0f6c5a542d181c20d1c7c940e185a203843558bde81c33f5c5f480e117aa00dc60084d189a20ce479d42d181c22fa404d82d505a21f447e286bc96973eec7cd4b458bf217fc3304b418c8e346a58ecc99067e37ba425c043163a16a44254b1d867e1e7a425ce6110952c4e45481fd13dd212e0d9884a96070e147194b01898e28423dec7bd14210f8607183e08d0f1a1c2b04ae982f2159256fc0db06560b74426496d9246359c4b6434380a60d0c388425184a2305a0f1c51503c5182e2418f1503591386248857709c2182a187c045066a0c3a54dc4771f5e03541e3913d0fb9286606b8fb284cf042c419826691b314d41d648d7804e236240ac0c1102918be19a862e90bb193c54d462b8c56235a2d1c0db10b9148e1a28a18817702ec881412f825e36ba282c5050b4502e629180b895b7060403d8cd0907b05fc41e4ad5843a35d2562ce1f1d51083e0138c5e832f065c10741c7804e071a42fc2d110bd099e03d8266958710f48214a9b8ba642e2543c15119b511a60c3843d08d129be094868e87db216c50189d9057a24d21f5c3ed07d612d41924a5394a619043218b0a94a72d443248b0e943f3e5c6ef4a19870a40a23cace270f29273e5a084f9168906560da8194939b00ec87149c9807a1c42038ce11101e3c3c03849af808a3edc7ce45258a4a10e421989888a4b383c5a940978a4a2fb202bcee51e2e015c04b49a58d020eb2413c523104d268e13b826b15c5268663e8f06922b01ec0ff4809922a2a945448809153d267e03d914e90df337c6a0455190de32d2126c551049925de11d8945845e209247bcffd045d23664318e5c8d97188c30d86610d95235e30d824f1061234e72d91891c35233e47f88f707ea23ea44fc2631009221e0a080f690fb035c098487980a23f9a42ec3470bb9216e42d82c30582272a42dc91f057e2492429d17b0efd211e1c28348904f1744789482380f6006a313c1d10c4d143630d850c904335141b08d4c902b025c30748138742006a3c7c5b122fd093612689e488a338447bd8f4a85e30bc422840ed83fa03b229cc539231e1e3a400c3451dc91eee72685f2869b0d3476447b58c7213e47b447a38a2620023b0c7610db61a0c384903901911dae3b5864520b51dae518863f146506f626d81bc8d7b30e435e8ba88eb7160c14943f187e2376a0eecb1314a62ba458e81dd12ed187630e8cfc87e30fc48348ddc822b1d6c4978a3514420eec08a475b8eb610dc2158a27077628ba3adc92b126a0eec37c47559c0a031a1f8c36d06d633d20d7c43d07761e8c234862320b101f600b801f00f9030e02680c282d7183c1c8816502ba05ac1f881ae8ea30b2c1638ac48a4b14943c946e99ca6061c0238399030e3d1419146cb84a606a2355c53b0045051e0bb809f028d197e41389da8c031804310c9ed142e26fc8338a288c03439c4f489b713ee211c4fd44d989922e1a24ec4d90939178638683b48bb70d946e844118c9614ac208888c8bb3458c26e45a38946008a2cecac304ad158e6df833f1909153e2a885e10a8515261f284b50a9e168a299c85b0a57187431286068a2f041408f44f584b2378c78344ed894e322a247c64f0c0d11f67da81b3207e033a227c4b1064d0efe3a88f7506510a8e15182bd077d10866cd8878854b14ac49941678c06113a049c09302ce13b415243e98b4e249c4c684c713150f8654386aa874b055c6f843978a66352a181c1ed17fd0a8e857897280f7035c03d40b3854602ca167c36b133d01ee06d807b02410266505809916a101ee06d807a85370adc36541f5882a348a0c1c33f18d903f606e90fe812f3b940f88f17212d01ee131807b030607f4020811d1e8a3e4c7298109004607d40fc8c17059e0a2401381d705361f640e28097072e0e8407e8e9d21fd025e0c1807b0082009c3ec81fd0046075c0e280971e8a0b3c14d8289023a04247c98e5303ea305c0fc8303150204cc742861f20760fe480f839b15fd0b3e0c1811d021207e40fe807b004604147a28041051a009c0eb87d9012e071416780dd060733246ae42cf8aea11fc446429b8b0608e440983d684b70fe430f407b81b601ea0cac5b11be101ee03d812082af125c24a8d8a8167255c21a8aba8143368476140998996131c5a7407b81b63bc40c18e5310ba04740828027020e02840fc809903ea069c03d81fd1de2394c42e828d1bc24174013811d020a3e4c13180b309e6128c0e98df909c60ab470c915d0f6e037421090ff13a227244e5891f13b217342178dac81673bc4729885d051a3784013811d1f26075c0db888d02ae071405983010aa5055e3c080dd0f6e43fc49089c91396275448f87cd0536274c2e38f3313b102ce7788e5310ba0a346f0905d004e04740838f4504c607141558c610aa60a84708864b0caa120c19380b321fe123c30f40b392c202cc2a48e6281330a2406d8263013103f65408157194203f41b982cf087228d207ec3e913fa28c450b848901f9055e23e8dc08133060c08e8105004e041c0508ef103f207d4729885d1e8a01ec0fe823901320bfc180839707421f640ab81d30eb60c0c7e4915d04b6086a0abc239004e02840d381fd03ae06dc0ca86a7038a0f4c10d8425090610840ab82c98f56345c1b48cce82af055c3c389ff13b6) (ReplayFast.packedGroup 6 0x1ec48842ef828603541e58e5682870bbc09f832f0876309c610833f171e30941958333183a050c27283850a4610641d38357096a06bc30c87de88770bbc6128371065d0bbe09f832f01aa11342248545184e10ec60f80830b0a418c01184d718360bbc37b8c210e3a16c457345858a8a14ec6134545827e0cbc439843b88762e3c1958545183a0ccc6104545870a014c2ed443b867e308209fc13f17d50e6e2268449087a261c59d839b013e23e20a1c367183d04fe06a84a5065e3eac0a18341027e0f341e5843b17162e445ca8fb91f6110ee21d822d185a11d689a8c2a845b08b418886f1226e30fa21dc02f01aa1294224844b088e2f3c5e48bd1179a08b438a85450de211bc29f8bc30e3a1ca40ca83fb08762f142d285e30466161209fc0d5079a0cbc06a83cb027d050e06a84a5079a13741e5801908ea04fe09f8bd10286340a2a2c44d089203943a28bc9047e0d9c5e5413f827e311489a8c4088eb03541e684a5089a11242258447130626244c289870c360c7411f8876865f0cbc5cd43318a8a03947f4432f86622ec4373871d065e2e8c225844706720ff2198c32f174600e41988bb087ff1b9c198c33910050cbe06a83cb094a2ebc5d88fab17120cfc89a416f865e03de23a816e81ab1d0419880f7176e035460a83ff175e0f1c5d88bb306ca2eac11f86a1174d0cc660180d506620f1c06a80f7109208fc5fb8c0f06ca3022424cc150d422fc2198c8491806305419887190e1a44ec5fe484987a6035460a83ff187e2e5435083471f562a6c61543ff982a44ec387871b1806112c22385a907fd0cc62258447120d08b6226844b1e6d03561eb8beb1216305406a822d172e00cc5e7890f067a3abc4248c3f0dc210341bb8e4306620e14616422d982a035443a8b8b007208b243ac8751829035648580d510ba0ce4487c0f7188e0d8461940d581ee243c623890b01aa0d843cb8c32921f243c07b8bd313260d845e5499390ba242a487cc150896111c7fa884892171d0460a8ba3173600e41168bb090eb112c2238f9f06763fd242ec0d30f2d1d063a0836f182a1d0443a8beb10ba0f1c485890f188a08fc3508c2e921f0dc43a0490b86e230d2483c5a9067e0fea42ec87517ee2fac3a0823f120e21743ee83d30896111c2208b6e90bb08fc42e861b9be6186c0d7485d81ee21743a0844d0896242c5af84f90a3e2d72485c44b07320e6c4c9890f09f2242a4c9c44b013e266c27c8996920f1134224844b088e2e4c5b48b5b0736241c04f8992972708fc3ee4b6f96de265427c809f22892b9e225844707fd21d61b48740895f113422584ae90e70da41b78c1e8d43112c22383330d410c46226844b088e0cd4022831106191d3e1dd8b3a8e8303dc607471f8de21c74225844707f91b8e1958fb08d4316a443a8fb0845b112c223822c89472e4c1b38b98893f127c3a08e4b0dc611c4350416b8672311204bcae7012e104c3c9840f097205aa23ac74f1f6108b619c88730e8103de8a08c1500f6006c23a84a317ca14ec0118c0317c208b42d68bbd0896111c09e83ff0e3e03da251c449094613741e3802d17ca2ef45fe823107c111d623a914118120d9c5fb44758036075423a8c09173e0db45f544758946137400a91690a760eb423a915c8ee30cbc7d845db874e09a42328a7086631134225804506620c320b5c77102d50b3e16785db1bb92e066a0836f1a991ec6009801d0f61244e0be8912817b009c05e81c10aa605ca420cb8110dd042e08588411c712ee60bb87c290d70e4c1a2886a975b156c89f462d9e2a36dc3168c0a975318e477d4ba180b229725c6c5d11d2d2e1675a84bb09c126966088830853304a414c48118a760ea40e989a510212e0e5bc8ca8934b07ec4d24b8184ce2de41b78b7d8362349a5bcc1b11949099e6a6836f19510386070826684a3038412844e181c2138243fc0e110fd025e07080969103038444048d381c2234a374c0e10dd110460708410889f0384227424d81c209320b5c0e102d5153e070854e86070384181478181c21e025bbc0e11c592dd60708ef896e703846be421981c208625b8c0e11ca12db60708bb889d303842744b6b81c2386a5a5c0e11b292b9e0708bec950b03846144a7181c22a1252ec0e11809271e07089c6949f038460b405981c2016222ac0e108a9011e070804689630384258408f81c2023a41fc0e1107d20de0708836906b038441a483381c220ca2a3c0e10a8d20b6070882c9057038441548d581c22352074c0e101d11dd607087748d37038434d454381c2150a0b9c0e102e5258e00d81d68fbf3d541dd87de92b3014c7f3493b886e05ec7a88e3d1d6d03ae0758e828ec305f428980af0ec21dfa49bc955157226da050c0a11b4227d240ec0e11102430a2c0c56f0b0212423c7c6a71f8d147e32c846888330e14190434381c200f41a38fab0abe20ac23c84a506ba308c20c42d5926e28fa169c0af015a24ec5278ae685a301ec89e422b813e249a10fc21f045633fa15fc2bf05a229c41608a7885a30b0c15e8acc857f25644a182bf12c50526217814882db1e3c8c38d48814b038401f80a482bf147c40e40e181c23e4c01e82d101c233040b68c1302be0b440708bd505a60b541a18c011f2a2fbc2d4833314ba283a0b6cc13171a2f540d98bbb18020cfc425415f81c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec38283258136364c87f84691ec10c860fe8321073e0c7409043218dde396c29a859303aa16f410881fd004e0c84196834900760c92196c5bd0dde164c72d853503aa07f4013803f064b13ec3cc43218a6a08440fe83a702423274861431d8abe430a18dc5e70d0e449a189c283034d06960fb81a680ab01540d2816f07210c463218912855f190450f423d8a7a0d040fe809b0a6a08441a28395073e0abc00d8fb31fd607ec7c3831303ee07441318e5304f60c4441b8239047a10942c1831b21fe3a1457f88e31b462b6c1698ab486372a046748f7f1e3624944fb8f5f140508f60fe8211068a0d041ca839f055e006c7d98feb0a6a14f40fd8f87062609ec0e88e53062220dc11c8583068a0d041cf82af03fa07440fd8f8704220e5400d8fb31fd614d429e83131ca60c4413d81f704c6026c11e90ff1d7e3a1457f88e31b46363c1698912847b2a046ad837307a235642a48115047a0fd46d2431186220a9a189c28d02120efc3158835047a150c2ea85df0ae2111475f83ed0bdd0c4611980ec861b21ec88042af868a0482108c65303fa0c341578f81042216e2185c83704710abe186865303fa0abc108cfb304210abe29a85d703fa0c344ac8653004e16e42bc82af0b7638547f5830b0dd20e9a185c399063a1e82157c6530b7215f429a8543047a07ec0ea85d7061a3e1c157895904c60c2c35181fd1f66037419290ff19060e646d8430b81ba43fc6418db1087a0c2a186c39f072a0d041a2832b0a6a075432985a503fa14b47d98feb03a207ec7c391830bae08f42a186eb0afa15e4186831b0f4210147e386f301ba43fc2f7840f09a61d0c38683b8861b009c2c3879301ba11142b88d5a861704cc2f742ef8a6a150a157c6ef2316048211ec4e9160508b619c833f1919060e19c81828423188c2ca844e83b713f430241138226318a0cfc04d072105be2a1879316e105ae6d38d82828729045528a990fc22a72053c921014e249415b89e8814f0af4053413f963e2c1c59140f786ce0dc464a40d78cc238d206ace051ed9025e46581db148500860ec80210cc50016002869880b3001439d403780863f0a00cc0590359002e12687b6800b300c002833900150016002800b0072112c22383fd0e3a0ffa005c0050016006406a8037183a1294182832b079611d2024c1851e8900de5f58019006e0352002c00b003203540028bc7179200de25283410609001600c80d7000a03541e4803700362f4c1b58bd0806f01245c5833b00162f2400283af089a112c04b80371671025e0248b8b0676001422684490e9e002c5e48005075e00de1c28bcb06be00da024c00b1792273400c40058892112c2238bcd067201241fe80050bc21c62024c44b088e0ff4224844b0e321c7438686e7076611bc17e400b977a05bc0058c2106661c7c7d8403781aa2f341e48bd08017002c06a84a5060a0062005c34701aa002c1e58c3f06222e52005c01901aa0ebc0058037094a0c145e78fab065608b45cb4037801600dc610400b806e112c223800b0e1e11b438d84af012e306402483fc812f002c387846d0032035425286e30609012600c832b066a21e45c7400b806e1134224844b225a0cc41da83b30016037c238853f06261bd4378866f0e3a0ccc06a844b088e0fec5e38bc3094a3eac2d88b8b178a01241198b9d047a067c5e04037889a11242258037065a025c1da83b3000a05aa04bc44d08961c3c334846d0dce0c2c186846b201d00de01b912d179d00de387846d0ee1006600c8097028600dc0b78bce806f03dc04b8143065e006401b844d0892112c196813f076a0ecc0b5c00b08de3f6c186413f8032025c0a1832d065e00dc226844b0e1e19a423686e71ec60c2a07bc0970286035409f83c9003205bc5e6409781ee04fc04b846708ca006417d838503ea09a402384b110d629c20a1cc2d0032050c04b832f02d60e8400d836f186105ae04b813f07360cba0a1c339003104fe1978019027e0db45e8413f827e025c1d082ee827f03dc04b801901aa04fc272814302d605bc6178385064206bc7e4416b80320db419740f784220cbc00c80f706c60dbc61d809710260ce41cd40f7865e00641b18c32812f025c21d832e818b01ec1d64097818a05ac00c832f01aa112c223836306de027c07b81fd004e10644848395012e0abc47d40f7865e031404f801906de112c223807b083203dc48440c5888e03141f5c07b113503161978019088e0dbc22689910896265406283eb01ef0eb4195801b062a2f4c07b8c3087d70cbc00c836f06c6111c3e0844d1322112c4ca816b01aa0e544c482af012f1474250853709fe025a0b5c019065e111c1f581fd08320e54251841b02d62622251c32f03fa10641ca8019088e23ec0b5c36d02d5106e04f832e883311342238991013e24121f5c07b075a0bbe00d813e855f30ec1c28c31065a311a108c019065e0d8c1b68c34828712842fe85370a1504fe00c832f06de0db46244019865e04fc0a1821100320cac06a84a5079a1e141e582ef055e395a177c32b067e0ccc5c884190945084606a84a506560f343c28b97188a0d9c19b8c33047e30b200cc32f0896111c00c8995013e01ec484401982860354252813f0656137400c8013079a0f2c19782ef0c46084421d841f0836058c1a983ea88771124223899d013e) (ReplayFast.packedGroup 6 0x24ac75a8e5683b715d41e983c100f6174c325857507f622642c981db0b7a0a2c33245d79dd2412477145bb8c762a1c7ae45b3838220cc4b145ad89962cba26cc4d916b116ae21c904b05822aaa2cfc3ab12ba0eb22c6c0270f61161e1e387dc840b05f42b286d70eda1b0c32185b30ab608e4100902102a6244a080c205020240822c2c4c7157d151603d801b089106060c0817f11e1146e28d8c0a81a7034c40e425182c6094229fc5930b7d119600a846487cb191c1f243fb8aea0fea299c501104d0c6618c83ac8a07009c29942ed85da26ba05ac21d016913fe16b8ac489eb2df46a642f7821213d20c1c18311c109661048258827b04f45c142118422353a0d8cd01036233ea152c07b139622944ec817d0c7a0fb448f82e1035f10e42b3411b854a28ec08d8a33035e07ec4998a370e4620941618639023628cc499807b117205dc0d7865d08d228b427c86710d650bd67048ed4835f046c519877b035d0a9608d877b146506be281811b14660e7c50082a5143607f445c8671023628cc32c8a0f03ee270c796867b0e060bd45608a25035e28b2152c11b073228ca08dc457023620a451d8933054a27c417b84ff146e14fc0fc88b88a7f171c09482bb1d9a408c04d84f30d9a06dc0eb44ff83f60bde5008457023620a451d82f712650a9622b811b105228ec49982a505ee2802152c2a51386115c08d88290fe21fb40fc88b9096207ec51b42a5823607cc0fb8502823724cc22b853f0ed6151403d88b909fe28042c28a950e0e05640b18a2d054a3a443c3873304c6380c06c80610235161627f853f122913fe03d88b90a7e13fc51b45499d723dba2a2c9f10a7e28dc2a28a0103f222e427fc9330ff613fa2a2c93302520acc2a2807b1171151622b853f0ed6336c499453f926607f445c81fb1402192429f89f105661f3a29fc1fb1402192428381fd117224cc33685d50b0635844128441057a28b429bc12b19b5148e21d873e8a37167c31645198ba611043e3450b8c764352281ca371476280449982c102f210e427c8e091dfd13fe0f989c289fb168c0278e7889f70d1c7d585a3074e157c23c84a5186e014a277c82309cb14ec0624465804a022c42a4269870a0e9c0fa826908ce11940238a7089af13e45d444d189321342269cbbf19c512c62c68ea4895f05e40be88908947211c3bc44758f2a38aa1dcc0dd01b706fc0eb40358ca637da016cc9b08ea37d41a38035193611d40168cc10b7900d664d84751bea0d1c64d84751bea3eac2bc80db1bea134c25183b907a60eb47008443227e462c25784b1006a358c19983db139d036e06d8df489a7326c23a85031be9128e64d84751bea0ee41e3834701b6124e89483ac8773326c23a8df507721464251802714ed00d665c80351a190ee66fa8c9b08ea07f4296802d0b4a0d1c388913d02323eac1a1849300a60e9c22b84af1ac60ccc25583b88963342401a8cb2895f32bc01a8d0688bf232c22f83f3118d128e0fe851b068e32c489e87ae88eb32b401a8d0488e318f48a8885088df0cfc3ae419f822e046406d819f0286354418e8d5d03ae32ac1b683691ab6355422cc6a709de2dda0cfc1430d5633da0a1cfad00f6067c1a383a708b20d1c08c8027007a157c2a980a50a063cfc2d18775009a01f4168819f075214d429e851f001604e4438823903ee35646a9833302862522236cfad0b79116601e834709ba1294226419f868e1e14252844d08b200f40cf846b823201ec1a14459870e140c01e871101b63ecc6ae8cab06d23552226c23b0b5616f44a2444b8a762102110cd031a7e088469a44498d02196c062419f8e22014e029819e844f089c41244479b520ce46a8416f867e05ba1b3c5f706cd10ee03a807910c5082e105823888372b6c33f897a88331df43d3440f847a0d22201cd3d047220921ffc03920650ff60c38f4487f7192c14943e58c8618f45c34161837e267a025c04b066a05843cf400b843a002c11743bfa0823afa1dec4b106910ece78783e51c2909be78f826f07650ee626687470805070e0e181fe876722e4478826b11b5003e0078ca9068e3e041d0c5bd02da25da007c00f0a0635341e383711a95003e04d85031f5612946a78d471a9a0e8411f8d43001e35221d0cd4d1a8a0da4654439b83da1fca1b3c5fd0a850d8e324863b1b750d7e2fc85ff0a850cee720911a8663185476a432f87ea3db2196c09f12250c963218321815e244a17cc15905f10c4e2d68cdc842306c469441d5830a042480d41a989561af20b7c1b3109502fe59884f9165902de3aa8bfa80ab084432981fd0e0a07dc29a81d103f60c8402a80bf02de37546f08cf910be20fc0d48399016e0e4409881d50f6e20220eac797207506a61d3831d064a03741de8d5882df01540ea88e8817f015419081d103aa084432981fd103a0d2417f85b902623c8a02ac32103f6074429a87050422194c0fe85750a8e271c02a8395073e331c0138fb31fd620741a4803f07960f3409a85711ab60fb406e8ebf173a116202ac211064214d402a87af03ee07f47d9831280ab3e04190857504c607ec29a81f70e0a0844329832d0732015405f8fe72076034205fcc9d0b6a009c05f83910af205ba02acc9d0b6a009c71a81a90af20152196c1f703fa0cb47d98e34865b08447c081fd063a40ec1d386530aea)) (q (ReplayFast.packedGroup 6 0x291c1e6802311d200b2078c1f7188500b60138a47079a03c4329802300aa0a0c1e38de1005a0d041a3830105fe394c7788c8b01e618140e481d681e707dc67c402d80f6291c14483cd01e2194c8898de1004600b41cc882d030e0f1c141828b0f6e0a940798e5305562e8407e40f38f6e01541a1814319620afc6c98bdb03ee0b54199819b1ae2365c1b48cbe805b01ec5238289079a03c402a802d0ca6444c1e3828b04c610943db82a50f4a117c0348445080a454c06e86a3064e321c1f08c8081e3291c31e846b0c7a0f1c5238de10d5601ec0138e5301e6056c0c380f1075a0eac1d2847d047e291c01188e8847f01ec1d583ad0c7a37841e38559047e291c013844505fe148424881a3133d11f65b5864b088a0c047d043a59bc20a2c144802304c610943db847d091d03ce5238289051637840118263084a01ec07983ab0f6e123c1d2847d933e0edc44680fc874b378408e81070d562dac325807b0c7a08fc07983ab075a009c18087d901761112079ca4705063784729863d047e008c03d85a50caa03cc0988ba11a723ed4016847d074918f635584af0f6e03ca0b2c07b02ca3bc41a3803d105512be03d8883075a0d1c77840f3884a291c01182890516378417d888d04c6008c247807b004e1af42578947152623140bb80f314f613241558a890876394a257c263095e18f417186db0d7e254c46682c10f911afe13184af0c7a0b8c36d86ff004613e41bd82f501360ee40ff46bd80f6255c55f88d1152e2d0404f87610db6214c7178aad00d20e4c6c9448f80f6006c35e88a51396247c55c848f13b11af660389d28d570f3482e4623804a00543114067929a019a351c0dd1a051a86195826984d240ea34dc50921e11a6627c8b368d0f101483e86f9085624d22a7c54f047119c61b48c928913006c27c84890f0e280a262c4c50992046a103c0e5040d19be04f89508397092c17282e7039519961e582388cc735dc6c38369196d196e06e884c86cf0d9c8ab455f80fa20ac2af81388c5b153c0eb462b970232a2311c1c110a9186e02d9110875301ec1d44617887a44a2302c02700be154c07845fd8cb239c22f7c7c90fdd17860be817911390ffe1ff8d048b5f3ad434d430b86160a32070c18701c1141621a8cd487e318ec2198ab48777027c2d5432781ba050a011c4ef0ef614ec011915d0a0a13bc0c3882300f6386485f84dd110a185c7788013064e2a0a1dbc1bf1e2d0cc61358760855f1e1c497424d820a03c2118c9d3114a0abc4d842099f5e1cfc54242058466213a03bc2e50499006e03b85ef1462006c51c893100f622dc0f989c102cf02b47ae40779262006c51c807713fd05160df8db680ef17bc7938a30803701dc3d9801a80ef006c2ba802711d2059c28285011b19006e03d88b70bde28c40bf876b00363a9c4ff8077084a3c6c23090fd0e72146c36e90451c3d01de00d8583040a01ec0a2401b840a24c42f7876b13aa006c03b820900f622dc518817f00b6027c198420980f60adc1f889ee80ef006c03d89310bde1dac08d88b7146205fc21284411456027c230812b0e621ccc1db8cdb20fe1db470182310b5e288c1dd80d8803724c42f78a3113fe0af403b801b084a415200dc9ff0bde28c403d820512620af403b86df0db61cd408d801b0c1a3ad42ad83dd14463c642f08a2a840b01ec45b811b0bde28c450683f900b617f4753858313fe08e4498809f1e3643f410489e3208a08122fec9d50bfa098c03b8efd13fd17f64ea85ef00f6046c5188a0d07f222dc498809f1d0e27fc0f982af138117be02d877b126228e42f786050bfa28aa302c07b116e027c4ff8029147117f603d85ef13fe22dc2fe89ef0e0e07fa2fec09f101917be2f7872313a917be03d88b703e62704056865d1ce21dec8658425147228ac1618cbc8bdb016c3c3407784c609cc132811b00ee278a2f0c17908561afa2acc5910ab1176e58782c11319164e1fc82af815a0aba17bc2f71f1d141e1fc8bd6808f04e4023441f88721f221f8c01b22dd0f068d380d887770184024433188c23c3466d42eb858616ea167c1b5036609220edc17701e7027c26b405b80f603cc0ed8935085a016c49641db81e610e42178a2f00b703cc02d842503b624d475d888f124a05f489481870a3e046c49884f9059e3e443c687a312520e4c2628926859f249448f885b066217b20edc0f300b6109421c88bb059e276475d8a032252147c08d8a3904e6076a167c0f300b6432c07984391176016c2128a032252061c28f811b1f2228e466581db8ec228741c984c51421051600d860c81e71dec16781db13fa0eec2128ce700f622d404f85d30fce1f8c1a8811b0c860f041f88d611206183475a8a3113a63d6c2ad8f191f0a214c5108151015202ac00482eb028a3fb4079848c87e3006c28383ac8783174c212835113fa050487d82bd22a6274c104858312060b646808e7d0cc9076e167877b084a339c03d85d303b6046c0fd866b1462006c262809887770b3c3bd892e859f33c421a842503b60b3c1dd8823083d0eee28382cf884a33c42e98d61084a115c678843500f6076c2c9892707820eec650860d07960fc4167808d2186211c1d54593886a109467881db0b4d107e2d389268783208c30685d3083e05640b1811f04c6208c0ed811b00f6223c0bf855b189e) (ReplayFast.packedGroup 6 0xe9c091c18704ba048a051c2150f0e10940fc853b004e087c551864d0145087e10a8787084a07e429d8eb48147150c2e980a2842b0b5c1318ee100b907e60fc807b0c92059c793845705ae01740ad878721ce0fd44338f3d130907e60fc826300f619240b38f2708ae3b8416b82bf04d6256a0fcc07b0c92207c0b3c167120106d60fb8a58835326340e48b3e82cf06a4508816704c609c40b4914b1549059e0be8166835305f416b805d02cf0b8c36d8683131e027c79681f714bd059624a8d5c81eb15340fc827f214201f41504083818a085407a8b0d1316020c5a480e58862039207ac1b501062d244c59129084a110c5ab80e5161a07e40b2809f11f903960bc80290bae0b041b48f208107039421e91292196020c58640e5969e03d45ab816701ca16ec4c540f581ea2c340cac5d3088205be33580231df9059e07a8b0d02ce2d5c22085d30a3219ac4c58aa100460adc1748af502b2074c156416781ea2c340728b4f131607cc0b38a5a81eb0b5c07a879b0882174c1a8808281eb2d3c3e6898a81cb01ec47e4083843e262a040c53b03fe008c2a2404b8286012c6ae80230241012e6ac814318d60cfc04083cd009602042528305053d02060408d571abe15046ac814318d6340c18f80e30352354a040c08107960c7a040c3cb1aa6356424a814318d6340c01881951a7e0f1c6ad8335009613cc6af82a90c1a1e242f2816f16b234d468c914b109d012e2798d59028631ac24a80f5195600bc19383411aa6065403d8d3f067a1a94357832d0a5a0204199814318d632ac0178d5907b6012c0eb81ff039634d46ec819101ca355404182ec809735640a18c6b1a3243fc0258d0281030764040819d1a56079468c433d864e050c1a08d531ab231ac333915f06670f1c6ab432d8682354c19384ab092a0cac3a484cd079a0aa2193c0f5053f0a7c65540f586560d046a983271ab635640a18c6b1a0600c41968d5f0796355c07183db22be18bc37a86f10d1619a407a842b07690cb66ac8495028631ac6818031032a34fc6ad855b0b5217940b7878907a6346469a80ef0aae092c42781d1021e08741e2856107b244ac3b14327895635640a18c6b079a357c1e38d030fa2355a18fcd5f1ab2050c6358d03089a05bc3c48d191c8a34d214fc3711ab5086608c887f053e086218ec14315bd0afe50589f519e636cc78d42ab91ee013a0adcb0f02b62d42143c3f9016d05a6236828704ba194c29f85bd02d207f41d3802705f201f42bc8474850f09741d386ef0b7a462c1e486530a7e16f401382870a421e62143c6d50889097627e839f03fa0c7412e8790817707f402e80bb04dd09760fe839f07321a9c18e82518a7635e211fc2e7050a09fc418422b9f8e1112110c8ab1e3622d210fc2d7043e2d3c3e68435057a0acc3cd878715422bd428d87ea843f006c03d88fd20e62d5413b821f02a20cb210fc07b11fa027c0bc85ab042b1dec5ab41c9813e275a0dad0cb031606d47998b56836b2d244c58b5503f223f40da8723154106d631b82c30aba027c5dc409384a2024c0b941658d0204ac2e2843903f223f40bb872305162a845aa82c304b905860bc862881e701ec02e81c9075901760b287eb1e3a098c079874d042a16840fe8161021214ec7a38e7900ba0e1418f812114a6168c7f381b510723f02079c1fd02ca05840e485f100c203cc13b8a0b140e08ac05b40f39e3a1fac08482630be21ee40e481650a762d440ad8b590c9a160c481844101e6312a10ac9eb04ee2bda0e4c7eb0212098c73c41b5924e09dc4c641658fd604241318e7903fa2394585817f14a62c3c0b28b0708c61ccc70189f5036a25ca0cdc0ad033506d60da80d882cb1fac1318164833707dc5284165a09a3e1c7a44161915a09dc47f415b8bb63bd44c641318a3e2c2207ec17702fa25ca068c413088902fe22d80bd867a372a05dc78d013e134a027c221043e34041128d32806b01ec1d5402d80f600b400f8492805b00d41458289004600b400f912900f6013c6f0905d21f202ec01187b703fe02cc1dc8d5a817701ec09884ae809f01ec00f803506820d1c4cf804f023a04142db85b51ca60cac1458289004644a417d80270b4a0c041d585fb0a4e1f6405e834b026213a403f80bb07721e642b88b730952361c65b828f092a02fc2668743000e06f469740bf8a5e13e40ad8adb1e3602fa027c5b5113100d601a81210b1a168a01ac07b023e048402785dc805b007c0b28ec1005a16f41448ed8805b3b042be8e5e803f007c0ae8164803f03445238289005a0a0c03d8027003e279472f848708f60a1c82e8c8b1f56166c22284af006a04741d6830106aa1b1200fc01f079a03f205fc0bf08c21cbc37d837502c22ac4479416189f225f42dd88ee82b726a404f891881fb291c06881591bc20584156401f81a2291c144802d05060a2c0118263084a084c10a8781003e120c1438119030e2f6406e90ff09123572068c0fd002e0f340168653148e0a2401185b90b22007c2d18105004a0a0c3f280d1072a056c208844482b7291c144802d1bc20a0c40786a709bd043678d82db125e28d40d788b481a30f346f0802d148e0a2482e8b6b0b463bc41418e1120a60a2c01183a7089e13741c8847906ba0fec131825f01a103f6329802d148e0a0c144810c81e701ec3bd84fa805b))) (q (q (ReplayFast.packedGroup 6 0x245406982e51e89117e0f9845f03a2034c14683c30ae615a47788695004207c222fc0e10112117a1c7c0a310d90e06492838113f5024e2d48d8880f701ec0494027804e0e3a0b3c07b02cd043603d810c844301ec110448780f6178223ec07b0abd11d60138522830301ec0c0447180f616ca236c0270b01017e013805e88bf01ec2cf445d804e13b220dc07b083510ee013843a838701ec0e1445b80f62042227c0271709113601389a482bf01ec0af442f804e1382213c0271341104e03d8626882301ec467407d80f601f2205c0270a71030e03d80c2845301ec114417180f605c209ac0270269102603d8882863301ec18c4073804e01ca200c07b1cfd0fee013884287c301ec37643dd80f62baa137c07b04dd0f1e0138f00876b01ec7d143af80f63ef21d6c07b11c50eae01387d8874b01ec33f415580f6055216ec07b05b90e6e03d889286cf01ec8434355804e1ada1a8c0270d690d0e0138576867b009c2a9433580f62342199c07b11890cb603d88ca8057009c015432780f622c218fc07b11450c2603d88a4860b01ec45342ff80f6223a17bc07b11550bb603d88a885d301ec45e42db80f622ba15fc07b11cd0ad603d8916856701ec47242a980f62402150c07b11590a7e03d890c853301ec477429380f62332140c07b116909d603d88fe84e701ec461423180f6224210fc07b117507fe03d889483fb01ec48d41f980f623020f7c07b11d9077603d88f083a701ec45041b180f623ca0bac07b119104fe03d88b2822701ec4754029942a24a450e802913ed04268ac8132816f1a1c51786f91451021611990148103050c426403998d6050c68180b7021234fc6ae8d5100720ce42688d191a06050c6a8803909320bf43708007004e074c0408d2b03b2044c0d0854b010a3552089c08103d60e6c028853b035a1efc25b8366810301ec04040b7816e04260118d5c816f340c63581431aae34fc2d88d51093200e42688d1906720bf4373871d19da10046a983d91001029603d915a8127079436581ff04f20b9417381ef0966024a04bd027034d0226326853b012e0e540fb80a5084a026c0fe8089079a3fac7d9866d03f601540898109052614ac11e82ff0a0602dc41a87b7104a1b9413b87870c8625ac4658f051485044e1cf8096821314ec32680a5011207f404b8395047a3ecc2d18055079a07ec33681f7084a048413182930a1a3d1c31082810c01022604b839503ee0294212809b03fa14b4084811301a6430c12e808b011207ec72e8055023633a456d864108c21ccc70182b5111e2c4c45582b30441044e084803b0c9a025c19581f7014a178c0fe8feb1f66034c3cb90c30116235c08982f719b202dc41a41138a7614b40d8886f09ea00e424e4109881e025e0528443012d02de06b81a70bf231a204bc1fd1f66025c2c1823b0b0619b40fe864d03f6015446c8feb04f60c2a04bcfe7014a11040fe81fb00aa04240fb80a5084a026c04b813f0296106c05b817504ea27f408988aa82eb2cbc08988f0829709c4139811a827f20940a5827713a60fe4118409783fa07ec02a810903ee0294212809b027e20940a587870c86025a0a5c41b1522251c08988c4827f07f40fd8055021207dc05284250136052c09f88ab099623c209fc1fd0136042402a81fb014a10940fb814b016e106c08985ad13f9044e089811b0b2626da089c069018e19ec70187210e66117423083f907e61844594813f0256102408983af0d7102de4bf892512f622541fc8069016d052e3c3814b125e24f444d89a700d22bea0a5c7870cfe0af416d86db0d2238bc0a5812b122104260fe8fb31fce14ec32681fd014601547f588d903f604844368cc50b060c2a052c53b1ac2174c75a81fd1fd63ecc084823d014a168c7a38e2a814b0294090410983fa3ecc0528fe70241029629d860d0b0614ec30e860d03fa07ec0fb8feb00aa098c6b085d30b5e38a42ad85d50c9a151c75a886d081604247c3877b1e92066c29d81fd2056456c0528c9d02ea06a42ce81b512d6012a0dac7c507ba109a0d4cd5b12d61e1c7478c4f03b9066e4a788251ab625ac53f8adb189d04c629d85d51ac1028e03d80a302460e640fd88e5160a07ec07e8973013e275c33d87210ef607ec4b98b11052e04c2091c1fb01462c2c4b981231c061ccc0d48a53033506a60518f5106122c420cdcb0f10763a445838f3d1611048e051897300f62c2c472809f0336377a051c12304c601ec14180a3073206a444b88f511fe2ba436d86d10ef6240414b851f11f106a6051877b01460b5c091827b1b26098c0be82db0db601ec1cc82830d0606a43218167036a15740be86591ce2147c2128471083e261a0dac41f1291028e091827b0506098c051807b11f626245a88a9f15d20af436d81b5083e2d4a0dac1230506028c5a8826313122ba436d827b153e0af40da8b4700f623ec21787c8836b14ec22085d31ac1048e16b81230b4a0174321821f014601ec7778f07053e0664100817d0aca1b4c72086c903f2262414c8b3d1d6606d214cc17d0a3a027c48981510b562d4c32685c10a862bcc2e182b3053107e61cc81f88247087c05186ef0212048a10fc0a300f6165c084829f043e048e0918b50853f042409188fa843f0b5c2cb805d014605f40fc856507321b6c4c48683042b201406c41f98212) (ReplayFast.packedGroup 6 0x3f1c0848a8100d20eb205ec0891c860e641c28571017a34944b0408598da022409081fb00e609ec0378001143202fc116808d035a0214099836b034a11cc0e88e53055906960d28ebe810b02fc090807304f60dac3508084835b022409081fb00e609ec0378001143202fc116828904c636cc0d685e904d231da116c53b026a36cc1168c96835b046c1da8935140603647688ae8826b14ec0d28d16817f048450c807304f614ec0d280bf061a345a05fc00100de07ec04481831b650006000839f024201cc044840f1ca606b2000c39f024201cc13d80890002103c7298a191fca15c401f887d1c4e074409a810f0cc9000600080bf1d7d06b613d83cd04723f94222825b03a215540874001865601bc09080730512087429d852d023608f40008c7918de317424a8fe10e921a242078c750b52221c63d83cd18ed000611e812100e60a2408d832b0a7614b400083ff0062341c6868d0b095612542d484cf1a1e1d0c1e5837722be3422000c23d06560484039827b043a14ec29682d11a0e35c424a84ad1a3a06b425484cf0e921a2433b800100d906b650c81ac85a314ec2968fcf0ce619e41bb874b1f3a3f846b48157092a0f2c6bf83db1b0502fe090807303ee09ec50c81a680df01bc025840e80df0484039827b143201bc0d290fe80df048403781fb04c602244b08c8300de0e9c090851d0112098c0fd8961017e0e1402d8fe5143201cc13d8289007e33042ec85630a7a0c2c1d98444817f3274052877680df048429d807302ca31ac13d81fb0112026c1cf839901c2061c50c832303ee069c44490ff0a3e047401480ff00de0cdc19f8db480df14b43a8806f1422249c34b8a08810b3efc05f407380aa04840fd8089035601cc04280dd22b2111212dc87d213902160258121081e320c1f54073824207ec0d58e5300e602241eb804b10fa0fb406e8edd0ae23afc0e8900b054d01ce09081fb011201546dc8fd304b6103c2528a19010a07dc71a807284b7015409081fb0356022409083eb1f0240ec6418f8707da36f412d86ba81ef0cfc07b424f989a0da46384219826e2fd210bc18707fa22fa07cc66d1cba06fc48a40e78f6e08bc073821d01f20f541a3809d13920134706803d03ae086423d84dc81f31edc1178217049e039c10e8e1301de12d407c8f3d07ce0b4482b83d30406256426880db1229134607386590c5912d67098e470bbe0bbc21643e78f6e03bc10e8e130aae08bc10b824b01ce03e416884a707ce24540df802103ae00ec42a43e7843a1edc07c82d11c2619b41f343d3804e023c44081d6842f08bc10e8e11051a085c1e990dc842f08bc10e828d1c22085c11b83d3803e0f4a24bc14315a910b6383891487eb04841fa882307c6217441043f5813a38321f1c00f1a810df642c84ee801f003c090407180e2454a1b2c3411ad903de07b8c5718aa0d9462c40f781ee19c458e43459422249c55c89f48123061c30c84eb012239c20b9c09f131902466118b77012205ca199c3b71229082610484b50b7d05c6095800481ab0f0c1a283fc819b0ccc4a38177019a0df42168a9309ca027c06a83f507de2a5a06ac9470666027c066842d152602bc54886450a09033654583e3019a0e4c2168a93152205c406a8a3f0a2a135426840d5928e12dc548842d15260ccc54b8f51086e1cbc37d84f9013e0de41a580d50c1d033621680c5096e10b432a846901990f8e41283e3085b10b424b83991515125e199842d128e134c0e4867b0e42147c64f442d928e2a442698a970c7610b454484971ea1134e3bd8a91128e137c54484d30859137e5488333096e20941fc8bfb092f1ccc701833309be0362216c94706660e54545809f086a02bc66a43e387c62a4a066c4e506662a4c5478a97128e272c2648a89019a0e4c54840cd813e05dc21685c509f218e44b283f1093a019c7038497098e002406644e586662a3c5498a8b069a1c2c34281c9128d138627c842d06f10526057814887df02bc1f744df80d2272a1fac4411ce50f8e26389ca81ab0ccc04f84df15120c1c5488a93066605c41f18a8b062a2a3406a8825096e2a5c21b893b1c0e3fdc53d8061147e06fc78b885702410f8e2a48f4081ab0fd42c483e302a6035226fca930992272a269c6410c762094268c4b7152d1176278845c896f15d44b388e88967046401644a190320c7a0e4c1770391120e2ea876e88df14ec6b0445b8a76418a073c21d01cd00de0d98036884317dc5c642d385a60eb220dc4ef19890bbe29e82ee87d701541c740eb959603aa12ac46f0841035606a8dde84470e9456d83eb0835047e78b891481cf208c08f80230b7a039c29d82231ca9047e0118545023e1c4c277411f8a76388c250853b004613bc7d28f7d1046211408f88150751047e29d891481cf13bc12a811f01ce085c2418023030e116a12ac11f01ce084c277853b1026095448a83b70751116e736873f003109560c5825481cf039c41180231cf2139208fc82309de061c08f425580461974718411f88b60954011811e88b7008c22d44af8342245224ec78b02a2335224cc04b1aa1124e83c8f391b9104f609e8cf6892307b448a448f8112034c2c18a1908be24542ba828d03420f1c2998dfb01890fae0be83ea891709e40f981a6889f18742274489860629721ffc48b07fd117e2c1808908be)) (q (ReplayFast.packedGroup 6 0x14ec2d48d7b00d632ea017c05f00220a240fd8263023600bc1ca839f00b6021401ec03d008a285c19289fc808b19043c38cd5015e27da017c08900be003c008828903f602f402e80010a7609540588399005e0cfc02240b18022000405e800f0112017c144811b07ee0e9c10b83fd11be3de4193408980be0044144811b03f6098c30d82a113ea249c1cc8643013e0c84502405580ba000429d82c8805f0f3405e805d000214ec07b4011800200bc02a81f70112004466083cd002a11bc098842080230154025805f03f602f402a802f011215d41e586b9094a193406885350a8e0f342ad805d181a06ac0fb82630262066c1a0853b089e0f3c1ca832b044625ac0d481b50021022602a80d100aa00bc1e5805d000214ec7298089073e0f34051c41d0ae2198a044c1fb03ee00bc02a8e531de20f2c02e83cd0bfa10741d385710a3a0e441df8f8707da088c02f82631d7e0884086808913f901ce02e80010a76198a017c05d000214ec6bc80d700ba00bc0514045800202f402f8263023602142d48c5a805f017c05e8073005e0d0419f838e805f033c02f80bd00e621b4076805d000214ec0ab833f03660e3c0ef825304960bbc2e18109008a00bc2d48d7b00d70da46c5402f83f602f4296840103ee00ba022c53b06ca0da46b8402f805e0cfc02284ab099a1d0c3a483770cee0c3c7cd806b07be027c4bf89410c9202c2084c0010aa2126c41240cf80be07ec03980ed04c6000408d80850aa101ce06b80ed00aa000400f805f03f6098c03986530b72017c06781f70d9503b606b805f03f60174000853b0cb239c40d5801f1af1035e0078347001e03b402f40bd80ba02f2068c347001d02f6000853b02d5017e02f81208147000429d824f18f1017e007834700ab015402ec05f00ba0e5405e405f80be0a2402f8283014607dc000853b03ae2fd42288dd88147017c25b805d0a3a0e6400f80d1138e4602039c05b010a32da02fc05d03f6017c1cc8263072a003c29d8385014621b406b861b0212043c03981f71886187a039c07302b6186c007804b03ee41d46218787019e161c583410f80ba0e64000853b0836382a084c42512061492051c05d072a028c06bc05d070a0e54007825e80bf01741ca8399070a0e2400780010a7607dc29e903b02460e3c02081d71bb21eb40e7820d19f228f402f40cf800214ec43240bf8932355c74d8d02817b003c09040899e3624942dd8a02810b016c01e83dd013e0aba02ec0010d4e1e42008c53b00ba0dc468680851ae200446bf40858a7631e202ec0011966329c1798cae80a724a404f82da807b0bdc3c38280801f000429d800f007a014c31581fb00a609740b4800f007a017404280bd13fa07dc04440bd80c207dc04483dd05ee0a1c08d40898002112c8208970810b0184029825d02d20174042809d001e004c01e814b011209dc1fc86490446118c39c86dd0e66380c0fb80bd04de0bfc0b082ed073a0c2205ec69301b22472044c089104902ee21a83c08113046c12e800101120e740fb8f8f0895022608d80010112193422581f70476108406b4089a1ae0dcc78d408580a605a412e808505b2052c044827713a60e7487d4089904a0e7457c408580a609740b482d90296088c0308085104a269c15a80d91c061b641708635080214ec1ce8afd02523ac412b875b06e5021611182770c86016c110892f0ace0b82029c001001e00f429d8d7900a60e9c0448389017a21fa029c1f7001e00f429d86591ce20e64000836710fe07d46bc404d8156032a007c1fb009a05a43888085074e014c28e82dd001e02243d68bf5017602fc4b8805c817f14f403e8d9f014620c48a940bb8e22003c04283a705ba014c04487ad009a05a429d8d6900a2027419e8001043a096405d83e31b3e3404654836d222204f4356404d810a0e9c388804d00a621fc04480bd84321eb2044c0010f21021612e8711009a21fc1cc86591ce207d4007805580020942007c1f70f0a11e4660871100a2027419e82dd0002021404483a700a60d7402a846b0fd208443ff8b8302d2003c1898173082102266608711009a000429d865904ba39c40c3846910fe007c23e8a7d071d02166608711009a000429d808500a60e9c32c825d03f639c40c3877b08d2098c43f801f08fa21c404482dd17ba018418e823905aa0ebc57d80cc8113100c0a140538a3a014a042c78508f233043888051013a0cf416e800106b60d741cc87e908d605a4007805516f208443ff83130802141c1f9809f053d01563c28479013a0d6c16e846b001e05a419e835d0fd20e64660811b140e461a000c0010076015404e8fca80ab01540008085068e000442e853b2055021621281fb0002021412e83950112026c42e8d2d088a3f1c0fb80bd15fe0eb4169836319a902f629d8499012735541b08d5c810b034c000407f891207c2039cb1116a619240b3406f884a40aa000c12104c6022404d81fb00e60a2413d806f000228647f2808505f600fc66084dd014a074411c847708f601fc5ec810f04360a3c05f811b017a0e6422285710126360205fc52d026a0b7c26d81bd0d621d4c89380ce817b046c1da8029015e0c441c04085800201bc0fd80bf010a1a84044813303a2042411583991c85021605f808502420004037807304f607ec1318a19011207440fb81a7017a) (ReplayFast.packedGroup 6 0x85610484ef0882240a104c97f04122bbc08781dd03b61dec59b4209821e082459b81370bbe07743838a550a2a02b440387571c8207840db82ac841304dc2ef86a90c9e10fc8278e951cce397428085090aae03bc353860906aa160c22641fb87c6208c1fa8266801f169425b80dd0cae003a0c7c21713b104e60c78d30813b042c0fd84cb043102460858209042a022408b82890516061c0168655222e027432d8017076e183c0488632813b027403e828b2252195488b838b0d2a462c1c6854310fe105c1158138842b0824144828b0046061c016810b07fa022477880170a5240ec77281f90772320a104c655030e2114104802d12e2042e0298b53024e2c4410a824f222e042c5684215824e2c4415480830efe1b6c3418241042a263a120c241049f2d6458080828483049c58882a904c6014c5a9898f02ee44a414484251b2617ba11ec1d902d1049e0418a1108920a2c2638b58821709ac508405388ae004a004c2a1098e09d2002c4b700b60024501800500a6006c10f87f50ff2191411184611e362a0441e84751cb63d644e240058012006c88b810b072612dc501821f144e28744f380af0ec2040c13289d9126a006c5018647058e087c0bc809f1e06001454081271e72102a029c4b714690026004823d1249002602982230036169419582411e4e10dc7a882f70e5e1ccc37d8e0307ba13e47ae82eb01b20dec0338009093d090602989fd047b014c11185e30036016c27c82f5150205a423a8e5b1eb108be00d85130c720bdc49280af02ee027c732410b830e16540854053a2520e4c88b85e3087a014c382801b0a26216c117823d13be04fc3b0826513a108f6727801a845f006c4928edf13f5014e0298028845b131400d4001800210b2115c001066508a600084b284430004248407b800201ea041c001010500b6000802c84370004243401b8002006a10cc00109b1085e000858484270004211421180020f920e1c001038507f6000896c83f700043de41f98002104a0fbc0010ed50266000809883e300041f440a1800202820efc0010451073e0008408839b000418c41bd80022b5a0dac00107c106b600084fe8353000476b41a7800239520d2c0010b4d066e000824082e700044d6416d800242320b5c00120a105a6000891482cf00044a94163800229d20b0c0011489056e0008aa882af000458b413d80022b4a09ac00116c504c6000829882470004149411f800225f2088c0011591043e0008b32821b000455b410980022cb207cc00115d903de0008b2681e3000453440ed800207f206bc00103f103460008abe819f000453240c5800224fa05ec00112bd02c60008a4a814700045bd409780022b6204ac0011641022600083a8806b000401a408580022cd2039c00116c901ae0008ae080bf0004535405d80022e1a028c0011565011e0008a62808b110c0008035008a180c02380510d3e000408f405183e63f1400881d6808f011c34f8e5c808f180c0ac816308b2075c0008035018a0f3442e8846808b00042ff85f90cc201142a386030afe110c1e68e75018a00d4423885d03ad011600083871d8e10fc01a4025851e3e9a00bc001133d004e00080c480230004012803f0076005c009877b09de12dc022857f0ada048422f80471c5617e42ff802f19d600d41de805d108e0f1c00881d50385011e01280450ef600ec01f8ef1024213bc2e98441212205bc000848f082501163bd8025007e00ec00b809b0242394c1ea8045050a09ec11c80f91f4d011672984ef008a2ed407c404587aa13bc3068441084a14ac25b90ab0f6e04841318ef100a21944172804908a90096022812103a21dec023802500ab160c11c4025800200947e5877b03a2011c1318a19008a12dc02a856d079a17e42ff845f00be245414683510606119202fc0011c3a031402ec34919d62dd202ac00103a2009450c88d71fca45dc21280450ef613bc25b809b0a5614343db80510ca201242a1831908fd01460008223019a13fc3c386db12d62544717832c808f00047e580871432235c7f284ef008e3ff410988dd0a56075420940478002160c142827b0a56104c305821a804b0004028877b09de18342b6857f1206187402281d1096e00941468047095e45dc008404780023bc4209402580a21dec277860d0ada15fc75a861d008a07cc328916f039a0b9470e842f10d23d1425d8047004a0eaa023c001008e023418c8e2a808f011c01540518242011602280d31df9011600081d10ef612dc48a804510ba28647f280d30a66235c817805507920d447fe805102210156117816d104901465a283c6808b000448a84ef0c3a01143118fca808b0004277860d0afe240c02888d71fca45dc0698ffd084e025401a402f80021dec0624011868613c46e4400f85722092000c05f008a003c017801104f60174000853b1af203c402a404580ba000429d806b005e0174000853b0592000402e853b1af20e7c02285350a7a01cc008805f04f60a240258085083639f42e781f7012e100a042c05f00220a240fd80010a763a140fb81d70d9638542a7407380be0044144839f008a000402e853b1af202141b983cd00e502162c18010808b0174000853b008a01ae0688d78808b0174000853b1af201141e680111ca6000402e853b1af20e7c2c183cb0145011605e805d0002)))) (q (q (q (ReplayFast.packedGroup 6 0x3ad2029c0530b4a222c13040ab815603041c2869b1b92068410740ab8ade082a054c5290182115c06d80530b4a14cc30781cf060e0c5418b869b1116197c236820b1b9100c63eb801b01b60cac17b87db00da27a4752872d0e423bcc09681290e5e38ec029863f105e09040a3834f006202ac071406d80360bdc752872f1c76036c19580530c7e1f5c3ed81151f8e27ec25e812b105e09040a38031015602a4036896501c7038c246406d806217242e584c10d3a19d403640e580360bdc07289e9000227ec0918ea50e5e38ec492812b1f05048e07289e9000227ec215892481cb006c029863f01ca0bda08ac7d70fb60bdc00d81bf136e016c25840e58f9e249206dc0530b4a0282066c02306f901c603887b480a70334029892502360014144805105ee033425b82eb140503364fe877b14060334068c39301a1033606689f9023627f488b89db0b1e040c89484250ef6280c17b892502ee006c044809f09f224dc26b89e9037e0edc0da819906960de437e87010d861a14124889f01b1033608d83c320a603344fe8187222e44a401690e50512014470880db13ea0f245f340db8ef6280c18a80d1845e27da066c11b07860c1c82983d905ee006c22b864502fe014c18a89f7015e144c1c184b70229028e40d816880ef0b9c03b40978b4a0852048c57d00a1013e11a804f00a101ce20f875f0efa3b4a038c37f0ebd018e7a8872f0eca1cb436484370b8e0aec3468f771cb2014410087f680bb3aec212827f0cba06743bd80630726017400d811b012228740e480730cf61c0c1a68ec9145e0d2c03840918036014416187c909f21df46e14073803618fc3bd89e7143a27cc2c5851321de11a4517405d9d761094028805d00d6014475d842500ba131c037cebb084a017475d8425013e1f24363806f027a162c1678153029e1a3a037cebb084a1f24363809f0cba067403080af0d1e053c0958049037a11a4167809680d71dec02882c3098e01ac03981c903e619ec19d805e80bb06743bd806f05862d9c571805d03e602bc0e4813b14d901be0ce877b00de2d9c04f80af0d1e04ac8658b7e80df06740378135013e02bc347812b2196028a037c63902ee067404f84f907de1acc8658b6080c73aec212827f031606743bd806100a2047402480ff00c6020c09382c300de131c5678b430f92163c36382ce80df0b0c109811b1b861f243be406380d20674116405180c6036c037816702ee01440ad8393012203340ce81a680a3036c0688063012203340378ebb02ce10f404f8051052e1c9470189d681b7036c0688091019a01bc0f989b112aa247a06dc063012203340ce880a81a3018c04880cd033a20943bd818e8123024403780630ef6036c41280d101ca445c1c98a79155a1d8413589d881cb034406d88250122018c88b839300de2ae44a1894b0662247a06dc5a5012201bc031877b01a2036c10b876107262ab206dc0d100c6024406d84f901ca0e4c4a5410d8876394a072c06f05ae018c3bd83a3098e0fb206dc0d1157201ba068c06f00c61dec0688167058202ce0d78ee88123018c04882d70ef60a92048c0910106036c037817d00c644a408680b302ce109413585ee81b701bc03480630ef603440be88251a2617d40a883bb02cd02460d380630ef602440378ab909922522059c063222e058a037c06f00c606743bd8231030e033419a8ac301c901be1848825098e048a031c0b300c608c425b833500de195c79380cc816705840318825098e0c22031c06302d205840598657104a01bc3fd84c7123d02ce0318657104a058426389b080c7018c25b80b280c7018c4128161098e016a059c0b300c705840378ea50e721b7406d81f3019a39dc3bf80631a260fb2031c06f02c207cc0668e771d4a1ce436e806301b61dfc13186131cb63d640ac8ec081b701bc0b08ea50e721b74277801103e6033473b877f096e344c06d80a680c707cc031806f02ea29e40668787096e1f520bac06300de250c793817480c701bc0b08ea50e721b740f980cd0f0e1cdc13680631e4e247a031c825096e2762026c063009905d60f980cc82c301bc11588250c8205d4066812302ce07cc0b080ad0483027c282422b82ea195c066417582ea2094037822b0e721b748b6801a84571924091817f08c210d40b3417580de043476786db0e6a05d425b80d082eb048c0bf850a821b12dc06882c102cd01be0ba832d019a04340378abb15722542037c0cd00de12dc68989d2843312dc6de41758cae043440589d280df274c037822b02e901be086832d13a60904009817509de03343bf86db0da61a0c3848e4104a2290c10c830706823d04553838500de25441278ab90f921a541258abb090625aa10cc32d021a03343bf86db0d06086406c895084330cb408689d3019a1dfc36b86c302ea043426381b3104a0a0c1e1821914e5094628a872703661dca127c9d3076e25ac87f424182ea090411589d284830184086832d019a19bc429422b821a0a2c40542199ed62aba0bacd4903f60f8c19c8a9e81cb03940ba42178ef6344c4ec419d85161a02021c19d00862e9210ac4cb045908264198e0c826f04dc59b81dd021e25fc104895514a9082609b8b3703ba043c4bf81db0e0e2bba09bc209165e0774087821512fe1fec52a8217026e2a5210bc10f0c8a07745778af10f9d) (ReplayFast.packedGroup 6 0x12841f789bb00620e4c4dc407f863e006c03189bf0ef62ae44e2406382d20c7c48e806300a201fc17589c480ff018c02880710236247400d8645063e06544de812b08563a44398872f0d8638ec77e826304fe26cc1208537028e054c112902080c7018c75389c480c701c448e801b00c626d42038185050a083471880311bfa26e4013812080e3195c0b4405d83e6293a004c08318d607c402e800880af105456e40318062015c1fe832b00fa00c402b807f00a2080c040814300e2216411f844681030144018877b0656027416181a480ff00c402b80e1012e1dec3918169003201c486b81bf019a075a038c01900620cac04b877b098a02740d280b301d9015e038801902d2025c018877b00fe008c04090d7037e075c069807100fe00c43bd809701021aec01181690032435c0df81d70656015c0a2903b10fa06d40444081812e046c26281a501da01a4635831d028600ec6ac83390c6101fe038801902d2025c08d8031030e0cac73c812105f2328c0838fe7139201fc1958cf71dca020203fc77b21ae0e8438381bf1e722d2c22d81d680e3025c08d80310ef60cac262809d034a1c8c076805100d20b0c34081f304fe31ac7c7819e80db1c8c028406580da0e82026c15502dd00c61958012805b3c5c01a4019814e02ac05c808b016a1c14028801916560bac4bc4019814e02ac05c808b0e0a014400c808505d6047a00cc0a7015605fc05c819b016a2184230872f0df6022c00c803105f600b40b4815d02be073c1a5829506ea13e455840318156029c0bf80b9033602d443084610e5a1c0c1a680311e5201fc045870500a200642778445012a01344c08b1b14ae04ac66d80dd076e0f5c1e88e53024208143c1404d865605fc0cd84610e66380c026872f0df61cb439082eb098601c403284a2816b02ac05380b90336022c0188d8f0e0a014405d82eb013e09040428ff702a2295c05a8ecc817705fc0cd8d8f08c2047c4c084f91e52135449c86151d5602d638380dc812b05fc0cd8d8f08c21ccc701806101b2032c063811f130202b404d809509f213541dc86151d5502ae05a8113017202aa05ac1ff017206c42e280a7085204c40cd808b00320e940958e1722e613e42cc83af075a0afc033834b02d2156c13e80b4817312dc04540b5837e3f52032c4f902fe1354288850f0136074427083f11c0e0dec09c834f02a201941d88eac815707fc0d88131014e385c00083ac81531c1402840a78032022c05384b71661029e00c808b014e02a410c81ef021201ce31c84f9087201ca054c7050115029e00c897a8117022c03f832b003200c40538b2f026e07740c08b2901522cdc7b9872f1c761bec34c84c312fe10a42e2812b05d6259404f81471d360dea054c0a7026e2ca40458019165e19140ee84ef002225fc74887fb0e5a29543648137165204ac32281dd105e336c0308e53152a2bc45778583047217340eb8201036e0a72053c0a70115025655e82e8811700640988109023e0254028808b05d60212045c0950116018400c810f02d604240b480a91ca62a52054c11f026203e40b687ce812b022c030811f021e04c400c84ef0062048413d8111012a021400880a3013e1eaa04ac01902d6042409884ef006210dc7848f5101f21cc436180950136075c050c1bf02d102562c58cd502a60b3a045c019021e05ac0848131023e021e0bf80ba80ff0064009406d8e7a013a029c8790145006601880190992014a00cc06d00c2014c00c80a112e61dec08582b3030e452c5618d931612107c20c406d80da014c00c877b00621324159810b01fa18e427c8e37160a25cc04f80d912aa076c21c867d0d06294457286fb0eca1d7c0df83790a620d2c30a8815175a17aa036c0190141016e830816880a7006405080530c2e03da029c0190142047c095877b010a10c40988177030e10140188019010601a40168053013e3ac416180510afa312a029c11f02561dec04284310262027c75882c300a215f489f4019803201b43bd80310726016c03884c7166e2ca40ee80531631016e098811f010a055c07b82970e4a380c0e44019872600647f2877b00da26ac018807f00b602941e6857d0ad60d1c0258051072e3afc5ce80b480b7006450c80d50caa00c402d918911a6328c0fc405b9432208c06983490312016c68b407f904600640368e4300fe074432a8de120ba117203fca190caa0294043808b02d237842de905d00fd0066894801f07260062038c11f130225d40388978803301b406a9129012a445c23386550032208c6bc40198e5607d41ac8357003202e40b440958ef6156c2be80a900a2445c055809f01a2030404a8157022203dc16581030d2d03460bb8b2516362b3459580af0596040c0b840c182ee027c1f782c30c721f0c58a40ab826206c415f84e7022502a608f898112ea139c4bc406d80da061c5618137014f131c018406d8ef604c408f8085013e10e421e839302ae02bc036817314de03e2036c78f1db9016e1948485090238cc1864031806227f43bd8a0301a2036a029c5c5029100c602d892500360bdc75287331c0600c40e489f6806301b44f4812900360bdc752872f1c76051c3fd89b707ba00c44fd80e5056e029c54086fb0e621c5c22b84ef01b60cac054834b06a60de41ba84f705f602ac4ed8e9b070a014c3ee8e3f081a)) (q (ReplayFast.packedGroup 6 0x402c10e80190356394c15380071a6e00b401ac2b1057a07f2016cd5d06d6356a015c01b014500a61a481f32081006e1728e5304fe0172001cc5d036633ea000c05100060a140008289023600c40b48019003609ec03082630052014c4ee82a102fa1dfc36b86db0d861a0c7128a05076e427c4f58101005900a602882850002045c08c8289006205a403c807508e200ac06f802903a204bc0168011035100b60b284991d02340a014c05100060a140008117023205a4238807900ea00ac144803103ae06fc0f380e916da008402a8a808043059405f4015893235741b78caa800f3f9401f887d039900060018051051200c4033800703a2026c00180510512046c13d802904c607440b4802d009602940008015004100b6750802c8003026c025887d150206d400080b7007900a600c801b0c8e05a477882630ef60ff40c3858d00d60d24025839315020ed40008913015e00a2003c05102d2000c144803104c637d40ec81d7103606fc0e080070042009663580431a31008600c85ed21f5001e3bd818715020eac02580408007014414280510006001c144803102d2008401a81d103ce21fc01285830472183402b8d78804b01440018289006200846b4800702d200d40df827b007606a411980248077205c11c403580a20a2413d81d7007600440288d69006a08cc01281a90ede04bc0a640359ad2014411c84a7032e06a47d380be804305a41448031009600840df80588043034c0eb400784f63e3c069881a80070144142800700a2000c0b481bf00f615f487f85830351001e028828500a2000c03d81d10f56345c003860d06d21a7c667400782d206fc028807b21fe0a240d44003800601440eb80210466001c6b48183004a2864245910105be319c14880351a2e0f241b58ebe806b44041ff818305fa1b8409282070f39008602880030466001c2c18020804b12646818e931a6900860b4818303ae09ec7788e5314320a9c01083491d4201ac78b83fd006900860418133001b042c27c8d5c800f0144142800300a208cc2c1857d0096394c15381a88007000c1428050800701440018169094e008411c400380a2012c0348051047231e463a8c5d18f631942d485e709b60c6c2b084bf0ec61d9c3b4800705e21a243678c73000607640b482d704f20094162400389b600740dd81b9000607cc00680fb003101a603781d900d101be00e81f303ae00fc11c820104c609ec1449177036a00d400e81f303ae00fc8bb81b51f96006402582fb01361dec1fe8187023a03fc0d981a9000237f47388425042201bc03886c70d821bfc36982e302fa086c0e984f906f501c61218999098e02f2037c2c102f20b8c36b86db0d861bfc121896f06e901ae34a8e6a804309ec7788e5303e643741ea82371f4e0084383849300b60f1425c81a31e4901a61428168800b011400240678542006c131861b0ef60d12032cac703ad018e0c3823b0caa445c2bd82f90a2e4624032853f038d017e40d8cf680b30d1c009877b0265013601880f2808b07cc022404783aa01fa022c047003a006c28a8045009a016417f893502fe135202cc047008a013400e817b0036145402c84d5043d01663fd801a809b0074140801b146a25544974045808e007477e8ea704fe01344978045032a28a2022c657023627842c5805103ee006c28a84ef00220a6c4f6916f176a0f340228d78809b3a9c77e827f04c6011c32b81f70236007400d8515059a017c17f830502f601340318153032a04fc2c5801b1c921cc439686c300b2091c2e6820105da0434733404d884a10ac02640638cae046c182858b03ee194400d84ef0f961cb40318195027d018e00d8515059a390402c81e10b8617340db860701d60bb202fcefd04fe098c32b811b00360074056806300be1fec3d44063803606340c887d303c64314122405f830a194477e827f10d2098c00e801b0a2a011c277819500be10947fb8ea5234612c41b4872d0ff61c844918ef31259017e00d87fd02fe195c08d865102de18342e885cf0ab615fc1e3844f189e0fec18383171e22284a023c65d033a1dec00e8e7107261c8c212801b02363d94028804705fe24d449480ad100e13e42ae87570eb2139c7208765125a07842f981b71f8e064a023c01b033a046c31f872300a21dec023821f03be157416187ba808f006c3bd80ad02ee255404f8a1d019219ec381834d219628ba00ec04700c5005600a801d038a235a023c169008e017c034843300e203c413984f902fe019c2ad894105d60144142823a80d305a432b805f008e05a4078827314ce250403982c300d9017e023806900be01c4536877b14cd01a602381690cae09ca02fc04702d2017c7538efd00a2098c145827f149a250402380f10c8a05a40c28435105e090404f87cb00c2054424e873119b61b0c1128f431e8a298202fc04702d2195c5364047898e011c030816901ae01a404180c500be033c39183931c3a0144035806e80bf035c0b480c5008e0184320817f086a090423081530e621b0c70e80b10b160b3a023c047098e035c0678641010e0312023c08500a2017c2ae877b010205a426380d7018a0b0c04f8bb92196011a02fc77b098e017a042c72302d1020631f863700bd01fe0c28e310a2e11240138dfd00c9018e48e8063137e01fc00c819d063e05dc3bd89c50036) (ReplayFast.packedGroup 4 0x2e000821d0096394c778800b0062097c00b82830a4e003c34a805a8017012c00180011d120a8c0508e5c8007002c1728003022e0824005827f05ca000c000821d002a2b5400f81d7011e009472f80c3071235e2012c003003e075c047800b000209fc00a8ad5004a3f146bc4025804e10ec8a9824d0792019200fc1f3001500561a380028017000c08b81190412000c08b811902d211c4013800101ce075c0e181e703d206fc46a800b096e2dca005c019006a0052003c49918d6346401b82fc8007007c17382e5000e000410e8ef104fe01240058e5f00060112005c11d020a16347298ef1000208743db800b0f02138c67581c506020eaa00fc0070656000410e802502d207647788e53003e006c007402582d2076400c80070656000410e8263051a06ac7788e53044606b436d8735003e006c15882bd1c4205b4524896b07360cbc4b44003a1fe319c1128002803f43fc24c8c6b0066009200dc169037e0ab4312805a800f006c0008007043a00ac3db83cd0051001e00d8001000e007c3db83cd1699001e051816903ca088400d8001043a402c14681ab0f6e394c1298007054e0d7c1a48d3701ba3f4c5818092803f391400f83488057072c0f581ed00ed006e00d802b044200b489482830d2a001c1a4402d844200ac0e88001043a))) (q (q (ReplayFast.packedGroup 3 0x13c19584991ab200842d880ef0236009c02f808d0125003600c84531501002e00081fa800b006413880048013052c00c400782420006000821d0006001c03e8009006208a4141828b002e25c44ac80e7096e42841dc84468013000c0178003000e002413f828b010604640308001043a049c00580f51b5207c416184f90071002e0038003000207c416184968013002c00640078012001c14580308017000c01740098016001c00180010ef6049c0ce8083043a002411382c3098e249a005c0030025001e0058d6907fe060c7788e5300060004006800f000e006c151400f8022028a006c0030106000410e8d930019) (ReplayFast.packedGroup 2 0x4001877b00da0064007803101e6042c69f82c103e1000601180008007001400180470241000e4118002800b001c411800103f6001405440079046001a007c06300a1003610e82aa8017087478e40099eb20072003c00700160024028800102d2003c817800900a20064006839d0f1a0b044d18cca801f)) (q (ReplayFast.packedGroup 1 0xc00280010892002c00c8d3f057a07c2003c0010241001600083a1012200040018449000600c40008005003201346808d3f01321e1c0a081f0800b) (ReplayFast.packedGroup 0 0x7000600140058657047a01f40008e5b05f20024006400b8062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26664 : (runProg 6 (evenMask 217) (s26664,get4 s26664 0) p26664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h18 h38 h52 h74 h76 h78 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R Z5266 u84 84),Z1235,Z1235⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R (R Z6214 u18 18) u82 82) u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3217⟩,⟨⟨(R u1 Z200 1),Z4716,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1427,Z5528,Z1427,Z1427⟩,⟨(R u113 Z2530 113),(R Z6833 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3395⟩,⟨⟨(R u15 Z524 15),Z4867,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u106 Z1753 106),Z5706,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u86 Z2788 86),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3679⟩,⟨⟨(R u15 Z768 15),(R Z5147 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),Z5869,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3009,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3009,Z3009⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4406,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1291,(R Z5299 u84 84),Z1291,Z1291⟩,⟨Z2345,(R Z6551 u108 108),Z2345,Z2345⟩,(R u127 Z3252 127)⟩,⟨⟨(R u86 Z276 86),(R Z4767 u78 78),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1491,Z5548,Z1491,Z1491⟩,⟨(R u113 Z2572 113),(R Z6897 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3500⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z5060 u78 78) u84 84),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1812,Z5740,Z1812,Z1812⟩,⟨(R u127 Z2846 127),(R (R Z7182 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩,⟨⟨Z961,(R Z5185 u78 78),Z961,Z961⟩,⟨(R u104 Z2074 104),(R (R Z6036 u18 18) u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3063 127),(R Z7647 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4036⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4498,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1357,Z5421,Z1357,Z1357⟩,⟨(R u106 Z2380 106),Z6659,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z346 79),Z4810,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,Z5586,Z1516,Z1516⟩,⟨(R u52 Z2658 52),(R Z6960 u94 94),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3572⟩,⟨⟨Z690,(R Z5100 u78 78),Z690,Z690⟩,⟨(R u104 Z1845 104),Z5776,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2920 49),(R (R Z7228 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3771⟩,⟨⟨(R u86 Z1052 86),(R Z5219 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2115 106),(R Z6107 u74 74),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7725 u94 94) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨Z141,Z4578,Z141,Z141⟩,⟨Z1393,Z5497,Z1393,Z1393⟩,⟨(R Z2478 u40 40),(R Z6744 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3317⟩,⟨⟨(R u1 Z414 1),Z4845,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1630 u24 24),Z5651,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),Z7001,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩,⟨⟨(R u79 Z746 79),(R Z5125 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1930 38),Z5830,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2988 u42 42),(R (R Z7248 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3832⟩,⟨⟨(R Z1153 u24 24),(R Z5243 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R (R Z6187 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3175,Z7768,Z3175,Z3175⟩,(R Z4234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4350,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1262,(R Z5272 u84 84),Z1262,Z1262⟩,⟨Z2318,(R (R Z6219 u18 18) u82 82),Z2318,Z2318⟩,(R Z3226 u94 94)⟩,⟨⟨(R u65 Z225 65),Z4726,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z1436 76),Z5532,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2535 113),Z6840,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4890,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1770,Z5712,Z1770,Z1770⟩,⟨(R u86 Z2797 86),(R (R (R Z7047 u18 18) u74 74) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3686⟩,⟨⟨(R u79 Z793 79),(R Z5153 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2007 104),Z5955,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4420,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1298,(R Z5303 u84 84),Z1298,Z1298⟩,⟨Z2351,Z6564,Z2351,Z2351⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z302 15),(R Z4772 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1495 u94 94),Z5563,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2594,(R (R Z6905 u18 18) u82 82),Z2594,Z2594⟩,Z3517⟩,⟨⟨(R u15 Z621 15),(R (R Z5065 u78 78) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z5745,Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R (R Z7187 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩,⟨⟨(R Z965 u84 84),(R Z5189 u78 78),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6070,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u52 Z3085 52),(R Z7691 u94 94),(R u52 Z3085 52),(R u52 Z3085 52)⟩,(R (R Z4123 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4524,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1366,Z5430,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6695,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4821,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5605,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2666 52),(R Z6982 u94 94),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3589⟩,⟨⟨Z694,(R Z5105 u78 78),Z694,Z694⟩,⟨(R (R Z1868 u108 108) u116 116),Z5780,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2943 113),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3799⟩,⟨⟨(R u86 Z1059 86),(R Z5223 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2168 106),(R Z6135 u74 74),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3136 63),(R Z7736 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨Z160,Z4636,Z160,Z160⟩,⟨Z1398,Z5506,Z1398,Z1398⟩,⟨(R Z2503 u108 108),(R (R Z6752 u18 18) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3324⟩,⟨⟨(R u65 Z447 65),Z4853,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1655 u94 94),Z5657,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),(R Z7011 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩,⟨⟨(R u79 Z750 79),(R Z5132 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1934 38),Z5853,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2992,(R (R Z7255 u18 18) u82 82),Z2992,Z2992⟩,Z3849⟩,⟨⟨(R u88 Z1159 88),(R Z5247 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2236 u108 108),(R (R Z6194 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3197,(R Z7810 u108 108),Z3197,Z3197⟩,(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1280,(R Z5276 u84 84),Z1280,Z1280⟩,⟨Z2328,(R (R Z6228 u18 18) u82 82),Z2328,Z2328⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z233 65),(R Z4754 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,Z5538,Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z6852,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3456⟩,⟨⟨(R u79 Z555 79),Z4894,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1789,Z5716,Z1789,Z1789⟩,⟨(R u63 Z2811 63),(R (R Z7126 u74 74) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5168 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z5995,Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R Z7321 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4448,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,(R Z5307 u84 84),Z1307,Z1307⟩,⟨Z2358,Z6595,Z2358,Z2358⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z320 15),(R Z4778 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1501,Z5577,Z1501,Z1501⟩,⟨(R u113 Z2632 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3525⟩,⟨⟨(R u79 Z657 79),(R (R Z5070 u78 78) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,Z5749,Z1822,Z1822⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7200 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3760⟩,⟨⟨(R u52 Z979 52),(R Z5208 u84 84),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2102,(R Z6083 u108 108),Z2102,Z2102⟩,⟨(R u52 Z3091 52),(R Z7696 u94 94),(R u52 Z3091 52),(R u52 Z3091 52)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,Z5454,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6721,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4825,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5616,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2671 52),(R Z6988 u94 94),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3613⟩,⟨⟨(R u15 Z732 15),(R Z5111 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z5784,Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3814⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z5230 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6155 u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3152 127),(R Z7743 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4680,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1405,Z5510,Z1405,Z1405⟩,⟨(R u49 Z2515 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3331⟩,⟨⟨(R Z455 u74 74),Z4857,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z7025,Z2750,Z2750⟩,Z3647⟩,⟨⟨(R u79 Z754 79),(R Z5137 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1944 38),Z5860,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u106 Z3001 106),(R (R Z7263 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3864⟩,⟨⟨Z1181,(R Z5256 u84 84),Z1181,Z1181⟩,⟨Z2241,(R (R Z6199 u18 18) u82 82),Z2241,Z2241⟩,Z3201,(R Z4247 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4374,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1286,(R Z5289 u84 84),Z1286,Z1286⟩,⟨Z2339,Z6255,Z2339,Z2339⟩,(R u127 Z3248 127)⟩,⟨⟨Z244,(R Z4763 u78 78),Z244,Z244⟩,⟨Z1470,Z5543,Z1470,Z1470⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6879,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3464⟩,⟨⟨(R u76 Z608 76),Z4900,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1798,Z5730,Z1798,Z1798⟩,⟨(R u127 Z2834 127),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩,⟨⟨Z917,(R Z5181 u78 78),Z917,Z917⟩,⟨(R u104 Z2064 104),Z6015,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3056 127),(R Z7586 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5311 u84 84),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u38 Z2368 38),Z6622,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z340 79),(R Z4782 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1507,Z5582,Z1507,Z1507⟩,⟨(R u113 Z2636 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3543⟩,⟨⟨(R Z669 u78 78),(R Z5091 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u52 Z1832 52),Z5762,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u88 Z2900 88),(R (R Z7218 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3764⟩,⟨⟨(R Z1045 u22 22),(R Z5212 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2108 u42 42),Z6096,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7708 u94 94),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4548,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨Z2466,Z6729,Z2466,Z2466⟩,(R u127 Z3298 127)⟩,⟨⟨(R u88 Z396 88),Z4834,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1622,Z5644,Z1622,Z1622⟩,⟨(R u49 Z2706 49),(R Z6996 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨(R u79 Z742 79),(R Z5116 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5788,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2961,(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),Z2961,Z2961⟩,Z3827⟩,⟨⟨Z1129,(R Z5234 u84 84),Z1129,Z1129⟩,⟨Z2189,(R (R Z6174 u18 18) u82 82),Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z7757,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4696,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1421,Z5520,Z1421,Z1421⟩,⟨(R u113 Z2526 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3359⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4863,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5671,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2767 38),Z7036,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3671⟩,⟨⟨(R u15 Z761 15),(R Z5143 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5865,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u106 Z3005 106),(R (R Z7270 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3874⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5262 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2259,(R (R Z6204 u18 18) u82 82),Z2259,Z2259⟩,Z3209,(R Z4251 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,(R Z5267 u84 84),Z1236,Z1236⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R (R Z6215 u18 18) u82 82) u108 108),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3220⟩,⟨⟨(R u1 Z201 1),Z4720,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u76 Z1430 76),Z5529,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2531 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3397⟩,⟨⟨(R u15 Z531 15),Z4878,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z1758 106),Z5707,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2790,(R (R (R (R Z7042 u18 18) u74 74) u82 82) u94 94),Z2790,Z2790⟩,Z3680⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5149 u78 78),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2002 u40 40),Z5870,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3010 106),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1292,(R Z5300 u84 84),Z1292,Z1292⟩,⟨Z2347,(R Z6552 u108 108),Z2347,Z2347⟩,(R u127 Z3253 127)⟩,⟨⟨(R u86 Z285 86),(R Z4769 u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1492,Z5549,Z1492,Z1492⟩,⟨(R u113 Z2573 113),(R Z6899 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3501⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5061 u78 78) u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1813,Z5741,Z1813,Z1813⟩,⟨(R u127 Z2847 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩,⟨⟨Z962,(R Z5186 u78 78),Z962,Z962⟩,⟨(R u104 Z2076 104),Z6063,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3068,(R Z7655 u108 108),Z3068,Z3068⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,Z5427,Z1362,Z1362⟩,⟨(R u106 Z2386 106),Z6670,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3271 63)⟩,⟨⟨Z349,Z4811,Z349,Z349⟩,⟨Z1519,Z5594,Z1519,Z1519⟩,⟨(R u52 Z2660 52),Z6967,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3575⟩,⟨⟨Z691,(R Z5102 u78 78),Z691,Z691⟩,⟨Z1848,Z5777,Z1848,Z1848⟩,⟨(R u49 Z2921 49),(R (R Z7229 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩,⟨⟨(R u86 Z1053 86),(R Z5220 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2128,(R Z6119 u74 74),Z2128,Z2128⟩,⟨Z3124,(R (R Z7726 u94 94) u108 108),Z3124,Z3124⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨Z147,Z4584,Z147,Z147⟩,⟨Z1394,Z5500,Z1394,Z1394⟩,⟨(R Z2479 u40 40),(R (R Z6748 u18 18) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3318⟩,⟨⟨(R u1 Z415 1),Z4848,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1631 u24 24),Z5652,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R Z7004 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩,⟨⟨(R u79 Z747 79),(R Z5126 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1931 38),Z5835,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2989 u42 42),(R (R Z7249 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3842⟩,⟨⟨(R Z1154 u24 24),(R Z5244 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2214,Z2214⟩,⟨Z3177,Z7774,Z3177,Z3177⟩,(R Z4237 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4354,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1265,(R Z5273 u84 84),Z1265,Z1265⟩,⟨Z2319,(R (R Z6220 u18 18) u82 82),Z2319,Z2319⟩,(R Z3227 u94 94)⟩,⟨⟨(R u65 Z226 65),Z4730,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u76 Z1439 76),Z5534,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2536 113),Z6844,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4891,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1786,Z5713,Z1786,Z1786⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3688⟩,⟨⟨(R u79 Z794 79),(R Z5154 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2009 104),(R Z5959 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R (R Z7292 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1300,(R Z5304 u84 84),Z1300,Z1300⟩,⟨Z2352,Z6579,Z2352,Z2352⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z305 15),(R Z4773 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1496 u94 94),Z5564,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3519⟩,⟨⟨(R u15 Z622 15),(R (R Z5067 u78 78) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨Z2855,(R (R (R Z7191 u18 18) u82 82) u94 94),Z2855,Z2855⟩,Z3756⟩,⟨⟨(R Z966 u84 84),(R Z5190 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6071,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u52 Z3086 52),(R (R Z7692 u94 94) u108 108),(R u52 Z3086 52),(R u52 Z3086 52)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4532,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,Z5440,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6713 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4822,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5606,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 Z2667 52),(R Z6983 u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3591⟩,⟨⟨Z695,(R Z5107 u78 78),Z695,Z695⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3800⟩,⟨⟨Z1063,(R Z5224 u84 84),Z1063,Z1063⟩,⟨(R u106 Z2170 106),(R Z6139 u74 74),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3138 63),Z7737,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4638,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1399,Z5507,Z1399,Z1399⟩,⟨(R u49 Z2509 49),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3325⟩,⟨⟨(R u65 Z449 65),Z4854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5659,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z7012,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u79 Z751 79),(R Z5134 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1941 38),Z5855,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u106 Z2994 106),(R (R Z7256 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3854⟩,⟨⟨(R u88 Z1161 88),(R Z5248 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2237 u108 108),(R (R Z6195 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3198,Z7813,Z3198,Z3198⟩,(R Z4244 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4364,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1282,(R Z5286 u84 84),Z1282,Z1282⟩,⟨Z2329,(R (R Z6230 u18 18) u82 82),Z2329,Z2329⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z237 65),(R Z4756 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1456,Z5539,Z1456,Z1456⟩,⟨Z2541,Z6859,Z2541,Z2541⟩,Z3458⟩,⟨⟨(R u79 Z556 79),Z4895,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1791,Z5726,Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R (R Z7173 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2061 104),Z5999,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3049 127),(R Z7332 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1318,(R Z5308 u84 84),Z1318,Z1318⟩,⟨(R u38 Z2362 38),(R Z6611 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z328 79),(R Z4779 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1503,Z5578,Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨(R u79 Z658 79),(R (R Z5071 u78 78) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u52 Z1826 52),Z5750,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u88 Z2889 88),(R (R Z7215 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3761⟩,⟨⟨(R u52 Z980 52),(R Z5209 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2104 u42 42),Z6087,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3094,(R Z7697 u94 94),Z3094,Z3094⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4542,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6722,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u88 Z391 88),Z4827,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5629,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 Z2672 52),Z6992,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3614⟩,⟨⟨(R u15 Z735 15),(R Z5112 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z5785,Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5231 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6163 u74 74),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3153 127),Z7744,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4201 u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4684,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1407,Z5517,Z1407,Z1407⟩,⟨(R u49 Z2522 49),(R (R Z6758 u18 18) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3351⟩,⟨⟨Z465,Z4858,Z465,Z465⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5668,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z7027 u108 108),Z2753,Z2753⟩,Z3649⟩,⟨⟨(R u79 Z757 79),(R Z5138 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5861,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z3002,(R (R Z7264 u18 18) u82 82),Z3002,Z3002⟩,Z3866⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5257 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2247,(R (R Z6200 u18 18) u82 82),Z2247,Z2247⟩,Z3202,(R Z4248 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1287,(R Z5290 u84 84),Z1287,Z1287⟩,⟨Z2342,Z6455,Z2342,Z2342⟩,(R u127 Z3249 127)⟩,⟨⟨Z247,(R Z4764 u78 78),Z247,Z247⟩,⟨Z1471,Z5545,Z1471,Z1471⟩,⟨(R u49 Z2546 49),(R (R (R Z6884 u18 18) u74 74) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4901,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1799,Z5731,Z1799,Z1799⟩,⟨(R u127 Z2837 127),(R (R Z7178 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3726⟩,⟨⟨Z922,(R Z5182 u78 78),Z922,Z922⟩,⟨(R u104 Z2065 104),(R Z6031 u74 74),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3057 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4470,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5312 u84 84),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R Z2371 u42 42),Z6623,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z341 79),(R Z4783 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,Z5583,Z1510,Z1510⟩,⟨(R Z2645 u116 116),(R (R Z6916 u18 18) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3553⟩,⟨⟨Z685,(R Z5094 u78 78),Z685,Z685⟩,⟨Z1833,Z5763,Z1833,Z1833⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3765⟩,⟨⟨(R Z1046 u22 22),(R Z5214 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2110 106),(R (R (R Z6102 u18 18) u74 74) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3120 u108 108),(R Z7710 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4552,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,Z5470,Z1389,Z1389⟩,⟨(R Z2475 u40 40),Z6730,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4836,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1627 u24 24),Z5646,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),Z6997,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R u79 Z743 79),(R Z5117 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z5823,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2965,(R (R (R Z7244 u18 18) u82 82) u94 94),Z2965,Z2965⟩,Z3829⟩,⟨⟨Z1142,(R Z5236 u84 84),Z1142,Z1142⟩,⟨Z2191,(R (R Z6182 u18 18) u82 82),Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R Z7759 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4211 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4710,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u76 Z1423 76),Z5521,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2527 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3392⟩,⟨⟨(R Z484 u42 42),Z4864,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨(R Z2775 u22 22),(R (R (R Z7037 u18 18) u74 74) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3672⟩,⟨⟨(R u15 Z762 15),(R Z5144 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5866,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z3006,(R (R Z7271 u18 18) u82 82),Z3006,Z3006⟩,Z3875⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5263 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2263 u42 42),(R (R Z6210 u18 18) u82 82),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3211,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4346,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1247,(R Z5269 u84 84),Z1247,Z1247⟩,⟨Z2295,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2295,Z2295⟩,Z3224⟩,⟨⟨(R u1 Z213 1),Z4722,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u76 Z1432 76),Z5530,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2532 113),(R Z6835 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3399⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4879,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1761 u102 102),Z5709,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u86 Z2792 86),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3682⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5151 u78 78),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2004 104),Z5871,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3013,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3013,Z3013⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1294,(R Z5301 u84 84),Z1294,Z1294⟩,⟨Z2348,Z6555,Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4770 u84 84),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1493,Z5550,Z1493,Z1493⟩,⟨(R u113 Z2575 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3505⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R Z5062 u78 78) u84 84),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1814,Z5742,Z1814,Z1814⟩,⟨(R u127 Z2849 127),(R (R Z7184 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3738⟩,⟨⟨Z963,(R Z5187 u78 78),Z963,Z963⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6064,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3071,(R Z7688 u94 94),Z3071,Z3071⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4502,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1363,Z5428,Z1363,Z1363⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6675 u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,(R u63 Z3272 63)⟩,⟨⟨Z353,Z4815,Z353,Z353⟩,⟨(R Z1522 u22 22),Z5598,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u52 Z2664 52),(R Z6977 u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3577⟩,⟨⟨Z692,(R Z5103 u78 78),Z692,Z692⟩,⟨(R u104 Z1851 104),Z5778,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2932 49),(R (R Z7230 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3794⟩,⟨⟨(R u86 Z1057 86),(R Z5221 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,(R Z6123 u74 74),Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z7728 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z153,Z4588,Z153,Z153⟩,⟨Z1395,Z5503,Z1395,Z1395⟩,⟨(R u104 Z2494 104),(R (R Z6749 u18 18) u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3319⟩,⟨⟨(R u1 Z426 1),Z4849,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 Z1649 88),Z5653,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2732 113),Z7007,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩,⟨⟨(R u79 Z748 79),(R Z5127 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1932 38),Z5836,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2990 u42 42),(R (R (R Z7252 u18 18) u82 82) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3847⟩,⟨⟨(R u88 Z1156 88),(R Z5245 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2229,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2229,Z2229⟩,⟨Z3194,Z7792,Z3194,Z3194⟩,(R Z4238 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4356,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1267,(R Z5274 u84 84),Z1267,Z1267⟩,⟨Z2326,(R (R Z6226 u18 18) u82 82),Z2326,Z2326⟩,(R Z3228 u94 94)⟩,⟨⟨(R u65 Z227 65),Z4732,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1442 u84 84),Z5536,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2537 113),Z6846,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3452⟩,⟨⟨(R u79 Z550 79),Z4892,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1787,Z5714,Z1787,Z1787⟩,⟨Z2806,(R (R (R Z7051 u18 18) u74 74) u82 82),Z2806,Z2806⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5155 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2010 104),(R (R Z5962 u18 18) u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3031 63),Z7294,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3886⟩⟩,⟨⟨⟨Z35,Z4426,Z35,Z35⟩,⟨Z1301,(R Z5305 u84 84),Z1301,Z1301⟩,⟨(R u38 Z2356 38),(R Z6583 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z308 15),(R Z4774 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1497 u94 94),Z5565,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R (R Z6907 u18 18) u82 82),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3521⟩,⟨⟨(R u15 Z634 15),(R (R Z5068 u78 78) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,Z5747,Z1820,Z1820⟩,⟨Z2859,(R (R Z7194 u18 18) u82 82),Z2859,Z2859⟩,Z3758⟩,⟨⟨(R Z967 u84 84),(R Z5191 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6072,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3087,(R Z7693 u94 94),Z3087,Z3087⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1370,Z5441,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6714 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4823,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5607,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2668 52),(R Z6984 u94 94),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3596⟩,⟨⟨(R u15 Z728 15),(R Z5109 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1873 38),Z5782,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2947 113),(R (R Z7236 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3810⟩,⟨⟨Z1065,(R Z5225 u84 84),Z1065,Z1065⟩,⟨(R u106 Z2179 106),(R Z6147 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3140 63),Z7739,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4644,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1401,Z5508,Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3327⟩,⟨⟨(R u65 Z450 65),Z4855,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z7014,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨(R u79 Z752 79),(R Z5135 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1942 38),Z5857,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u106 Z2997 106),(R (R Z7257 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3860⟩,⟨⟨(R u88 Z1162 88),(R Z5254 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2238 u108 108),(R (R Z6196 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3199,Z7817,Z3199,Z3199⟩,(R Z4245 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4366,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1283,(R Z5287 u84 84),Z1283,Z1283⟩,⟨Z2330,(R (R Z6231 u18 18) u82 82),Z2330,Z2330⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z238 65),(R Z4757 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1464,Z5540,Z1464,Z1464⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6861,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3460⟩,⟨⟨(R u79 Z557 79),Z4896,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1796,Z5727,Z1796,Z1796⟩,⟨(R u63 Z2815 63),(R (R Z7175 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5179 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2062 104),Z6007,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3050 127),(R Z7344 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z5309 u84 84),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u38 Z2363 38),Z6615,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3264⟩,⟨⟨(R u79 Z334 79),(R Z4780 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1504,Z5579,Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨(R u79 Z659 79),(R (R Z5072 u78 78) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1827,Z5751,Z1827,Z1827⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3762⟩,⟨⟨(R u52 Z990 52),(R Z5210 u84 84),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R Z2105 u42 42),Z6094,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3101,(R (R Z7700 u94 94) u108 108),Z3101,Z3101⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4544,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,Z5462,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6723,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u104 Z392 104),Z4832,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5631,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2673 52),Z6993,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3615⟩,⟨⟨(R u15 Z739 15),(R Z5113 u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1912,Z5786,Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5232 u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6170 u18 18) u82 82),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3154 127),Z7746,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4688,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1409,Z5518,Z1409,Z1409⟩,⟨(R u49 Z2524 49),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4860,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5669,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R Z7029 u108 108),Z2755,Z2755⟩,Z3651⟩,⟨⟨Z758,(R Z5140 u78 78),Z758,Z758⟩,⟨(R (R u38 Z1946 38) u40 40),Z5862,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u106 Z3003 106),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3868⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5258 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2248,(R (R Z6202 u18 18) u82 82),Z2248,Z2248⟩,Z3203,(R Z4249 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,(R Z5291 u84 84),Z1288,Z1288⟩,⟨Z2343,Z6535,Z2343,Z2343⟩,(R u127 Z3250 127)⟩,⟨⟨Z249,(R Z4765 u78 78),Z249,Z249⟩,⟨Z1473,Z5546,Z1473,Z1473⟩,⟨(R u49 Z2547 49),(R Z6891 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R Z5058 u78 78) u84 84),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1808,Z5738,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R (R Z7179 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3729⟩,⟨⟨Z940,(R Z5183 u78 78),Z940,Z940⟩,⟨(R u104 Z2066 104),(R (R Z6034 u18 18) u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3061 127),(R Z7642 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4472,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨(R u106 Z2375 106),Z6624,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z343 79),Z4802,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1512,Z5584,Z1512,Z1512⟩,⟨(R u52 Z2652 52),(R Z6921 u94 94),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3560⟩,⟨⟨Z688,(R Z5098 u78 78),Z688,Z688⟩,⟨(R u52 Z1834 52),Z5764,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7226 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3767⟩,⟨⟨(R Z1048 u22 22),(R Z5217 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2112 106),(R (R (R Z6103 u18 18) u74 74) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7711 u94 94),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨(R Z2476 u40 40),(R (R (R Z6731 u18 18) u74 74) u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4838,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1628 u24 24),Z5648,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2713 49),Z6999,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3619⟩,⟨⟨(R u79 Z744 79),(R Z5123 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5825,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2978,(R (R (R Z7246 u18 18) u82 82) u94 94),Z2978,Z2978⟩,Z3830⟩,⟨⟨Z1145,(R Z5237 u84 84),Z1145,Z1145⟩,⟨Z2193,(R (R Z6184 u18 18) u82 82),Z2193,Z2193⟩,⟨(R u127 Z3165 127),(R Z7761 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4712,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1424,Z5522,Z1424,Z1424⟩,⟨(R u113 Z2528 113),(R Z6829 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3393⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4865,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1736 u42 42),Z5703,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2781,(R (R (R Z7038 u18 18) u74 74) u82 82),Z2781,Z2781⟩,Z3674⟩,⟨⟨(R u15 Z766 15),(R Z5145 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u106 Z3007 106),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3878⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5264 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6211 u18 18) u82 82),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3214,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4348,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1260,(R Z5271 u84 84),Z1260,Z1260⟩,⟨Z2317,(R (R Z6218 u18 18) u82 82),Z2317,Z2317⟩,(R Z3225 u94 94)⟩,⟨⟨(R u65 Z221 65),Z4724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1433,Z5531,Z1433,Z1433⟩,⟨(R u113 Z2534 113),(R Z6838 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4889,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1765,Z5711,Z1765,Z1765⟩,⟨(R u86 Z2794 86),(R (R (R Z7044 u18 18) u74 74) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3684⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5152 u78 78),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2006 104),Z5872,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R (R Z7288 u18 18) u82 82),Z3018,Z3018⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4416,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1295,(R Z5302 u84 84),Z1295,Z1295⟩,⟨(R u38 Z2350 38),Z6563,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3255 127)⟩,⟨⟨Z300,(R Z4771 u84 84),Z300,Z300⟩,⟨(R Z1494 u94 94),Z5562,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6904 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3506⟩,⟨⟨Z618,(R (R Z5063 u78 78) u84 84),Z618,Z618⟩,⟨Z1815,Z5744,Z1815,Z1815⟩,⟨(R u127 Z2850 127),(R (R Z7186 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3739⟩,⟨⟨(R Z964 u84 84),(R Z5188 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6067,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u52 Z3079 52),(R Z7689 u94 94),(R u52 Z3079 52),(R u52 Z3079 52)⟩,(R (R Z4122 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4516,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1364,Z5429,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6683 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4820,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5604,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 Z2665 52),Z6981,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3578⟩,⟨⟨Z693,(R Z5104 u78 78),Z693,Z693⟩,⟨(R u104 Z1857 104),Z5779,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2940 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3797⟩,⟨⟨(R u86 Z1058 86),(R Z5222 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2167 106),(R Z6131 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3128 63),Z7733,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z154,Z4628,Z154,Z154⟩,⟨Z1396,Z5504,Z1396,Z1396⟩,⟨(R u104 Z2495 104),(R (R Z6751 u18 18) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3320⟩,⟨⟨(R u65 Z446 65),Z4851,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1650 88),Z5655,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2733 113),Z7010,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3637⟩,⟨⟨(R u79 Z749 79),(R Z5128 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1933 38),Z5837,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2991 u42 42),(R (R Z7253 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3848⟩,⟨⟨(R u88 Z1158 88),(R Z5246 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2230,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2230,Z2230⟩,⟨Z3195,Z7806,Z3195,Z3195⟩,(R Z4239 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4358,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1268,(R Z5275 u84 84),Z1268,Z1268⟩,⟨Z2327,(R (R Z6227 u18 18) u82 82),Z2327,Z2327⟩,(R Z3229 u94 94)⟩,⟨⟨(R u65 Z232 65),(R (R Z4751 u78 78) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6850,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3455⟩,⟨⟨(R u79 Z551 79),Z4893,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨(R u63 Z2808 63),(R (R (R Z7052 u18 18) u74 74) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5156 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2013 104),Z5991,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3037 63),(R Z7296 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4428,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1304,(R Z5306 u84 84),Z1304,Z1304⟩,⟨(R u38 Z2357 38),Z6587,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z309 15),(R Z4776 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1499,Z5573,Z1499,Z1499⟩,⟨(R u49 Z2610 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3524⟩,⟨⟨(R u79 Z656 79),(R (R Z5069 u78 78) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u52 Z1821 52),Z5748,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2870 52),(R (R Z7198 u18 18) u82 82),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3759⟩,⟨⟨Z969,(R Z5192 u78 78),Z969,Z969⟩,⟨Z2083,Z6079,Z2083,Z2083⟩,⟨(R u52 Z3088 52),(R Z7695 u94 94),(R u52 Z3088 52),(R u52 Z3088 52)⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4538,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1371,Z5446,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6720 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u88 Z385 88),Z4824,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5615,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2670 52),(R Z6986 u94 94),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3604⟩,⟨⟨(R u15 Z731 15),(R Z5110 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1880 38),Z5783,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2952 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3813⟩,⟨⟨Z1075,(R Z5229 u84 84),Z1075,Z1075⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6151 u74 74) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3151 127),Z7742,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4676,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1403,Z5509,Z1403,Z1403⟩,⟨(R u49 Z2511 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3328⟩,⟨⟨(R u65 Z452 65),Z4856,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z7015,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R u79 Z753 79),(R Z5136 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1943 38),Z5859,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2998,(R (R (R Z7260 u18 18) u82 82) u108 108),Z2998,Z2998⟩,Z3861⟩,⟨⟨Z1167,(R Z5255 u84 84),Z1167,Z1167⟩,⟨(R Z2240 u108 108),(R (R Z6198 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,(R Z7844 u108 108),Z3200,Z3200⟩,(R Z4246 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4370,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1285,(R Z5288 u84 84),Z1285,Z1285⟩,⟨Z2331,(R (R Z6232 u18 18) u82 82),Z2331,Z2331⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z239 65),(R Z4758 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1465,Z5541,Z1465,Z1465⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6876 u108 108),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3462⟩,⟨⟨(R u76 Z599 76),Z4899,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1797,Z5729,Z1797,Z1797⟩,⟨(R u63 Z2826 63),(R (R Z7176 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5180 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2063 104),(R Z6011 u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3051 127),Z7362,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5310 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2364,Z6621,Z2364,Z2364⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z335 79),(R Z4781 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1506,Z5581,Z1506,Z1506⟩,⟨(R u113 Z2635 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3542⟩,⟨⟨(R u79 Z660 79),(R Z5088 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u52 Z1828 52),Z5752,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u104 Z2899 104),(R (R Z7217 u18 18) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3763⟩,⟨⟨Z1023,(R Z5211 u84 84),Z1023,Z1023⟩,⟨(R Z2107 u42 42),Z6095,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3110,(R Z7706 u94 94),Z3110,Z3110⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,Z5463,Z1382,Z1382⟩,⟨Z2454,Z6727,Z2454,Z2454⟩,(R u127 Z3297 127)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4833,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1606,Z5640,Z1606,Z1606⟩,⟨Z2700,Z6995,Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u15 Z741 15),(R Z5114 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5787,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5233 u84 84),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z6172 u18 18) u82 82),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3162 127),Z7747,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4209 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4692,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1412,Z5519,Z1412,Z1412⟩,⟨(R u113 Z2525 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4862,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5670,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2765 38),Z7032,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3666⟩,⟨⟨(R u15 Z760 15),(R Z5142 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5864,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨Z3004,(R (R Z7268 u18 18) u82 82),Z3004,Z3004⟩,Z3873⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5260 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2250,(R (R Z6203 u18 18) u82 82),Z2250,Z2250⟩,Z3208,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4400,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1289,(R Z5298 u84 84),Z1289,Z1289⟩,⟨Z2344,Z6539,Z2344,Z2344⟩,(R u127 Z3251 127)⟩,⟨⟨(R u38 Z262 38),(R Z4766 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1490,Z5547,Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z6893 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z5059 u78 78) u84 84),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1809,Z5739,Z1809,Z1809⟩,⟨(R u127 Z2841 127),(R (R Z7180 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3732⟩,⟨⟨Z941,(R Z5184 u78 78),Z941,Z941⟩,⟨(R u104 Z2073 104),(R (R Z6035 u18 18) u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3062 127),Z7643,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4492,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1344,Z5420,Z1344,Z1344⟩,⟨Z2377,(R Z6655 u108 108),Z2377,Z2377⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z344 79),Z4808,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1513,Z5585,Z1513,Z1513⟩,⟨(R u52 Z2654 52),Z6923,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3561⟩,⟨⟨Z689,(R Z5099 u78 78),Z689,Z689⟩,⟨(R u52 Z1838 52),Z5766,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2912,(R (R (R Z7227 u18 18) u82 82) u94 94),Z2912,Z2912⟩,Z3769⟩,⟨⟨(R u86 Z1051 86),(R Z5218 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2113 106),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7723 u94 94) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z139,Z4576,Z139,Z139⟩,⟨Z1392,Z5472,Z1392,Z1392⟩,⟨Z2477,(R (R Z6737 u74 74) u94 94),Z2477,Z2477⟩,Z3316⟩,⟨⟨Z406,Z4844,Z406,Z406⟩,⟨Z1629,Z5650,Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z7000,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩,⟨⟨(R u79 Z745 79),(R Z5124 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1929 38),Z5827,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2986 u42 42),(R (R (R Z7247 u18 18) u82 82) u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3831⟩,⟨⟨(R Z1151 u24 24),(R Z5242 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2197,(R (R Z6186 u18 18) u82 82),Z2197,Z2197⟩,⟨(R u127 Z3166 127),Z7764,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4216 u84 84)⟩⟩,⟨⟨⟨Z194,Z4714,Z194,Z194⟩,⟨(R u76 Z1426 76),Z5526,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2529 113),(R Z6830 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3394⟩,⟨⟨Z512,Z4866,Z512,Z512⟩,⟨(R u106 Z1752 106),Z5704,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u86 Z2783 86),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3677⟩,⟨⟨(R u15 Z767 15),(R Z5146 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),Z5868,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u106 Z3008 106),(R (R Z7281 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3879⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5265 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z6212 u18 18) u82 82),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3215,Z4322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26664 ok26664)
