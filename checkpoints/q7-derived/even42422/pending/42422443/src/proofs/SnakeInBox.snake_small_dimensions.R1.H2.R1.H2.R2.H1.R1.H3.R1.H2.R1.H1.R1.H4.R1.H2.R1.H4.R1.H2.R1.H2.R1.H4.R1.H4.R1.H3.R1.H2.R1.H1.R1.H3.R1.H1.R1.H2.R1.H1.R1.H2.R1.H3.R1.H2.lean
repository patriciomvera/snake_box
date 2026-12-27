import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s34391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 837769592691966006) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442498) (lf 9002812823478508863496) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679219) (lf 8560118003799113007142) (lf 7852679219) (lf 7852679219))) (node (node (lf 79791760605869320014209030) (lf 1135001675037114412) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538393350187) (lf 882810539452432392) (lf 33538393350187) (lf 33538393350187)) (node (lf 8929188018558074372242) (lf 801717702841729036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554745) (lf 1044942872669356080) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956877) (lf 11274616856) (lf 9731956877) (lf 9731956877)) (node (lf 4094107685) (lf 882810541734133802) (lf 4094107685) (lf 4094107685)) (node (lf 778327) (lf 882786895388868628) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 882808888305942588) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 92363808948264) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 5460866824533992112136) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129453998121) (lf 97859890708516) (lf 62129453998121) (lf 62129453998121)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 136351925076026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107521035) (lf 7453367386077380771848) (lf 6107521035) (lf 6107521035)) (node (lf 8389566579) (lf 801734195516145706) (lf 8389566579) (lf 8389566579))) (node (node (lf 10403029131) (lf 14631067738) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 909832137485139980) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416787) (lf 828739304498331660) (lf 16443416787) (lf 16443416787)) (node (lf 8389615707) (lf 134148204101680) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 14227767320) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 1004406082942500914) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 6936804515414115024916) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 9002920942854914785348) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 981877083783888936) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 6567707497755597504520) (lf 4094009373) (lf 4094009373)) (node (lf 1080992019110461608) (lf 1044932977064558628) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 774708755769425936) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 136353267253326) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 666609713886167052) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863572) (lf 8560172049193664806954) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3020136461) (lf 1116971880478343184) (lf 3020136461) (lf 3020136461)) (node (lf 26941189333009) (lf 891817739512496148) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650887) (lf 9002956940865608237068) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658419772) (lf 909824988512075826) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85771907383428) (lf 85768349794332) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 122607895412792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 7453367392674450538516) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 1098989367538319434) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 116559775957036) (lf 270359) (lf 270359)) (node (lf 516151) (lf 891787497707962376) (lf 516151) (lf 516151)) (node (lf 7584194661) (lf 891820483057057828) (lf 7584194661) (lf 7584194661)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 13087604776) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (node (lf 1966224) (lf 882782497342259212) (lf 1966224) (lf 1966224)) (node (lf 16577880247) (lf 846777889042399280) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 9150404794865009737744) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 122608163455012) (lf 133603213598867) (lf 133603213598867)) (node (lf 16846119115) (lf 747678905225494548) (lf 16846119115) (lf 16846119115)) (node (lf 1007735) (lf 882806689282687032) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 774711497971826728) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16644513974) (lf 909835989198389318) (lf 16644513974) (lf 16644513974)) (node (lf 7986798663) (lf 91262686642212) (lf 7986798663) (lf 7986798663)) (lf 3227941)) (node (node (lf 1564815) (lf 12214255662) (lf 1564815) (lf 1564815)) (node (lf 125358554259650) (lf 765686710691774472) (lf 125358554259650) (lf 125358554259650)) (node (lf 1080995317913796814) (lf 127550597431332) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 7453313342881852227592) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577896691) (lf 7305793449980110340134) (lf 16577896691) (lf 16577896691))) (node (node (lf 756683911430455428) (lf 12215148598) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 1044940126038065160) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 891789696731316236) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283625) (lf 945864778902454320) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805715085) (lf 94562832187416) (lf 10805715085) (lf 10805715085)) (node (lf 7852204069) (lf 105015306240048) (lf 7852204069) (lf 7852204069)) (node (lf 1827023) (lf 1044916484390125588) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 9002902924058358759484) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 102265856147496) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 6789032397843495747592) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 108807751456828358694338600) (lf 108856349163556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506485))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 963872581281824826) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 9002893888271801679880) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389566565) (lf 891806189405732906) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624270987) (lf 16107044899) (lf 13624270987) (lf 13624270987)) (node (lf 12617883818) (lf 105013292859412) (lf 12617883818) (lf 12617883818)) (node (lf 16443416773) (lf 8560136003903971360780) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 9002857882564526833714) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 16107044888) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 1044940128856637490) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 7748461254658811691028) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1098986069003436100) (lf 3482023) (lf 3482023))) (node (node (lf 12684861595) (lf 9150666016837537234984) (lf 12684861595) (lf 12684861595)) (node (lf 103916399599773) (lf 7305577260705321746440) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925227) (lf 882806686598234148) (lf 1925227) (lf 1925227)) (lf 3293511))) (node (node (node (lf 882786900221427845) (lf 94568939094040) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128457) (lf 136353669906516) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714443) (lf 7231790286609372577804) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 9002902914162754109482) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049483) (lf 92368640737296) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695672361) (lf 1044940126843371540) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711868629) (lf 747678904554389524) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025498824900668) (lf 1044932977333436466) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 116558702747780) (lf 10469572636) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825655833) (lf 105015977803836) (lf 3825655833) (lf 3825655833)) (node (lf 7315693605) (lf 7453376399873705295892) (lf 7315693605) (lf 7315693605)) (lf 3424537)) (node (node (lf 188431) (lf 131952938975276) (lf 188431) (lf 188431)) (node (lf 565315) (lf 74774038741000) (lf 565315) (lf 565315)) (node (lf 8389501029) (lf 107759387836452) (lf 8389501029) (lf 8389501029)) (lf 3277139))) (node (node (node (lf 13745036271623) (lf 837764099630121004) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 119853210615880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 1044912086343516172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 1044936275599491120) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 116557896908816) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 115461539381284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 8560036929110215540756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 891813888537444408) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598996) (lf 774711499716657192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 108864469827654) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 882796790993436708) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 2214830097) (lf 1080966172666970158) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 846751500763267080) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 70926084153393) (lf 7231889380094826070054) (lf 70926084153393) (lf 70926084153393)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 136351656640566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237857281687620) (lf 9002839845076273135624) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577880275) (lf 882796793678037030) (lf 16577880275) (lf 16577880275))) (node (node (lf 92368641532038) (lf 589859) (lf 92368641532038) (lf 92368641532038)) (node (lf 33538393350181) (lf 105012755988492) (lf 33538393350181) (lf 33538393350181)) (node (lf 1531270608053633044) (lf 1098955282677366796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905641238713) (lf 945866977925742640) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812111379) (lf 376856) (lf 1812111379) (lf 1812111379)) (node (lf 7852236821) (lf 111063492804656) (lf 7852236821) (lf 7852236821)) (node (lf 1585337444088922144) (lf 6936777493816350752788) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050873) (lf 1044938474891575356) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 116559507521576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 7453115184498247565320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789404841) (lf 7248150564) (lf 132506789404841) (lf 132506789404841)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 14630469704) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053955576127045770) (lf 909801898767892488) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905641320661) (lf 6789203553321033809962) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12617883788) (lf 105013292957716) (lf 12617883788) (lf 12617883788)) (node (lf 14295802005) (lf 8560172032700990390284) (lf 14295802005) (lf 14295802005)) (node (lf 16846315707) (lf 8560172053591711318066) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946361877) (lf 113256140750872) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669479) (lf 1004406083345154104) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 7231970434992514236436) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 9002956972751445442630) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 1135001672419229740) (lf 10805813389) (lf 10805813389)) (node (lf 103916332482716) (lf 9002677715489687502856) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040943819) (lf 101162317971492) (lf 16040943819) (lf 16040943819)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 1597464) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 138552827412566) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714383) (lf 666609717912698892) (lf 16040714383) (lf 16040714383)) (node (lf 8121147447) (lf 9003056036550084984874) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 94567664025616) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126824) (lf 105014500835364) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2031830) (lf 828743699055018004) (lf 2031830) (lf 2031830)) (node (lf 17249050869) (lf 7305757431078695960632) (lf 17249050869) (lf 17249050869))) (node (node (lf 3691192343) (lf 119857237147676) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 891820491177246788) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 8560199058696801173524) (lf 16443580645) (lf 16443580645)) (lf 3440925)) (node (node (lf 1319055) (lf 1116987273641525292) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 7231871349203642138632) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 1044943972181000228) (lf 7584211023) (lf 7584211023)) (lf 3490133))) (node (node (node (lf 40133852209157) (lf 13087637548) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167022219) (lf 860264503768612872) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 9002758782482003574796) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259515496) (lf 891816085010481200) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 3825623061) (lf 134155384815652) (lf 3825623061) (lf 3825623061)) (node (lf 16980287645) (lf 7231889370199221420052) (lf 16980287645) (lf 16980287645)) (node (lf 2105535) (lf 9002920936257845018680) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 8043555127638289121320) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 111063493083210) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911047) (lf 1098969576328445988) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 6509830161) (lf 14362001454) (lf 6509830161) (lf 6509830161)) (node (lf 43435608825863) (lf 1044909887320358920) (lf 43435608825863) (lf 43435608825863)) (node (lf 13577380161132323209264) (lf 882796790993518630) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 819747502366670982) (lf 117660227125306) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663051) (lf 8560136001704948105224) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 8560199068592405823526) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 13826023502) (lf 5033271307) (lf 5033271307)) (node (lf 59927477755949) (lf 860288693293219852) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916741) (lf 7231952416195958210572) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 115455969345584) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659219) (lf 1080963973643681816) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950965997588) (lf 134153237332016) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 876647) (lf 7748434233061047418900) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 891820485607211076) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962132) (lf 131952670539816) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8389107771) (lf 666607514057605128) (lf 8389107771) (lf 8389107771)) (node (lf 136904835899561) (lf 882803388063301668) (lf 136904835899561) (lf 136904835899561)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 16912449608) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315480589) (lf 9003056017858387312648) (lf 7315480589) (lf 7315480589)) (node (lf 136905641205973) (lf 828755797172748330) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 24740957921293) (lf 116553870278691) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 1004403881905946644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248573974) (lf 891789699281633292) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 7748524321546269409330) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946329093) (lf 92369446043676) (lf 1946329093) (lf 1946329093)) (node (lf 135801968320663) (lf 909832140437930040) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 8560136008302017871892) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 8560235117180634153034) (lf 3293453) (lf 3293453))) (node (node (lf 12684861589) (lf 9297978762848117375020) (lf 12684861589) (lf 12684861589)) (node (lf 1135011022429847708) (lf 801715503818375176) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15772246187) (lf 909830483788398628) (lf 15772246187) (lf 15772246187)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 774711497837576227) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580040) (lf 138553095848026) (lf 127554691580040) (lf 127554691580040)) (node (lf 1687696) (lf 76969035464716) (lf 1687696) (lf 1687696)) (node (lf 16712130791) (lf 882803388063301680) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907479523466) (lf 9664053264) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959873587) (lf 122607492284452) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844702937114) (lf 909808493555646484) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153060609606975676) (lf 7305793459875714990136) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 138548935098396) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 107759387836479) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892455) (lf 1044916484659019796) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 1564827) (lf 9298140892434703007788) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 9002758780282980319240) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 1044946171204288548) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 927848737165393964) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 105012487651336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 7305676342096147333132) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 1098981670956531760) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035244966473436872716) (lf 1134986279256850448) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7852236851) (lf 105014769352746) (lf 7852236851) (lf 7852236851)) (node (lf 16913219740) (lf 9002776801278559600660) (lf 16913219740) (lf 16913219740)) (node (lf 2023663) (lf 1098979471933669432) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 9297933724652820332584) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 127556167499880) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 882798990016725028) (lf 15503777959) (lf 15503777959)) (lf 3408175)) (node (node (lf 319523) (lf 16643981358) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 7231925392399170682888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140753663541480) (lf 1098969576328527910) (lf 140753663541480) (lf 140753663541480)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 12214403126) (lf 1466531) (lf 1466531)) (node (lf 963883583311200390) (lf 6936804508817045258248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986896947) (lf 828753598149492774) (lf 7986896947) (lf 7986896947))) (node (node (lf 79791760605869320014209028) (lf 1135014320024813612) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055131661) (lf 891817738707189768) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929206032956583854226) (lf 828739301008605196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130793) (lf 107759387836464) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956873) (lf 94561087356952) (lf 9731956873) (lf 9731956873)) (node (lf 4094107669) (lf 891817740988891178) (lf 4094107669) (lf 4094107669)) (node (lf 778319) (lf 891794094777827348) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 9002893916859104002108) (lf 2105473) (lf 2105473))) (node (node (lf 12550643867) (lf 100066832859176) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 630578717038575624) (lf 138001260109995) (lf 138001260109995)) (node (lf 66527500509225) (lf 101158828245028) (lf 66527500509225) (lf 66527500509225)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 7748515291257270468616) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867093) (lf 828755793683021866) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 14631329882) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723149) (lf 1044940126306500620) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745093) (lf 9002839847275296391180) (lf 1745093) (lf 1745093)) (node (lf 8389615675) (lf 6936804531906789441586) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 14362001432) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 882810542271004722) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925349) (lf 7231952420594004721684) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 9002956971651933814852) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 92365419773992) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107757) (lf 6789068426640514777096) (lf 8389107757) (lf 8389107757)) (node (lf 1117020816129425576) (lf 97863783039012) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 10939924496) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 138552290541646) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339945998) (lf 6567707499954620760076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117027414004498644) (lf 882798992701292586) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 80999653353768227677749252) (lf 702640709794234384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 909832138022010900) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430036119) (lf 1044912086612508684) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227619388) (lf 9002920932959310135346) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 116558702747794) (lf 100066027552796) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 1098983324787834936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 8560172037099036901396) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 1044950569519480914) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 117659287601196) (lf 270351) (lf 270351)) (node (lf 516143) (lf 909801896485879816) (lf 516143) (lf 516143)) (node (lf 8389533805) (lf 909834881834975268) (lf 8389533805) (lf 8389533805)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 92369916067880) (lf 13356032135) (lf 13356032135)) (node (lf 32438747504683) (lf 138554572243056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 891789696731217932) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 882806686598234160) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 102264245534736) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 107764957872164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698504347) (lf 6789149498030877360148) (lf 14698504347) (lf 14698504347)) (node (lf 1007727) (lf 9002893914660080746552) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301641) (lf 6715389554328785485864) (lf 31337759301641) (lf 31337759301641)) (node (lf 136351858475176) (lf 945864786217418822) (lf 136351858475176) (lf 136351858475176)) (node (lf 7986798631) (lf 801731996492808228) (lf 7986798631) (lf 7986798631)) (lf 3309861)) (node (node (lf 8191210140627507527822) (lf 1080963973643681838) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 116561454579844) (lf 9002776794681489833992) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974385) (lf 1099005860212703268) (lf 1974385) (lf 1974385)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 119858981978166) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 7748461248061741924360) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846332147) (lf 7453367402570055188518) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174032212100) (lf 13087719478) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964965) (lf 105012488142856) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 909804095509233676) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018101) (lf 1044943972181000240) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805715081) (lf 927836086473162776) (lf 10805715081) (lf 10805715081)) (node (lf 7852204053) (lf 105015708942384) (lf 7852204053) (lf 7852204053)) (node (lf 193522637217886) (lf 81371108605972) (lf 193522637217886) (lf 193522637217886)) (node (lf 8658034801) (lf 8560199080687033729084) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 837761894499958824) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 6936606350433440595976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205487591464) (lf 111055640854564) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 13825065032) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461643) (lf 891787500258377736) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389566549) (lf 1044928579018031146) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (node (lf 11611226252) (lf 122605478903828) (lf 11611226252) (lf 11611226252)) (node (lf 14295802005) (lf 846753703007846412) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 7305793456577180106802) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 16643981336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 105015306715186) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 8560117993903508357140) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 8560199086184591867974) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 9298239969427482083368) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021037) (lf 7453151213295266594824) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742795) (lf 891813885987192868) (lf 7315742795) (lf 7315742795)) (lf 3342663))) (node (node (node (lf 1105927) (lf 107213926793240) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 138552693194836) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197967) (lf 7305577262904345001996) (lf 13893197967) (lf 13893197967)) (node (lf 8121147507) (lf 909820590465564714) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321394720901) (lf 756683907067609104) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695672337) (lf 105013293449236) (lf 62125695672337) (lf 62125695672337)) (node (lf 16644751572) (lf 765693303332306964) (lf 16644751572) (lf 16644751572)) (node (lf 16980599029) (lf 9003056040948131495986) (lf 16980599029) (lf 16980599029))) (node (node (lf 1237015) (lf 113260167282716) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 1098983325056270396) (lf 8120639543) (lf 8120639543)) (node (lf 7852564549) (lf 8560181044298291658772) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 86441664369572614215221262) (lf 136350985551916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 1098953083654012936) (lf 581699) (lf 581699)) (node (lf 8389500973) (lf 1098986069003108388) (lf 8389500973) (lf 8389500973)) (lf 3293523))) (node (node (node (lf 40133315338247) (lf 11543085091) (lf 40133315338247) (lf 40133315338247)) (node (lf 102815948431499) (lf 1117024657037197384) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438002440724053245970) (lf 76973061996556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 101162317971504) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 117657408552976) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 127556167467044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980336853) (lf 747678909252026388) (lf 16980336853) (lf 16980336853)) (node (lf 2105591) (lf 9002902921859335503928) (lf 2105591) (lf 2105591))) (node (node (lf 10330428896601853558792) (lf 7600833269868454576168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 108858899685446) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 909818389160312868) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 6509830173) (lf 589870) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 882780298319101960) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242088) (lf 801731996492890150) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 138550679928886) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477220814650114056) (lf 7231970428395444469768) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577880243) (lf 7453376409769309945894) (lf 16577880243) (lf 16577880243))) (node (node (lf 92368641532036) (lf 1335368) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941055082509) (lf 860280996711710732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685304852) (lf 8560090967907697573900) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712114361) (lf 1044946171204288560) (lf 16712114361) (lf 16712114361))) (node (node (lf 3422724115) (lf 6442827800) (lf 3422724115) (lf 3422724115)) (node (lf 7852040213) (lf 115461539381296) (lf 7852040213) (lf 7852040213)) (node (lf 1585337444088922144) (lf 7231925398996240449556) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050865) (lf 9003056046445689634876) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 8559919828922833928200) (lf 1548349) (lf 1548349)) (node (lf 136904835915945) (lf 134148203610148) (lf 136904835915945) (lf 136904835915945)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 786504) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 9002920909869565952008) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104664576213) (lf 7231925411090868355114) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155085) (lf 16644595832) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 860285395295158292) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416725) (lf 882782500026875916) (lf 16443416725) (lf 16443416725)) (node (lf 16846250203) (lf 882803390747803698) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 116554675683352) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 882810542673657912) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 7305757411287486660628) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1044943972449714246) (lf 3293449) (lf 3293449))) (node (node (lf 12684894365) (lf 100067101294636) (lf 12684894365) (lf 12684894365)) (node (lf 138551150198956) (lf 747672307484622856) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040943787) (lf 1098979471933243428) (lf 16040943787) (lf 16040943787)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 774708756574732316) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 14630518874) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 9002677717688710758412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896951) (lf 1098971775352274986) (lf 7986896951) (lf 7986896951))) (node (node (lf 6346382602072256233604) (lf 774698305577123856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494582086001678942224) (lf 105014769303588) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2031828) (lf 846758097832935444) (lf 2031828) (lf 2031828)) (node (lf 141304224719037) (lf 8560136028093227171896) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838675991) (lf 10469769244) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 891820484734795844) (lf 3825541145) (lf 3825541145)) (node (lf 15638241477) (lf 909808495837659156) (lf 15638241477) (lf 15638241477)) (lf 3473693)) (node (node (lf 1564833) (lf 1135001672419442732) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 7453232278088559411208) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 108858899480612) (lf 7584210991) (lf 7584210991)) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 94568939323436) (lf 22541666230281) (lf 22541666230281)) (node (lf 837764100167843978) (lf 860268901815189512) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 133605092925651) (lf 765688905688498188) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445950943288) (lf 909830483788398640) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 26939175837705) (lf 136349106503696) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204083) (lf 860285396503117862) (lf 7852204083) (lf 7852204083)) (node (lf 16913219796) (lf 7453250299084138692628) (lf 16913219796) (lf 16913219796)) (node (lf 2056439) (lf 9002956965054864048184) (lf 2056439) (lf 2056439))) (node (node (lf 1946378259) (lf 774711501327269928) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 1098989372571549770) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 93461709930532) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 10805813393) (lf 14630469678) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 74774038839304) (lf 56630687899719) (lf 56630687899719)) (node (lf 13577380161132188991536) (lf 891803990382477350) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 1035927981128999074) (lf 119859250413626) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6107553867) (lf 846751503984590856) (lf 6107553867) (lf 6107553867)) (node (lf 9224480056519836713138) (lf 9002920926362240368678) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033385995) (lf 14228676692) (lf 5033385995) (lf 5033385995)) (node (lf 59926672416781) (lf 1004403881369075724) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416787) (lf 7305739392490930634764) (lf 16443416787) (lf 16443416787)) (node (lf 16712016057) (lf 1098993765584617520) (lf 16712016057) (lf 16712016057))) (node (node (lf 10403094675) (lf 12482723864) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 860288695843356722) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 8560090972305744085012) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 9002902928456405270596) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799962124) (lf 136350717116456) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 6124985639985762959368) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803241) (lf 891810587452260388) (lf 136905372803241) (lf 136905372803241)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 89619861536784) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 116562057658446) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315431437) (lf 1098953083654602760) (lf 7315431437) (lf 7315431437)) (node (lf 139104664461525) (lf 9002839863767970807850) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946296333) (lf 702640708586242064) (lf 1946296333) (lf 1946296333)) (node (lf 26941189365801) (lf 860290892853379092) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134471) (lf 9002902897670079692812) (lf 14430134471) (lf 14430134471)) (node (lf 2072701) (lf 9002902918560800620594) (lf 2072701) (lf 2072701))) (node (node (lf 5704491029) (lf 7822176177757792567324) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 945860937456959544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 846758101054357524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 9002956974950468698186) (lf 3375377) (lf 3375377))) (node (node (lf 12684861581) (lf 102266124582956) (lf 12684861581) (lf 12684861581)) (node (lf 138551150084252) (lf 828737101985251336) (lf 138551150084252) (lf 138551150084252)) (node (lf 1126030764498567338) (lf 1044938474622779428) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 774711505823563816) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 16107044960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16107815056) (lf 801717702841630732) (lf 16107815056) (lf 16107815056)) (node (lf 16712130775) (lf 945853783786012720) (lf 16712130775) (lf 16712130775))) (node (node (lf 774704907278172292) (lf 79169669414928) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 105015708942372) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698569931) (lf 1044916484390027284) (lf 14698569931) (lf 14698569931)) (node (lf 1056891) (lf 7453367412465659838520) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 927827291588378652) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 107764958199876) (lf 136901614297257) (lf 136901614297257)) (node (lf 7986815079) (lf 9003056024455457079316) (lf 7986815079) (lf 7986815079)) (lf 3490079)) (node (node (lf 1826971) (lf 1135001672419639340) (lf 1826971) (lf 1826971)) (node (lf 5704851525) (lf 765686706665242632) (lf 5704851525) (lf 5704851525)) (node (lf 16175194319) (lf 111057922768932) (lf 16175194319) (lf 16175194319)) (lf 3391835))) (node (node (node (lf 79790579942186610048679940) (lf 963864889196724268) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 860285394489851912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092909203) (lf 8560054939110678544396) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710125199416) (lf 891820483057057840) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035244966473436872712) (lf 10469212184) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3422855189) (lf 860285396771553322) (lf 3422855189) (lf 3422855189)) (node (lf 16913170588) (lf 801722100888240148) (lf 16913170588) (lf 16913170588)) (node (lf 2023615) (lf 7305793462074738245692) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 819747494782418984) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 1099005865245966440) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908841) (lf 891806189405683748) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 352291) (lf 16912449582) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 7453286321284087955464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990771) (lf 6789203551122010554406) (lf 1990771) (lf 1990771)) (lf 3309929))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 113261912113206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 7231952413996934955016) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255332403) (lf 9002839861568947552294) (lf 8255332403) (lf 8255332403))) (node (node (lf 92918464454791) (lf 1335342) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416811) (lf 909832137216704520) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929206034056095482002) (lf 846753699786522636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 1098986069003108400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88520417976457) (lf 819749693805658136) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236857) (lf 105014769844266) (lf 7852236857) (lf 7852236857)) (node (lf 1827035) (lf 909808493555744788) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 8560181066288524214332) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 819747495990444072) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 6272523563778688778248) (lf 138001260109979) (lf 138001260109979)) (node (lf 108807751488355205487820840) (lf 103358119936036) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326257))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 102261024423994) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8560172030501967134728) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389599349) (lf 846770192460939306) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624254603) (lf 1335392) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 105012756578316) (lf 103915460059277) (lf 103915460059277)) (node (lf 2007253) (lf 7231970430594467725324) (lf 2007253) (lf 2007253)) (node (lf 8255135803) (lf 7231952437086679138354) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 14630469656) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1004410480989077554) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 7305739396888977145876) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1044942872938086468) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 1080956277062631464) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 6936642379230459625480) (lf 8389107741) (lf 8389107741)) (node (lf 1117024664621465768) (lf 1098976173398310948) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 9664225296) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 14227865684) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920488879339913230) (lf 6789068428839538032652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135041812513980628) (lf 7453376411968333201450) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86321394720907) (lf 85771570872336) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695688721) (lf 1004413777510744084) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650839) (lf 9003056020057410568204) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025499227553852) (lf 8560235103986494619698) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 116558232961156) (lf 819740900531290140) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 1099000916973879352) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 882786898073387028) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1098993765584830546) (lf 3375385) (lf 3375385))) (node (node (lf 221207) (lf 119858310889516) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 945830694041714696) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 945863679390810148) (lf 68727060930605) (lf 68727060930605)) (lf 3195219))) (node (node (node (lf 7305658333200028598407) (lf 94568939110444) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 138555109113976) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033618231379) (lf 909804095509135372) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 891813885987192880) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 9664266256) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 108864469516324) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16846119067) (lf 6936723450620822208532) (lf 16846119067) (lf 16846119067)) (node (lf 974959) (lf 7453376419664914595896) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 6862963506918730334248) (lf 31337759285257) (lf 31337759285257)) (node (lf 136351858475176) (lf 1044943978019749958) (lf 136351858475176) (lf 136351858475176)) (node (lf 6912794663) (lf 828753594659684388) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 1318945) (lf 12482723886) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 801715503818473480) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856946281) (lf 134148204101668) (lf 62129856946281) (lf 62129856946281)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 12214599734) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 8560117987306438590472) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662547) (lf 7748515307749944885286) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 12483584058) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723179) (lf 860268902083624972) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 1044912086343614476) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283577) (lf 108858899480624) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 720655664502898824) (lf 954857684640038936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4093943829) (lf 107764957872176) (lf 4093943829) (lf 4093943829)) (node (lf 193520556818464) (lf 1098959680723877908) (lf 193520556818464) (lf 193520556818464)) (node (lf 8658034785) (lf 909830486070214716) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 11274879016) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 7231754255613330292744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807751488355205353373736) (lf 115454224236580) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 14227767368) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173398212802) (lf 9002902895471056437256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676557187077582389332) (lf 93465736511530) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (node (lf 103365704237196) (lf 860278798225293332) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443416725) (lf 9002857861673805905932) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 7453367409167124955186) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 16912449560) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 1098983324385181746) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 828743702544842772) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 909835983628353606) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 819749693805674540) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 8559955857719852957704) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 909828284765110308) (lf 7315742763) (lf 7315742763)) (lf 3375433))) (node (node (node (lf 2617319431) (lf 100066497314840) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 14362083414) (lf 101716168335497) (lf 101716168335497)) (node (lf 16040714439) (lf 7453151215494289850380) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 9002920928561263624234) (lf 8121147495) (lf 8121147495))) (node (node (lf 95117487743109) (lf 8855193839290336739344) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695639569) (lf 1098983322371915796) (lf 62125695639569) (lf 62125695639569)) (node (lf 1753300) (lf 81367081975828) (lf 1753300) (lf 1753300)) (node (lf 139105067245757) (lf 1098976173398786098) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1677910035) (lf 116558702215196) (lf 1677910035) (lf 1677910035)) (node (lf 31339772715033) (lf 1099000917242314812) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564517) (lf 891794097328144404) (lf 7852564517) (lf 7852564517)) (lf 3277083)) (node (node (lf 1319067) (lf 138550008840236) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 747672308155727880) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630956) (lf 909835981346619428) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342675))) (node (node (node (lf 40133852209159) (lf 11544059948) (lf 40133852209159) (lf 40133852209159)) (node (lf 129205167038635) (lf 107764958093380) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 1098955282677268492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393785) (lf 1098979471933243440) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892706439) (lf 119856431841296) (lf 13892706439) (lf 13892706439)) (node (lf 4094107699) (lf 12818677796) (lf 4094107699) (lf 4094107699)) (node (lf 14698586269) (lf 9002758786880050085908) (lf 14698586269) (lf 14698586269)) (node (lf 2105583) (lf 8560199078488010473528) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598984) (lf 7822194198753371848744) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 1098987173548294214) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257863) (lf 1044926379994693668) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 2214797329) (lf 13825065006) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 891787497708060680) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577312605488510992432) (lf 828753594659766310) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 9150666024534118629430) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477237857281687560) (lf 7305757404690416893960) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846315731) (lf 891803992932794406) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 1597512) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 105012756086796) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531287650685190164) (lf 801717706734059532) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249018089) (lf 111057922768944) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570207763) (lf 12214255640) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950966112292) (lf 127556167467056) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 843877) (lf 7305712375291212873748) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 1098981670956924988) (lf 17249018097) (lf 17249018097))) (node (node (lf 85835946946058649289785356) (lf 119858042454056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 630578721870413832) (lf 4094124077) (lf 4094124077)) (node (lf 136905372803301) (lf 828760191729549348) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 16107044936) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315480645) (lf 9002956938666584981512) (lf 7315480645) (lf 7315480645)) (node (lf 139104933028069) (lf 7453286339975785627690) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140957195) (lf 16912769148) (lf 1140957195) (lf 1140957195)) (node (lf 91277957943850287122169870) (lf 1004400583371014164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 9002893890470824935436) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 9002893911361545863218) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677893637) (lf 117654187327512) (lf 1677893637) (lf 1677893637)) (node (lf 100617327796375) (lf 1004410481391730744) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925315) (lf 7453331363877431509012) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 9003056051943247773766) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 819749695013699628) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198940) (lf 765686706262540296) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 882808885621522468) (lf 16846250187) (lf 16846250187)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 131956025983066) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174932113) (lf 747674506507878412) (lf 16174932113) (lf 16174932113)) (node (lf 7986667575) (lf 828760191729549360) (lf 7986667575) (lf 7986667575))) (node (node (lf 702640716170477700) (lf 774698307187736592) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11216124826914660876304) (lf 12818186276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 882786895388770324) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 846777892263657528) (lf 17249050813) (lf 17249050813))) (node (node (lf 5838921751) (lf 131951865233436) (lf 5838921751) (lf 5838921751)) (node (lf 8120639529) (lf 909834889686761540) (lf 8120639529) (lf 8120639529)) (node (lf 16443547845) (lf 9002920916466635718676) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 1269911) (lf 9298086849239174463532) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 8560036922513145774088) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 1098987168514752548) (lf 7449731119) (lf 7449731119)) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 107213927022636) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204834) (lf 105012487553032) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 118211795902611) (lf 6936741460621285212172) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515448) (lf 1044938474622779440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035172900632860393480) (lf 138548129792016) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094058533) (lf 860288695038050342) (lf 4094058533) (lf 4094058533)) (node (lf 14631469212) (lf 8560054943508725055508) (lf 14631469212) (lf 14631469212)) (node (lf 2056431) (lf 1044936275868319800) (lf 2056431) (lf 2056431))) (node (node (lf 1946378251) (lf 8855211866882985787432) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 1099000918181838922) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 828755793682972708) (lf 16577781959) (lf 16577781959)) (lf 3326251)) (node (node (lf 10805805200) (lf 786478) (lf 10805805200) (lf 10805805200)) (node (lf 98530627489893313900199942) (lf 1098953083654111240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194345) (lf 909818389160394790) (lf 16175194345) (lf 16175194345)) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 12483035194) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7181295691) (lf 9002857859474782650376) (lf 7181295691) (lf 7181295691)) (node (lf 2007157) (lf 9003056034351061729318) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 14362632278) (lf 5033517067) (lf 5033517067)) (node (lf 33538124849165) (lf 860290892316508172) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916693) (lf 7453313345080875483148) (lf 14295916693) (lf 14295916693)) (node (lf 9445854497302812360888) (lf 127550597431344) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 589848) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1004403883919212594) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 801722104780570644) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 8560199085085080240196) (lf 3195139) (lf 3195139))) (node (node (lf 10478020865789331144716) (lf 138549740404776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860077) (lf 6272559592575707807752) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117024664621465828) (lf 909824986230177828) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 117661569302606) (lf 57727649128485) (lf 57727649128485)) (node (lf 182526178574348) (lf 666609713080860684) (lf 182526178574348) (lf 182526178574348)) (node (lf 9298276040563618513108) (lf 846770195682263082) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3020038157) (lf 774698303697911824) (lf 3020038157) (lf 3020038157)) (node (lf 26941189365777) (lf 1004406080929234964) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577650899) (lf 8560199054298754662412) (lf 16577650899) (lf 16577650899)) (node (lf 68727329366077) (lf 7748542335944778924082) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1044940129259290680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 9002857866071852417044) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 1044946171472969802) (lf 3440913) (lf 3440913))) (node (node (lf 6936696433977169445004) (lf 11543314476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 846751500763168776) (lf 1564735) (lf 1564735)) (node (lf 7584194667) (lf 103361341259812) (lf 7584194667) (lf 7584194667)) (lf 3440975))) (node (node (node (lf 13355835527) (lf 774711499381112872) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 16643981408) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16107815056) (lf 828739301008506892) (lf 16107815056) (lf 16107815056)) (node (lf 16712130743) (lf 97863783039024) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907479523460) (lf 963849490866225168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213631667) (lf 122607894986788) (lf 133603213631667) (lf 133603213631667)) (node (lf 16846119123) (lf 81371108507668) (lf 16846119123) (lf 16846119123)) (node (lf 1056887) (lf 7748515317645549535288) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 954848889352650780) (lf 14429642887) (lf 14429642887)) (node (lf 12416630952) (lf 107759388057668) (lf 12416630952) (lf 12416630952)) (node (lf 7047274567) (lf 1098959680724369428) (lf 7047274567) (lf 7047274567)) (lf 3178789)) (node (node (lf 1237135) (lf 9150666019036560490540) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 7231889363602151653384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943823) (lf 1098989367538040868) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 963877534184423468) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 860288693024784392) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 765688909715030028) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554793) (lf 909834881834975280) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035244966473436856328) (lf 85768349646872) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 7852154917) (lf 860288695306485802) (lf 7852154917) (lf 7852154917)) (node (lf 794719) (lf 828743699055116308) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 7453367414664683094076) (lf 1958111) (lf 1958111))) (node (node (lf 85232590957988797898440714) (lf 837761893560336424) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399583387) (lf 134153237332076) (lf 103916399583387) (lf 103916399583387)) (node (lf 66528037642313) (lf 1044928579017981988) (lf 66528037642313) (lf 66528037642313)) (lf 3506479)) (node (node (lf 417827) (lf 6443040814) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 7748434226463977652232) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255348851) (lf 7231925408891845099558) (lf 8255348851) (lf 8255348851)) (lf 3342697))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 7305739390291907379208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7718199347) (lf 846767996659007526) (lf 7718199347) (lf 7718199347))) (node (node (lf 92918464454789) (lf 1597486) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898341) (lf 945860934235734024) (lf 33538124898341) (lf 33538124898341)) (node (lf 1744981) (lf 882782497342357516) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 909835981346619440) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 11543085080) (lf 9731940489) (lf 9731940489)) (node (lf 3825508373) (lf 1098983323848310826) (lf 3825508373) (lf 3825508373)) (node (lf 1827031) (lf 945837291111579668) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 891816087560699964) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 7600878305864728363048) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 630578717843881992) (lf 138001260044443) (lf 138001260044443)) (node (lf 108807456308923179341512744) (lf 107756703318052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 927843784262795322) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 882780301003620360) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121131093) (lf 882798990016774186) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476787339) (lf 1597536) (lf 11476787339) (lf 11476787339)) (node (lf 103365704237196) (lf 1098983321835044876) (lf 103365704237196) (lf 103365704237196)) (node (lf 1745045) (lf 7453331359479384997900) (lf 1745045) (lf 1745045)) (node (lf 16980599027) (lf 9002839868166017318962) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 786456) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 891817741525762098) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 7453313349478921994260) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 9003056050843736145988) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 1116985074618466344) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 7231790284410349322248) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621449384) (lf 846777889042399268) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 131955623329876) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893198023) (lf 6936642381429482881036) (lf 13893198023) (lf 13893198023)) (node (lf 1135043461982748884) (lf 891806191956049962) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 95117487743115) (lf 6346436645261274316816) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055115281) (lf 945860935041040404) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798001593970114710) (lf 1098955282677858316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 9002956961756329164850) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 954848892909928580) (lf 102265050841116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 882810542942093372) (lf 3825655849) (lf 3825655849)) (node (lf 7315693637) (lf 9002893894868871446548) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 1099005860212736104) (lf 3408153) (lf 3408153))) (node (node (lf 221199) (lf 11543511084) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 1044909887320260616) (lf 1564855) (lf 1564855)) (node (lf 7584194605) (lf 1044942872669356068) (lf 7584194605) (lf 7584194605)) (lf 3227987))) (node (node (node (lf 1122313) (lf 107213926809644) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 113256140750920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 945832893064970252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 909828284765110320) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 113259361976336) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 111063492804644) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407790235) (lf 7231871355800711905300) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 8560181064089500958776) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330320810210796666888) (lf 94569274638376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16644513960) (lf 108858899480639) (lf 16644513960) (lf 16644513960)) (node (lf 108203214782563847118569510) (lf 846767993437601828) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3162407)) (node (node (lf 2214830105) (lf 102261024309294) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 828737101985349640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722695729) (lf 765703199339659302) (lf 62129722695729) (lf 62129722695729)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 131953610063926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 828737105475076104) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 8560172046994641551398) (lf 16443662515) (lf 16443662515))) (node (node (lf 92368171745412) (lf 13087752250) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403964941) (lf 1004384090159480844) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 76973062094860) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114409) (lf 1098987168514752560) (lf 16712114409) (lf 16712114409))) (node (node (lf 1204243) (lf 963864884028997656) (lf 1204243) (lf 1204243)) (node (lf 7852236837) (lf 108864469516336) (lf 7852236837) (lf 7852236837)) (node (lf 1585337444088922144) (lf 6789203541226405904404) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969249) (lf 8560235109484052758588) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 113260972589096) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 7305541231908302716936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803303) (lf 127550328537124) (lf 136905372803303) (lf 136905372803303)) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 14362001480) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 8560199052099731406856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104933028083) (lf 1098971775351783466) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 103365704237196) (lf 860280997248581652) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443416773) (lf 7305793435686459179020) (lf 16443416773) (lf 16443416773)) (node (lf 16846315739) (lf 7748515314347014651954) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946329107) (lf 6443040792) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 1099000916571226162) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 9002839851673342902292) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 9002920943954426413126) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 11543101484) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 666607518889443336) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181262891) (lf 1044936275599491108) (lf 7181262891) (lf 7181262891)) (lf 3424585))) (node (node (node (lf 4764803079) (lf 1335320) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 136353804124246) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165199) (lf 8559955859918876213260) (lf 13893165199) (lf 13893165199)) (node (lf 8121147479) (lf 1044928579286925354) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 6715389541134645952528) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 1099000914557960212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644751572) (lf 801722100888141844) (lf 16644751572) (lf 16644751572)) (node (lf 16980598973) (lf 7231970454783723536440) (lf 16980598973) (lf 16980598973))) (node (node (lf 1677910023) (lf 117658213859356) (lf 1677910023) (lf 1677910023)) (node (lf 66524279136297) (lf 891820483057057855) (lf 66524279136297) (lf 66524279136297)) (node (lf 6778560549) (lf 9002902902068126203924) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 1319063) (lf 94564443029548) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 6789149491433807593480) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 945864778902454308) (lf 1957999) (lf 1957999)) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 11543273516) (lf 13745036271621) (lf 13745036271621)) (node (lf 129204227498123) (lf 134153237332063) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020456222074355730) (lf 8560036924712169029644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 882808885621522480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 927820697673220230) (lf 9664462864) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825623077) (lf 134153237332004) (lf 3825623077) (lf 3825623077)) (node (lf 16980336797) (lf 6936741465019331723284) (lf 16980336797) (lf 16980336797)) (node (lf 2105567) (lf 909828287046959160) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345582600) (lf 7895981175048344272936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94902964506261946789871642) (lf 1044946177043005514) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638257831) (lf 91266713174052) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 6509830169) (lf 14227767342) (lf 6509830169) (lf 6509830169)) (node (lf 56630151028807) (lf 909801896485978120) (lf 56630151028807) (lf 56630151028807)) (node (lf 13577380161132323242032) (lf 846767993437683750) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 12482838586) (lf 127004935774343) (lf 127004935774343)) (node (lf 1477237857281671176) (lf 7453331357280361742344) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846315699) (lf 9002902911963730853926) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 13825761358) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350157) (lf 860285394758287372) (lf 33538393350157) (lf 33538393350157)) (node (lf 1745107) (lf 9002812825677532119052) (lf 1745107) (lf 1745107)) (node (lf 141303956185273) (lf 1098989367538040880) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 100062001020952) (lf 5570453523) (lf 5570453523)) (node (lf 11363716797751540088852) (lf 12818677808) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 876645) (lf 7453286327881157722132) (lf 876645) (lf 876645)) (node (lf 141304157634800) (lf 7453376426261984362564) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10477894764999764770828) (lf 11275075624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4094124061) (lf 9002641686692668473352) (lf 4094124061) (lf 4094124061)) (node (lf 132506789388457) (lf 846774590507466788) (lf 132506789388457) (lf 132506789388457)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 16643981384) (lf 57727112241161) (lf 57727112241161)) (node (lf 5033730061) (lf 1044909887589253128) (lf 5033730061) (lf 5033730061)) (node (lf 139104933028053) (lf 9002812842170206535722) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946263563) (lf 16913031292) (lf 1946263563) (lf 1946263563)) (node (lf 91277957943850287122137102) (lf 860288693830090772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672278) (lf 8560181039900245147660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 7453376416366379712562) (lf 16846119099) (lf 16846119099))) (node (node (lf 5704458261) (lf 1117024657037197336) (lf 5704458261) (lf 5704458261)) (node (lf 135801968418983) (lf 891817741928415288) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 7748479269057321205780) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 1098987168515063878) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 7896026213243641315372) (lf 10537312397) (lf 10537312397)) (node (lf 1135011022429847708) (lf 74770012209160) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250155) (lf 891816085010481188) (lf 16846250155) (lf 16846250155)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 127555698237606) (lf 136354072559706) (lf 127555698237606) (lf 127555698237606)) (node (lf 1966286) (lf 765688905285795852) (lf 1966286) (lf 1966286)) (node (lf 16712130803) (lf 846774590507466800) (lf 16712130803) (lf 16712130803))) (node (node (lf 774698310208405636) (lf 9150359758868735950864) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 105015306240036) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 891794094777729044) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980549821) (lf 9002857885863061717048) (lf 16980549821) (lf 16980549821))) (node (node (lf 12282159251) (lf 136349911810076) (lf 12282159251) (lf 12282159251)) (node (lf 8120639513) (lf 1044942878508122180) (lf 8120639513) (lf 8120639513)) (node (lf 134155989721284) (lf 945837292856688660) (lf 134155989721284) (lf 134155989721284)) (lf 3522845)) (node (node (lf 1269903) (lf 9298122878036193493036) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 747672312182259720) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 945866977925742628) (lf 16175194347) (lf 16175194347)) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 927836092177694764) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 860280996443275272) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 133605361361107) (lf 7231889365801174908940) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872496543863466164280) (lf 103361341259824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035244958226898321416) (lf 79171280240656) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4094058517) (lf 1098983323579875366) (lf 4094058517) (lf 4094058517)) (node (lf 138553096568988) (lf 765693307761541140) (lf 138553096568988) (lf 138553096568988)) (node (lf 2056383) (lf 9003056044246666379320) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 9150359772062875484200) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 115461539594322) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 846770192460890148) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 303139) (lf 16107044910) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 6789203534629336137736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248952553) (lf 1044926379994775590) (lf 17248952553) (lf 17248952553)) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 131953878499386) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181393995) (lf 7305793433487435923464) (lf 7181393995) (lf 7181393995)) (node (lf 8121131123) (lf 1098969576329019430) (lf 8121131123) (lf 8121131123))) (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 882810539720867852) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916741) (lf 8560117989505461846028) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 1099005860212703280) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 13825064984) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 860290894866645042) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 9002812830075578630164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 909834884116725828) (lf 3219847) (lf 3219847))) (node (node (lf 10478020867438799912972) (lf 927833887450136616) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 68723570860061) (lf 666607514862911496) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063144) (lf 945853783786012708) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 774698303698001936) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 13825212494) (lf 31338833158153) (lf 31338833158153)) (node (lf 182526178525196) (lf 6272559594774731063308) (lf 182526178525196) (lf 182526178525196)) (node (lf 1135043461982863588) (lf 7305793452179133595690) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946263557) (lf 9663873040) (lf 1946263557) (lf 1946263557)) (node (lf 62125695688749) (lf 882810540257738772) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134423) (lf 9002920912068589207564) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619436) (lf 8560199075189475590194) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 117108525670533) (lf 10469359644) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 105015709368376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 7305793440084505690132) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 9003056054142271029322) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 113261241024556) (lf 270363) (lf 270363)) (node (lf 516155) (lf 882780298319003656) (lf 516155) (lf 516155)) (node (lf 8389501035) (lf 1098981670956531748) (lf 8389501035) (lf 8389501035)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 11275624488) (lf 11208417415) (lf 11208417415)) (node (lf 127555698237576) (lf 16912449632) (lf 127555698237576) (lf 127555698237576)) (node (lf 16107815056) (lf 846753699786424332) (lf 16107815056) (lf 16107815056)) (node (lf 16577880279) (lf 1098976173398310960) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 100065222246416) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 105015977410596) (lf 133602945163411) (lf 133602945163411)) (node (lf 14698569883) (lf 1098959680723779604) (lf 14698569883) (lf 14698569883)) (node (lf 1056879) (lf 8560172056890246201400) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 963856088607408156) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475176) (lf 1098986074036666436) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274535) (lf 765703198936973348) (lf 7047274535) (lf 7047274535)) (lf 3195173)) (node (node (lf 1564823) (lf 9298276000423524368428) (lf 1564823) (lf 1564823)) (node (lf 125908377182341) (lf 7453250292487068925960) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911055) (lf 115455969345572) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 79791760605869319544422404) (lf 981879287706239020) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 860290892048072712) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056162730178) (lf 9002776796880513089548) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130805) (lf 945863679390810160) (lf 16712130805) (lf 16712130805))) (node (node (lf 79724190736521) (lf 774711497837576216) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852154901) (lf 860290894329774122) (lf 7852154901) (lf 7852154901)) (node (lf 778331) (lf 846758097833033748) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 8560172059089269456956) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 11274666024) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 134155384815724) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642281) (lf 93465736462372) (lf 66528037642281) (lf 66528037642281)) (lf 3178801)) (node (node (lf 1368227) (lf 1117009263874179118) (lf 1368227) (lf 1368227)) (node (lf 118211393151111) (lf 801715507710803976) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679251) (lf 9002812839971183280166) (lf 7852679251) (lf 7852679251)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p34391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a825c5531b9141260f885109ff316bc7fc4fd987aa3f627edc3d51fb53f261ea8fc8a08f01647d34f9f84063e7a7e2c3bf1f893f461ea8fd09f730f2c7dc5045808a3de27c3c0471f0d114e284845284e708041394277840209da13ac20104e90f8e1e883e287c30f441f0442f87aa10ba216c3d508593dc61018f70867b0f1c19e4341878e0d021a1c3c7068511fe1eb847e87230f141c8438b878a0e2a1c4c3c50711087e0ff821e843707fc10d422183fe088213cc20104f10b8e10182e285cf080c173448587ae121210cc1ff0431101e1e98406898f141c263433b878e0cea19fc3c7067d0bae10182ea85cb080c17242e984060ba213dc20104f510161e9840488030f4c200440387a6100a218c3d5086110ce1ea843289070f5c24144e98a0a13a263ec20118f93ef61018fbc88b70f1c22d4f83808a3e0a7c7c1ff1f1d410e2a8863ea08305a481fc7e30e93207c3a4503d80720f7281dc52d0c7d1f5e3f487d68f1b207c3c6503980b6078a81bc183037940d62538142a06715dc2b7869ca0633f4c80c43dd87920f727adc18b1eb540be16382c911e140b648e8a03069a2632815c177033140a60c6902781ca078a812d01903d61fac0cc87578f2e1d5a811c17b0d4a119426b50218d5a0e2a289c4fd0a250f9e02083e6a03f15bc2d1501d8bb2175c29d501b8fc6207640f881ca03313f40f5850e8b3f15bc2cf5017886a10ec65f50158e261b6274dce851a1a122c74d50138e263f04805853aa0230f542dc853a871b0f141c647758f2a1dd208fc11f0905022600a8088a01f141c267500d80ae087a805c5770ae61c0262cc2c513f10a8e14c82a318b14026356838c9f831c4c7e0448187ae1202803c7fb0e671f743995005807e023a801c3d30ada1012800c1ff0ade086a2b1c0df056d0c7e2b18603063e3ffe28f82110e4e1fca1c7c3c5071d3d2e1e286ad071d31f62dc80af04f131ce38286250d850a361468c7318ea0a146554c739e960a0463e428d98e632141468c8e9ec30a5c7b04ffd8a821622134c1fb012e09a27fdc40f0a820f727fcc1fb013a09a23cfc7dd0f3d3fde34983669feb1b5c7f9c4a50c813fc609d81989fdf174c1e182c501be0ad27f6c7070d42170c36285ef105220ac404451189fa1c3c2884feb8ede1d727f4c0dd0e221c02342c6850d2e1c027f3c09d04cd3f9616188d89fc73f8c2a685491e513f8e6e485451b953f8611d822f1ad13f7e6c382291be10c961e083249fbb1cbc3cd42df804a1cac16f833e9fb702942174fd9830a06042174fd78a0e3dcc012817f03c51dde419877699c333341148ce09fab13f428881971fa71f843a7c82b0e9d037635486a70a75036606c800b01b908760ff821c9fa302942184fcf8b6a10c4216801d0d5e14ea7e6c17909b13f2e2e982c30be13f2605284328fcf1fa43f34fc780863e240124fc58d4a05ec1b94fc3878a1ad47e0c5d70e013efe28283c50d6e1c027dec61902520b9a7ddc6090a7619643214fb98aca01441fc4fb7815614c4297852b04f6061c0124fb59eae3ece03e8fb18ebe1cbe413872e9f5f1ab43804fad8fa620cc3a24fab84863d5a7d4c23d04fe3d5a7d3c5270a4210120d5c0d3034206ac0f14fa586fa078a3ffc8190ffd3e8e0d7810501a5116e333815f067d0f962f1845a840b007c00583e4806b00d40fd82890a9e08127d0c10701153e7e30b86b705d13e760f58f9b8396143c3ac88330fbd3e6633e86890e013e5e0a9864f02da19e47cac74b0fd2208a0a4c3c102a2194419386790f1620cc40d4143829200340a1409381260a541498b9481272e0c14d8bc88123024c00480909f2716747c8c6830d2a1c027c5c3d51f153e3e2b7824f065e017c10f4f8d9f1205027c5c5b9015e10c27c4c11b0232078a7afc5531bc11db61018f5e8e4f1c9c3b647b58ed61ea63ee87a88f4720943da471b8e361e8a3e4c7a3104a1fda3b7c8250edd1c8e39187c88ff315741fb471f8e3e1fe23d2c71f0f493e1e1e884ab07c51da641387689f0b15442a98dca9f070f442a983e49f031da441387709eff1c2c33a4f7d87a20f9a7bdcc610aa631a23b3c8250ecd3de61e883e49eef03f47bac7e50e7f203c39f4f7382b20574012472b82b6055c01247298ba61c3c27f80df03e214443ef87e50e561ca43ec873f101a136407c84390bdd3dc608e82e68c8f021404380248c83191c292864094233dbc508834713353dbe1a5835513053db67b68357069624527b6ca11069224aa7b5cf6918e60a847164f69852a0a4c13f8c7c9ecf31646c8828f1ae53d966f28d93053631b27b1c2a1052a32427b0c29b050638f27afc11d0c1e0b9a777c6ef0dda0f4c1ea84529db73d7c777843b1db53d7e21c84371dc13bf621d8efc803307fc00c852f04413d7619483609eaf07dc1024ea783fe14b416e82209d473a9c7518f571b7e0bbc7544f5b8de21ba4135838e9d4f3a9c18282ed060236927a9cf53060a0c046c94f598de21ba40c1838c9eaf0bcc1848d969eab22bc42382c5110d3a8e7518ea79d4e0be41878d949d4f36cc17a8ea69ea7360c1878e6c9d47369c75182fd1dad3d4602d805f03c50fa602283e89e9f010c0a34f4d9e9a3d3c014802d18793d3e7a68b9900662e027a6c02b006200dc5c14f4b85460a641468c729e930a3414c829f1ae5) (ReplayFast.packedGroup 6 0x1b12394c2c50e5107a605d81e9033544d63278670a267406c33d509781c6425a898c6eb0df217e286dc6a10e1207ac41983a521b543860f880e121c2144a86ec70921b944be0f78075214544b607280e7004942e60f890b8a25707c4289512982a6193c25b51279b7a306c11d8e769d173a2c2058e80a24b08fc6c751238a9e0f72417c39f105d447688e91231b5e08ec73451238492090c6c1511d97ce303411e8bba8fd71f8c3f2881d0fea19e437285ea8f1f144c88e878f0fd5448624d84c69f8f028c1008fc6a23f07ac0bc9028824f0d44093511d86a205443288326a237446c150829b1b1d446e646829518d1446688c8c83052a317288cc2a10536360a88bcca1052636c288acde11d3a0a4c66151138f1a0c8a888c15f098d443e3508fd4a21b07bc0b6510b8c9e19d24dbc15102a626da093c1512201048e093812303c5442623884d0a20f0104047510588a6115a881c00b0026023a880c70d210707bc84150ff8012004c06d50fd878a060c0f150fb83060e3a855cea7215543e66c28c850512389286bc15521ad43de131905ca1eb437c75150a5875a429282dc6a520b543ce0c190088b4f183c32145a58b4a14842d350779eea03e207dd07701f53e6e27e81531f3543c60268210a1df16dc13c50ed8262079c0cc50eb83d620ca874c6a10d89439e17e8bf4a1cb00fc04550e39f3a022a870c4430f7f1efc3f250df823a0b8a86ec51321b73f3c3614fd58e123f5286cc1c901f5435e32a8324a1ab00540a0508ba1161ef2869c18903c520be0bb86a3105e066a868c04301a5433e1df87910e4a0dcc0a582d7067d433610483471bd9432e0038772a0d704bc83550c980ce081c2bd825ca18f1ad4136838ea18b3f3c28950c380820f8a860c061098615d420350a183d604cc8509018a17f1d3c0cd50bd823a051285dc5230a66190a85bc26b216d3f967f284428fb71f6c3f050b981c203e285bc2db004942d63f38512a16705fc0c08646a163032c7eb508f82ee423a857c17f03020092847c39f211d42b61f58452a1570cd417350a9840e0d02853c7db0f7542960c18f4aa147144c850d03f02dd427e2568144a13b10dc741509b8cbe1c0284cc41b212f175422146138c261c0215ac5d50569425638f875ea12701640454fe59fca03e2848c7e30f5e1052847c6a306e942362aa8f7c8f631ec43f2508b8faa12e2844c07501f5421e362882d0fce142a842c1f100ea420e289903f02d9420602283e2a0ff05dc83ec19b20f71d3c3f0850ca0f31d943d050779eea144a83ac7770e7541ce352841b09b141c63958340a0df038c222506d8d6e13a2835c173033141a606680c70049419e274847109f541961f6865502aa12e2831c52505cd418602180d4a0bf1d443a48168905f1b143abc757105d41760bd86a506e9416e0bd84d8a0b309ec155505784c20aaa82ac0570439414e38485cb1fa941462b7821c8dbf15e420345f3a02617ba2f6c5f30dbe17b2827c5510b45413605280daa053066c7e98512a04717441f68444a0273f9c2894ffb9f3a02327f3c7e710213f963dc873a9fc315b42d14fdf8aa60f823a9c73f0ea53f5628986c51f9f1fcc3f04fcd846e363a7e0c7750eb13ea67358e630876320a7d1c7ed0fbd3dde0f880bd1eee144a7cec05300aa078a409c0070e991d0e07c85ef0e86204a41bc0e101f520d66c3854b1b2520ce384851290631224680482b973212345e5482982521864174482783fe404a0d5c04303550b7e1e382de904b13f47ce431f83f20c7a40fc1eb1fa920667f08fde8a1f1c34287414986a2052240ac505205113fe27f9022901f00bc7fd480d8d523f02151c29f0545158e1e18562900b0b347f247f98b5e3f9a3f4c4ff1f991f761e587f88fa300f47d1479787aa3f3a212c5431f510ad61e182b484cb07ec132426783f6099a1fcc3cd08490f061e583f8864f0f04193421183f20842107c1f9041d08360fc820c856f0f0c15b432387820c8a1b8c3bf06e10ae61e182b888d70f3c23543f587960fd21fbc3cb07ed0fee1e583fa88cf0f3c233446f879e11ba234c3cf08d1136627f84d88887140c221478f8f2e1e3a3a1c7970e85072e3f481ca8f831fa43e847558fd21d523d9c7e90f811d063f487408f2b1fa43d9474b8fd21d2a3c2c7950f091d963ca87648e6b1e5439a40078fba001a39cc7dd0e711f2e3ee87ca8feb203c40647bf901e1efa3d8c80f0f611dee407877a8acf207c2b347cf903e1f3a3c3c81f0f0d1f5640f87d48f5f207c3d747f3905620a23edc82b0fb51ede41587b68f2720ac3c947ed90661fb2392c8330e491f6641987d88fa720cc3e947b990661ee23c8c8330f211e2e419878a82fb20140be47f1900a20523c1c8190f051e0641387808eb720943ad4719904a1c623e1c8250f851b9e41a86e68fdf20dc37347ed90621b9a2b3c7f50acd147e3f7851e8eb71fb428f47598fe6147a3a6c7f10a3d072e3ad81ca8e4b1d640e5417d8e9a05f2003c725000d1c8639080068e3b1c7400347198e32001a280c8330f220bfc1b9436f877e0dba1b9c3bf06e50dd61df837489af13fc26b44b78a0212da25cc50109711116281844488db0f3c236450b89fa142a286c4fd0a1940861e2902087cf0f441f3500d83fe40321f4c3d107d140461009010a0130f14804411f87ae)) (q (ReplayFast.packedGroup 6 0x2a4c7ab8295161129ae57182fd16450ef62ae81fd079210d45738b1115a616b41de874c8ab3187437f86f10df644fc12685f915aa2b6c34e85e70cde29aa01ac0350ab229bc5444afb809e059403f4a89a2fe0f141e3860314ee2a1c56b8b2b00762a242958a8b0432088c5498f5704fa0a2c8c24a93844615743af871f0b0e179c5844a8b951214ac01d83c50026015c13d8a7b15f6090c070828b1ead2a2601d83c5078e086c11082230026015c53d80e11eae09f41459186950f0f141e38a8585ca0b8c2968a83802a0882301c3c5078e180a53bc3c5078e29da537c3c5078e29bc53bcb5f15a22c8a538c27b055129be8bf83c5078e1024301cb2715a22db22acc3c5078e2dec5688b28806b00d45ab86030ab22a22536c0a304f515668bf8b650816013c575803b16f20f1c58a823b052a3d5c3ae87630e361ccc03e80f101e610d45518b6f014a2c442ac82210012035c06a87ef83760aa22acc52b0ab23f4422083f68c072de437f86f10bf210ec55181df820e118201ac03503be180c540913f049a1d0e1778b328c07180c545913f049a0bbc59f4603886a1d0c58886030b5a29dc89f824d05de2bf2301c4350e8629bc2fd86070c051d0e01d8a6d22fe2a145b08743227e102411187ee8c070f1c30182230432086c89f80130a562a1c302c4db0865180e588803b22fe0f1c3028a8314ee2a1c204828b1eae1d8c3cf83dd0876121c3018a708c0b00ec536917f078e015c11085210a5618147ab87610ebe1ffc38f8a930bce2c4c21d916f15292a4e2c385850b9a102433586bb16da2d8c24d863c94df10d401d83c914da07f41e2851f0eb21e943b28a6f04463d5c177827d05161d0c63e8afd049a29da537d17f078e086410d913f0096004c2958a83150a10c420484410fb929b68bf83c70ab21574110805715051d0e37b83c50dfe0f1c13e86050a5616ec110801304e518161e2827d052a0a2c13a8af883bf00d48bf83c715c629d45728aef15da102489f80570aba088c56a82210bce14b42c387f703be10d457341df879207f45888ad30b5a1d0c3ad403583fa45fc1e283c7006a088c121821904362b8c5728aef15da012c009852b0a5a15641e4840f04f62b4c2d6843515ce10c422087dd0f4a1d0c28f4035a2fe181401a8b5115ca2da40ef843516c1077e207803b22fe2c44581828b1eae1d8c3b0875f0f3e1ffc38f83dd03be179c58741df890e45fc5888b030b5a077c37d858d0b9a19ac35d84cf09e6136c2634035806a2b8c576843515ce15741e581fd16222b4c2d683bd0e9a17ec3a1c60715d20f1c21d8a910942180e26d80a5090610cc00a852b04410ef65888ad30b5a00bc2ae840d009e0f2c0fe87a90f3e1f741e083dd088212d4243917b09b62ba426786070cd61d6c3fb914a81c300bc21d84350bc900d62ae840d009e0f2c8bf86ff03c20ef4016803514da2d6c07086030ec61d7c58087330e3e2c4403e858708a6460a070c3c51eae0bec17a827d157e2d1c1d882a1036a2a7a01ac02d0aba103402783cb006a203c3cc87a10f361c6c39a87650e3e1f7403f807d1eae161c2c481ed01c202f438585c70ba20b2c3a14035805a103402783c5090e29bc01a843b086a17947ab82fb05ea09f41458aaf15fe456c54945e58aba1034027875d0ec61d7c38d87330e3e1f7403f807d0b0e07b407085e70bca3f9201ac487005a1574206804f160a2ddc38d83c1096a00d43af871f0b122b2e33584ce806b0f147ab803505f60bd413e8aa51596456c5a44b77805a1574206804f078e1cb43fb807f0b120d5c3358361167d29be2ae83cb03fa0f141e38a6f16222dc421b8aa522ba028c13e827b1eae16a429585330eba088438d875b002a0f0430384b509022dda588c3c515e716e4057827a94df10ec21a8a6f014602bc5504a6f878a09ec13985b904fa1fbe7ab875f16221c7c3ebc5e70b0d18161e283bd16be2db45378aef16fa0f2401d840f0c062c1c21d8435154e2dcc0528af28c07157402781fd0b5a0a2c7ab875d0ec61d7c38d875b0e661c7c3ee83c10c0e1814301807f0b0e16242e891290e161f5c3f75197955a463c1e38521044200248cac4a307c5464e0068f7ca32314ac218518f89460f828c6c1150bfe11aa8c5c7230f4d1ca60bd86a50e51462607982931f693ec67d88f56a30f09cc57d518584ea2bea8c1c0f107c946060038762a2ff0f1c8bec57900c608828bdc3c7085a10bc8bcc52b002608828bbc08b22eb004c06a51738552036a8b8c4471f1545be26d8fc8a2db0164203516b8aaa0f828b4c04f000d459e1e283c70252186417551658aa6450a1f4c55307d1458e0599056a2c31ffc2e6515f91e60af44fc515d878a45428adc1b50761456689c836095a3183c1724aad955a2b4257bc4b3036e050a57ac01b02892bce2dc827a955b2ab457982ef15ea0bf48a98af6a2af0f1c8aac69b06c1190e2a88642a2a70f1c34983609e9f06dc7a75151814609ca8a7c66b06c14536206855d009e0f028a5c4090aba3ff28a4c4bb228f15b420343e78aaa12a41f34aad878a0f1c17290df0c1e2ab41898af6a28b45041af514380823de28a0c6f1078e1bec1ae869ca27f0f1c89ec05704310efe1df86a30fd944ee1cc8a16a0f341e47ab447b8a5a101423d84c6a2731c542cd85f88c27185c30951378d46) (ReplayFast.packedGroup 6 0x2d42068e49080e12d423584690a36135410884331c360ca47784e499c920ddc78440b5816a01f2728c00b00123b0c219843109aa110423484b5080e3aec20687dc9c3b149429e8027001a0f3c6748115213e15667a38de3198a30e415081f7004e003417d830d060e424c7658f131dee0ca41748e1d06ee08a40268e510ab23d5a84fc027001a427c1898de0a13f149484f83131ef5427e08a83cf06262f1c17f8311061636846dd8daf05ce0ba4194836906ee35b46be81f9009a16b41478097219609a267ac4b5099933a66ac8d5b19b62eb462782a105fa0c3c184909f1a3634e469582e906520da41bb8ce919ea08a4894c5ad1eae3fac134509f85fa0b9c68d509385f60b9c7654ffd815a02bc1c74fe58cce44425bdc5230a42111c2028b61802610c25afc033005a2e325a5c26b03160e225a1c043028e2cee00d80da95772a5c1778aba966708947ab4aef8ed21d7a574c3c503722ba255dd1531531047e26d811e951b006c06b481795762aa41688817152e0bec5464aeb8d263fd2559c2a522b9205e575881715660c4c5964aeb902e0bf417d8acc957f045c55f4ae98dae0ed255fc60708d92aee55482d1157e2c7c17d8aba95af10d45524abf95520b4455f4ac985ea2c8a563d0cb1ff12afe17a830d15652aa61688abf15522b7c56d8ad705f22b1a554c2d115ae2a445738ac915512b9e0da9034902f0f1440b4ac995220f1417f8aef102f1b5c40b4ac7a2a62bba55fca91158e2afc1e28816958f2b1c56b4abf95ae2afc563c2ed15bd2afe56b86d705e62bba539c5230a6618f2400c107155d0b461688a731522459c1e283c705c6437c172810f003614b42fd85330a4a183c13d8ad3157e200440bc1bb076920065778ae915c62aa41e286bb100206ec1d84801891609f457685ad158e0f2401a81f91002205c3a685cd0c5a157c2f1866b0b3a2baa563c48b0f9611b426a84351f922b9a55fcaef15520c4456f4a778ece083a212c425006929ce539854b0a8a2d6a539c3c5078e2d7c2a38ad116f910961408b3285a30b5c168854f0a9a29da168c42516a22afc53982d116762afc5a8842514e60b441898a8c85a30b4418983c5078e0c341718fa10c0606ec5a54ab78026035a557c03d22ed180e006801b01a90b461e283c715920b943018ab70d362ac42998ac7155e1494296803b006a089413f8f570ec21e0c2ce85e305a1180e1e283c715a20d143014b3d83760362539cb5114e60d1459e8fa10c07180c5664b3d860e29ce55f8b51084a2d845394b3b9f422a9a539c0f122ce3ff47f28a7306263e841e3915516f529ce01a8207167a2cec53e848b0626013458d8b430816154459b868f0ada29ca7f2cffd078a0f1c7f2831315a22d0a7f2cfa11fca0c4c5bd4ffd9592455c55b4fe584a60f1c34d83649f430f141e38ad096c300d41128223078e0d745854b5f85ae29da5a8c3c5078e437a599c2b3135d0b4615982d0958f0f145364a7384aa168a212c3c5078e437c55f9167078a0f1c2128ac7151a29cc2448b5094e70f2401a855f04560f1c5998a73009a103c40787990f361d9c38f82111ffa0d2c3358361156d2d465688acc96670f141e382e3002a2c3e01e8fa0960f00f40839092884b2afc01d80350abe0f141e3831305c60b9400d85fb0a66183c13d8b07161e109458c4b0f879200d40fc875d0eb616b45be4abf85ae0f141e390df14ee0c4c55f4ae585423d5a556c409161d2a1e03e90070b0d29ee15e89f694eb15742c34731858a2442301c30906262ada01acaad078e465c01a900104a229ac5a88b6116be180c01d802f14e9180e1e3856f0442004c004900104a245fc3018ae514ea2bbc2058a7b0e6203c40db80d48e630f1c80082510ade088453a917f15ca102c025822300fa1cc43c183c72002154456a856f0442004c0048223036e036c13e82d50bc62d8a53dca7503c2074c0868b3311c9180e1e3856f0442005402580092002088c128917f0a9e0c041778a87163e180c53d8b09165a102c7f281b523122a5a7f2c4ad028d2d7e5b08b51078e15bc11080150012427c5af4fdd8a6609ea5b0cb5116c229aa5b1c68f0b392d861e38b63060e2d845664b778d1e2d9625284d296c70f1c5778b618d1e3db25a8ca6b078e4004111825122fe2d445b0854b06122b9453a8aa9081600bc0b2848f14de3f741ee4b6186122b8a5a8c3c70ade088400a8009094e0512599cad501e62a42594c4a7028d2c6e01783dd1fba01f2535c3c70ade0884009804b00124004111824f04a245fc56d8b0b166629f459b854f0076102c5948f570ec61ccc03e8a6b01e203541e39001049e2c2c1288a7d15b600ec111917f166e102c2a78b291eae1d8c3998a6b036e2c6a594c27d04fe2c4c57e4b1b878e40041278adb156e0bec5438b1a964f16bc7e08ff894d72cdc5858a99009e29aa589c3c5078e2c0e13a917904e500d68cb80351606150c2a08ae296072d5c2a78aea806b465c01a8aac95ff015c1104a9382a6442c545cf9502d12a2616289ee88ff136c23f4a6f809e01fa535c0f300f91806299863e8ab3025c8c043bd801200540a24035806a2a1c53583bd15d60bf459443bd950e18748bf83c714de2b945768ad708121804179855915b629d41de8223228929be543917f078e0bf401d8b271656102454582190446))) (q (q (ReplayFast.packedGroup 6 0x45e1e782690a4a148c29e852103fa045c28f877519be355412182a108623d5c220875d0e36357c2238d4e8eeb148c29e85210eea33642188a8f11721e9a547c249199922e622087f70e36357c2238cd68f4f14f45bd8cd717b22f8a3bac24305423d5c3ae87630ec21d7c39987ff0e3e1dd438d87a51a921014203844f09861e9c2f38d048bcb1354355846f0e0200142f247c589e6061427d47a788c61e9c3e285cd0d761ff627984fb0fe3061427447a78f4e17343e2c51917b216123d3cac3158a1aec35e84f309f634d427281b303c51e96206804f1abe01f422080f108b11dd6219843104860a847ab875d09aa1f0c2ff877519ea11ba3bac24305423d5c3ae871b0882357c28287630e7200142238ac109c211243e285e50e021c9e269865b09991796061819309f616fe38884d28a3f357466e8d530a3e10c43ae84410e36357c2238d4c822f0f3c04c84391aba33742ff81f70a3e1d743e185bf0b5e33dc2f28d1d022e1c640278d4d080e12d420f846e8bcb179466e462d86360b9a2f2cd5d061e0ba41bb8d3a8b7f147c3ae87a303ee17fc04c83cf0eb615746a6840508820fe426a82fd1a3a2e741878d3a8a3f090c2df846785fa34720fec5250a7a14841e78c51187a314c0fb82430bfe147c3ae87610ffe07f4625855d0eb616ac2f241fd8c5a101420384b5098607f42238c4c83fb11043e187a30bfe16ac0fe84d507f2001423741fd951e113c27984f50d7617342f1846103e60bf487e82e9188502d629285230a7a1484013800d001600241e78e1d016a1c9c0fe8c51187a314c0fb85ff0a3e1d7438d87c3061e311c3ba8c4d0b561d6c2ae8c4b080e12d417e846718b6310a3bac4330862135422084671abe12d42038c4a8c5b0a54620451f8486149429e830f05fa3d5c6238c430516147c61f41fd8a4a148c29e8521079e07f46ae8cdd0bfe07dc121862d1a9a103402787750e5a1d7403e80bd1ead1dd62ae871b0eb6357c20e84410862354a316c2430bfe101c25a82fd1a3a16fc316875d1aa61f0c3ba84328c5b090c0fb85ff079e16fc3ae87c308ce107c3ad855f19d60c2417383291a5916fe7ab829d051234ec67b851f86ee0ba20fec5250a4614f429081fd0ffa337c28f8cd716f610e466c451f8bfe0f3c2ae840d117210e466c8433086213542208d5f0f4e1e943f887230a3e119c2df84b5159618b23fec24305423d5c3ae871b0ffa10e46aa8431088e11046af8d4e8ffb090c1508f570ebe1c7c3ae81f7079e17fc3fe8439173617fc12182a11eae0c3c3ae87c31a6a352420384b508ce316e26a8b9d89e613d41d682e88ffb17fc12182a11eae1d743e1843309aa33d423347c581e6340a0fec5230a7a07f43ae87c504862b923e2cccf087233642198431088e13542208cd7157e1574206804f0f8a1e941fb41fd8a4614841e787c30ffa337c66785ff03fa045c55f846b09aa12d4219840719b2335c04c804f0e311ff63e185230ffa347c55f843909aa10cc6aa47fd854214f41218f570ebe1c7c0fb83cf0bfe0bf43fe8d1517371574206875b0b7a161a3fecb7b0872345a3bac4d508cd1c9e1e78269975e2e645d88b810bfe07dc292853d05fa0c3c1848ba1174a2e8c17382e906520da41bb8b9b173a157c2d68fc104d102d62928523001a002c0048115016a17fc393831317922e0c1888bbd0ffa1f343ba82ff17720ba41b4837704d22ed23fec46d09aa10cc21c8bc28e4f149429e8c5b0e4e0c4c2ff81150eb20bfc29187fd0f8a1e9421c8d9d0862111c2208d9b1abf1574206804f07ed1ff623684d5086610e46ce475985fe368a393c52106261c9c111824b046e1d646d88e1f1add1d662ff81150a4a148c290831120c60ba411b824b0eb21ff43b987cb08d611b425a84d5080e10cc70b47fd9abe0ca488e4759881a013c21c8759086610c426a844108da462c3ee47599b5a0ca46b547278a4214f418985ff022a149429183cf06220c2c17382e90e4e1eac3e687fd08d611b425a84d5080e10cc70b855d081a013c1fb85871172106c3ac85bd1bb5385e6e984391b991c9e1b4831b0eea1c9c70d8d5f065236c46d3826906ee35d26afc3691ade09a46b383771abd09a62d6828f04d1316e2ff83cf1c2e316a70fc329043d386e2af90f09c2f0c4c188830b05ce0ba46358c5f18ba0c6c194837718aa315c0fc855f046e01342d68ffe98b70bfc1898c5a97b319ac26940b58a4a14f4013800d016a31b45cb8bd918e30bec64b4be38aba10342c44bd998da0c1c6518cc715df090c18682e705d232b418d832906ee31c463f855f009a0a2c1088aef1ead02d608a8525004e00341e780b51bca30ec0fb8243060e3be417d8ecd061a0b9c1748f1506360ca41bb8e1f1ca6157c026809704221da438e40b58a4a14f4013800d016a2f2c234c2a105f60c346008c1d08d20ba45ec836906ee08ac8948be288d30c1c1738329182102d608a85250a4614f4290800b016a10e46ee843308622dec26a84411baa1574206804f07ee1e9c3918cf508d102d608a8027001a002c00481f70542090c7ab83070eba1d8c3e1873305f60c3405a804d009e385c20384b508d2135421984391c35385e7758ebb1c92385a70dcef11d86386c724c32905cd02d63e187670e36009c006800b00120f3c38c80970132394417382e90636) (ReplayFast.packedGroup 6 0x148488a832915060b9a6d1c5551b9215ec29191bd04b247546d18ddaa3bf10dc6354da39b7a10dc63591cd22ee006c6bf8ba11b4546f66de85250a4609d46bf8fc11b4746f46d14b43836e2d0a7b8c9750af6155c7b8825923bb128c86151db8026022a7b8cde51b7a149429191db222a0ca47b8831119b9476e6de82f90622368c6748cdca3b3309c61884371729475e0e681d702193d067948f41086e331a8dfc5230dea418c8df51d58a4614848e9c4490bc1474609082e6a37f0e3c87d818b01b526ae65584371e1925d68df85e712ea08c44e48299050a359c8dc8d7692eb148c37a86ed135625d436c91c305320a142aa8db51aee10d48bb8ffd1b7146fe8e88231049246fc6b751d19b7a148c4b391cfa3860a048318d7ea39b041c8e5c03d01ad3ff637a84491ffa10c28e4c1f3037926ae4ba85cb13553f462248fd0a38f054c84151c580b210128e1d1c305320a5c63551c398be0a6c6de5047889a411a8dcc5230a4246e28e0c99d074e24e28dfc52120aa2f228dec36b137546ee0f9810ca373087488dc01304ed445637a838b87160e340558276964f0f3459350a383de428a7cdc1ef1f350b7e29b82de95770b4455d47a78a7e1e9a070c54701c142ae02f90aa90b7446c88a483d90b620f28c3c125230d41de0f8907695cb00cc57247d7878a1f5a84cc0e3213141ce0bd90728a1f13f428751b1851e46c28ccc15b2331444633391109c9b00b47264e1b846e386a5afc03b16bd203e1e4880e8ff307ec3fc485b85820af442d484190be0aec436483d907a0aec42051b7840608048dac3b30776060c1c8504d808a41328d9d11d0472091c5e351b1812e16b413351af807e05128d6c5690ad61c02192c651064946ae28987bf088946a600d800d021206c406a51a78082022a8d2c079069a44328d1c6f90dea186c80e51a18a5e149c2ce519f80c2100a23dc01502b211ea8cec5710809466e02e81e2a333084c1a05125a23a092e122824b2249465e0f980e703c5464e2af820ea317462c17e82fb1a9d462e68a83131d7546268c48ecb0626346a8c4c2fd05f6356a8c3c1db03b2461630982e8a307142407481e2a223126c888517fa2fe04ec0988920a2ff23ec09b894ca2f716e405784ef086545e62ee853aa0ef0b1406f90772091138e05684e3086545de0518278a2cf05dc1cb870d03d6144c3f187df0fc220743c8874f0cf63f1417f8198a1a71414869515b82f2454a8abc1eb0331454e0f5819aa28b1c348854ad986260bfc56c513f894a13d2894c377067d432e386911e95f700ac57d4feb9fd63fe284fc1b521a12dfe3498b7ea1271d9c3965063814609da7f3c6931fcd3ffe39a87aa9fcf141c25684ca9f830ca41724faf8a0a3eae25384f49e1306e40a14ef7823a0502753c0330a860a4c11e8f569ca719bc4e54e518abe013411b820e9c9b150c7d54e1d8a863d5a70bc27d077534762a0840f0486162267ac057011d33ae7f385ee99d3047417443f780a215941fb46ef8dfa1bbc28485f908ad32b634e84d0994707bc63fc70d18e3144c636d01b0cf1316e0a981ef0e12310e8208512987f06ec36c4c3d8a4a464a565c5070a122b2a5ecc39107692ee636b84f69743183c1744b9b86860d825bfc50709a10ad607182b496eb3f9c2f84b7381e2117a5b6c2b3041d2bbe0de84f4959701642014ac58e121b22561c6b7031e0e3a560c675151f406c28948b983fe095a36fc0630dbd20ae80d86748faf1c4c7d747a784921f5a3d2c3291d4e0b9a3bac051041d1ce62d085a30bb61a12303c56f1c3d17961448be08a3f147c17e82ff1731147e5d08313177111a625183df80d60f82134c52b0439045e2dc843280d701140208047004e0034005800907b214f4292855507be154c05a8117091a09a40348c3b105611a45cb40698012002c0068027022e1234134806900d6331a28ec3af056101ae246853d18da148c290852500d6181c64b830715de328a035c24300d63d5c3ae871b0ec61ccc3d28cbb080e12d43e1811508de135417d8c97173a0c34656406b84fa0a2c14f8c7f195a09e41bb8c7080d30024005800d004e045c246826900d2379429184391bba10c4220806b0492364a035c53d16f637542ae840d009e357c3d5871b0e6a1fdc03e858701e21dd2034c009001600340138117091a09a4291853d0a42090c28f80691e8210c4220806b1eae1d7438d8d5f088e3cda035c00b04fa0a741448f151ca609e41bb82fb1d9901a6246806905263a82034c099091a090c0fb8115004e00241e78f570eba1d8c3d187c30e321ccc39c804f1e6e101420384b5098201a4035808301e63a82035c441009e3cdc04c8b7d16fe01ac061844d032613d427d84d50bca14741fc4069826601a4061451f8012002c0068027022e123413482430a7a0a847ab875d0ec61d8438d87c30e661ce43ff851e8eeb178c230451f891a148c29e85210eea10c42208d5f0a4610c421987a70a0a14f45bd844b08922db474785e709c207f4230810d03e6133439384b50a3d1e9e0798b7b1d1d1dd63d2877501e610e474b477588723a5c7978405080e113425a84c10bce10e45b98b750a3e064c06180971c9a09ec13b855987520ac228fc4fb09ea1aec2f2851d0b9909a608a85250a7a0f3c2ac41178a4a14f408b8ce883fb134c39387150e01)) (q (ReplayFast.packedGroup 6 0x27223b5c5230a421be402b82752252088230fd1ed20961dac30f89751bb624dc9358085195a16648df526d896a1342656cc570a46148437686f904ae09d4911822106ee116c2038ffd0aaa32b2935c2cb0c3d49a626984d1092e131a6edd04b020e25d46ed904aa4cf0a146ba5265830e191a92ac90114f70d244c14a15848e08b46b648c1918223861ab88be918323841a488c0926f44646d84919926e0d5c1a58918926f28541a48936859729ec16582bf11b146fe8ef82bf237e494e1ab8910a487296c4aa90cb14a948d691a8c0d04622f3a91ac249045e38028e3c245045a2eca8dccde11792103c6e44c5798ae494a3b5d04b246a187c8259255208e1dac51a91dd1ff91dae30f904b23da093492a91b9208e490c028885b0abe088c0338345057e17a48c9876b0f52148c29085e1122211041fd91c713e94956825810724a9366e6ea8cd705fe366a92ad04b12ea187c2918ddb23b609dc92a8a7a81a702840695263814a035a871d2571b91376e8ed803d01a6476c37f86fd007a1f448714c6b9b9231ac21b8ddaa4b301542634ffda486216c2048ffd24af0a6c630524398c648ce14d8dd2a3db0b2430f51b99ade0a6c62a502fa3da40bc16588c8a097187c29185212372154c2f0844d0892488c8258285237a488483192331af1488e51a82bf13d50b261649242a373187c8dc925904b214849178523146a495c91190630536216c0499261881a318a92cc2bf04b21484917925913d5496e0c78390a373496c8dc861ea4bf018c10e51b9a372266451a892900f249765d98231178d46e629091b924ad3e1602f8f84a4b70b2430f52598b8e488a164c2bf059225fa92bca35245e49469289223050a35f42068d7aa4ab216c2f392539afe0a0c63552519792493e1428bb498af0a6c1428c56a49b147c5e5524b8c4a2b02924c7d3240930b66168c39081230a2923c0610986101a922c37905d148fe286917f247d49060f7924094f729ec47852418ca205443869240a487266415d89f6a3db47b481788cca483144c3f187490f1a2074192816905fe19d291fc7e30fc21d243a78169038a05440cc8942863304dc3138318a47b1c143128674a477015c02a8342a4731c34729c1ef0a25187e30f89c89b5b0e441d8461f8c3e394c901859923fe36b2905d20b1395486e03c8966a43336a490d8bba9ffb37846e984091b91394e91c9219137a394c8ff825f0bce1bb437c869d0aaa3ff46e34e5384be411c6f08dd3081237242aa8e52a473486491bc96706a6241a6b1c2ff1ac5034e0d280d2a46b094c65351e582a2420a825d04b23ca2f22913c0092459083e7c0820ea3eb1dac3d48fb89f0b0cbc10f4b278d26155a30fd1f50aa625d47b885230a7a148465382530b32093c91389bd0bc2272c224844d244248cc7c28dc31ad210e40fc856518c2418c0dd8d7907620da430f8b26a467102c21a8bc2a44f093c2cc82530446154407885230a7a14848258bc91bca35bc02692270816374c915c44d0bc1489e4e88627163547d67b885230a42489c9158de1020e31a42f0844923e948ae91385e7208e374c4de840923ba3722913c5230a42489c2f38bc7245609649178dd1137a102c6e385e10892376421c8f7b2463128c840522f889a018c202522d8142069406d522ba44e179c5e39229a426241a913d229089a489a914c5230a421782913d2231379489600483e2a44737849088bc8a3b7002c8ed52219b8210d46e6521f9796102c6ea4dad9b62154c6d68da8a43b013c58d4dad8a4614846d64ffd8a4614842f08f710892041c7fe4dad8bc2112421a8daca437102c6d54e539ca6155a7afc4991fc9394e7298f5ea43336c42f38daea42b25ac90a89688f631ec42895217869a259a90ac3ed12dd484e4b38079137948462068dd2993f327c76f520f826224f2906c35912cd327e21d8c9ea4170d2c4d952098242078a903c131188548161f684b8a407259c16189aea40305a40e28194a3f747ec8f1c1dd02193c66206840f1e31401e803807c9ee326bc16288d092eb25d47b891e2a3ff272c8fec357120d47e62248f8a9ee33dc42a885551b8e148c8fc843b18d147ee29185210dfe475c8c185e0a3f33f4421a8dd8a3d71a4c2694f718dea1bb436c91eb1ee147de3288678a3eb10e46ec51f38fce142c4e351eb8532272414c91ea9ee33dc46dd51f1831e13a28f7c059200547b616389989ee3154c2918f70859b23441668966a3d7170c4e651e392ea36f48f591e31b620c146f251eb8aa237828f1d1e31b7a0a046bf852320c6470a8f2c40b1ba5478e4ba86f50dda1b648f18de51bc216648f251e9903a202a8f3c487163547964e686251395478e4ba8ca71bc147863f287f50bd5329e34d85a492eb148c6538974a3bf29841ab89289507298c3128a6092eb148c5418974a3ab0e8c4fd51cf94c246fe15f89f892eb25d42bd8db1048e259c12f90471ba6394c2aa8dc9081226f2729cdb10af61bb437c8de50d3a394a6d1c9bb073227324bac52312ea329e6d18299050a470c8318d76994b329c21a8ca4a37b3ff46e1843918c13ff621d843518c93dc66da843b086a317c7e88db89b47179c4e449758a4625d4541d1cf1b7926ae4d58f0092eb25d42bd85231ee215546e48da3150609647fe8ddb23be00f48df51158146035a541c5250a46) (q (ReplayFast.packedGroup 6 0x32860a883cc993f422c2224c9d830e48241c648158a52149c29286ff0dfa1be426381230c8e20542414c378262428a612c1f3230530860a98bd31f5a05b260fc1ef07f12ffe1ed84168ea30d8412b45fd8bfa1d425e9c15317a52f7e0e2881e8e5f371c11d8c248e3b01f4397871c97bb0fb45af4bd387da193c25c478f83de1e3a5b5c70f0a152d9e8c48cda96bf462c6cd4b5d83d60e848144b5983ce25225a9c3a112a91e8e207840d1b8117f615f85fd0f4627d25a7c1310339281e2be83f88ed724a43a8c2bf1221187e027900714e901ee70a87510ed6094c90185230c3e01ec14982950522488c0838cab1ed209d41bb8c9524ee155417e8cc68ed7187c03d829304fe0a5470a85230a421dac12c9223140e418c917926e940f14845f08e4f081a281a3b5c5230a42178430f807b052609fc14a85532446148c3b59063172a32cc226927a8ed72f84721840b089a391a3a8c6ed2406187c03d829304fe0a541488e150a421be49118751010a2d3c12b8221020e32ac7b4876b02be134426686390d392d3e14982950b32041c8df8ca08ea3148c290825f04aa154c3a89063172a32cc917927a8ea314843a84a07a45e391a405cf8902c1201e1c081e28f5b428c841815102a6282409b84c9140d1e8e0f785cf07f119e615f89f48cdb19441a886788bfb0afc911857d13f10fe638791e10a2501ee03d89c8859f04940f1407b80f626f204ccf9502d901ee03d8e1501320d1403382cf06b6241c4d98151138e0f363879082859f01ec04c80670c3e241c4e589c70afa1c2c1a281ef0a26428c3f1881d251102664de8e150132166437c86ed0d3a1554901807b059e041c82383cd193e3bd21e6c5e71dd2102477042cf813238542cc86f90dda1a7431c861d0c3e241c4e389c10e1e07bc28983070fc61f3c0a4c3db092902664de8e15013201ec8ff904704ae081c03386f9120e272c4e3870b0afa052488089b30296134c26884c7222212642ab41e59db6328464c84351939026630f8e1500f6094403386f9120e271c4e581ef0e1e049c28989b30fc60d043a4814b02ce0c1c880407b939226f403d83f91c2a088c30f81f724061494291853d0a421784226844903ca16641ad8259250e08848fd85fd0012012c00a81f30bce0b9c0a0927524de30c45d78bff1eae0f3404c81132301079629185210bc21124901807b07f23854111861f0a7a0b3c8fd89cb0afa17f42a98b5f1eae07948ec45fd986e30bc21c8b92859f148c29085e108921134901844100f60fe40788e150446187c29e928720c6154c1278e11059e2f4460f8c211f022f72167c03b1eae1d843c182cf086a2f4c1598bde8acf4424269407b8c3e14f470a8223240603c429185210df21784220844d089201ec12c85530b32159c83191fb039e49a22b3cde91c2101ee90185230a42187c29e8e15044600b47ab87630e660fe407885250dea093c94391fb23ae07cc2b3835b044200240258013002a050403d827705ce0e444dd83b1127a26cc098839705b234422b3d2030a4614842f083f9250e47ec0e7844d0acd07962be870b03ca1d741a2861f03ee14f42de886f138e49c463843f987f226f22d7cb8d184e10e461043f99c2a097c1fc920323f6073c2908255245e16642b3c6f924d10fe62918fd10a42187c70a8255245e097c2cc85530aa215ec90180f10b9e178483189cb08821c2c1fc85670bd647cc40845678ace30141848c288acf10d4604830918650fe64e5870b040e088c0fb853d0b9e00b47ab875d0ede1e8c3d685eb1016201c2b38b5d1dc23ca45ac8f1f1c8619b404e85af1ff21fb435283f88acf0f242058b671c8e3ba45b58f371e5a19b42d785670bfa1fb23d6c53d044600b47ab87630e661d744e5870b040e173c37c85bd1c121eb4027807b029213444d9815f24d11eb63d1876f1db23c5c71f8b531e362d3c3d64e09881610d477283091e5d17f62fe875a8f5b19b404e8ff908220fe43d686a50fd937a60fb802d1eae1d743b7871b1c2638241e5804f1bd21594705d26d07f537a67058de9013a134c38c8497094e383408a8ce69c1338fc704928d1e2d384e0168f570ec21e0c20582cf1c260acc21a8e449c2710d47094e119c224a3c5f08c3118563e0615987751f021fe2947c02d009a3d5c3ae876f0e36134425a928f0aca0fea947ce471e5a4a3615987f8a517063c0c38482a5130c4c33d5287a462155c5938b64a50b0d6c1105283805a3934206804f1f654a063fb87670ee949fe0af834098f72e1463c840d18f549f62538f08a4f7102c65c4a7794ee1d7293cc01501151e563ca8810a4ef411c661ccc31966102465c5275805a00cc5ca52738c4619ea938c64b0c9a1d6a937ccc3172a103465c4f338e1a49aa792cc371e4a102c7995161a2c21d82901c2cb240549ae0f88f758a263dd407a47758aca1dd2901cf71139147b679e8cc3086e3c92899c12524893856164920313912c9e34d8b269c2338445eb840b1c291d469178be11c86102c723451f8a3e2ec417d8c00837f041c607419d833a06fc0cf46738c4a1c1c3a88755103a20b463986c90dc219ca894c0371ead412e1f1855683831c34851416f8cf6208c3a5816b82de07040b5502fa266144a6edc1c5033132b61488975852a0a4c6554937a1d63f4c0cf46738bce19ca166d02f059a) (ReplayFast.packedGroup 6 0x1f8c3e78495092218742ab806b07c5070603d83f113be165c2ed89fb14be07bc52180e31472173c532850f0fc61f7c3ea87b917a642648378a5114b20fac1ab92410382284c8c58a4a8f5b1a741ad84c914261eb4528447193a611c426949df939a27ec15d899c93b741cc853909893b3098c16c841b1c6911c637a85cf0df2277c4ed89d50e1a07bc28987e30fbe1f543dc8bd3213241bc84b89d713b20fac20c847109d20754263493b826e24ea7d6c1512349327e0f78a3d82a23e524ffc0e30f83055464f47b38c4a18ac4ff47ad82a2327a26bc9f50576265a1f8c3f100f6176c26b89270e121eb4488891d123e172c1d1850b0b9e1f7c3f087b90fe641bc50283ed1242132449147ad89ae0fc4384892b1f5a142a26bc4d700f617d41f885db0dda173c37c87b30f5a27d45198a3f0b96038c1d190470db628f41ed81370c561f0436350478dda173c37c8a3b147b291431c84c90d3a29341ad8153193e283251dc3db026e18ac50287c1892a1f044164a058c561b223d6c07b0bb6411c38481ef0a261f843f987df0f721f8c3ea85cb0dea1bb42e786f90746414c88786c9226e1b8430e862b0d3a0d141ad90650f5a41bc5028a3b02a2132425c8a3c8f5b07bc28987e10f6e49ec3d65065945628c450b8a2d212e063c20c8f16a08f07bc38489eb0a261f8c3ea85cb0e12176c37686f9074646044f6861d0c561a744f7835b0992278483289f08f6747c452e807b23e20fc494685cb0bb628fc38283a30c4a411c4a984d3252220b43d99099251d4a4631287050d821a84947c4ed14a54a364fa91f180f60fc42ed86f50b9e1c240f785cb0a261f7c3f087b90fe64a349478a371482038c84b90992356293e20c8a5707da293c1d186c9226e18ac51091f114914a3e94483f0a3e311c48f8528d87e227e4944c70903de4a1e2898fad8fc21fcc7d6431f863e0ae25a7c0c1169d135e1f884d724e7240415d891089af01ec1f885db09ae442493982bb13ea07bc38485cb00f21aec8ea9181221e3b9431589f3127e13b44f75273a4e6265a93dc40d081610fc059885aa4e707bc38485cf12fe263c07185cb074646ac8c083ed0c56264c7b7c4c91321327e1f68655193d3c5e24b84e889af01ec2fa83f10bb6135c77ac99b057627e226bd1090b9e1be438284d706b20aec03c89f513da44040f781c902963c5c8d544d7a2121c1477a84d71edd3bd693991090e0a25fc269898f132e038c0f785cb23563bd420484a31dc149de1ab8997074649d631291e0a4e74424382836509af25fc4c7899701c607bc28991ab0fbe0fac3dc9099132a0fb426b8992a213263415d89ea902b134426bd18b09a50fc61f890cf00f6176c2fa84d7120e148437686f91396442434e86391842095c12f84cd00ae040c085881502be0882884c34506b626f44e3870903de144c3ef87b90fc61f542e789bf135e26cc0719065088a270c88484c91381135e483807b137a17d41f889cb12ce271c03c85210dda1be426b869d0c7246cc266905524fe0d4c38487aca4e3418c926c277014e043226bc07b137a176c1a2836706ba135c4e3870900f20d14851812d0d262c9c1ec91dd00f21c240f785130fc61ebc20b823d04622ecc194851ea42b05449044bd5847a08945ea52098e12420a26bc5cf12c225ac07192090992135a904c96112d625cc90a80e312db1c240f791aa89af25cc4b6870903de44248d543f1a3fa189403d90cf137a135c11180f10bb6178c29e85cf07e1308691791c504b10fc63828907137e26bc435886f05aa271c61080e30efe07bc289831b23561d9c56087df0fc20fc41f786e10c961ddc3f982110eb61afc2d682b8a3f712642634c218e0a241c4df89af138e30844d9482b9056142a8f9c6f9245e088402f84c6984307bc07181270ca246ac2068c7089af01ec2ed870512ce241c4e389bf06b207bc90989bd1842160c4e18513024e440463887e30fbe26cc0e286e10f5e20743ec841524e60fac4e08fe508c611c426b89c4a3d3160c20b51e18e0a07bc8ecd0dd0dc22b028c5c4711fc94626382918183de384a6b6c249045e08ec6b64f6984fe2f82311c7050c461b2262bcf6918ad444602b808a86e303041d08b4e838304dc0f7870d06ae143c31381c10fc61f7c40e87b906e21112884c1ef0e12144c3f187cf026e18ac851840b0929433e83d807a95172a2c33a5047818204c482350c586ee09d2845c6a3219d41ee2ed8458a08f172c7ffc19d0eae1b2271fc1311c7d3eb638683a30b961894364419586ae1c340ca437180ce103433d834504bd0c8e28987e30fbe1e343c8832305660dc27cad0410a1924de09881ed074a24dc0798ee49f0307b41ab870d17be03cc8504bdf82620d5c3868bdf18853cb67968f8111a20aec46c4f8191923cb679682c7058226ba796c967057a25fa465c8db0576232a78fc15f06853c5e1f592689dcb04c41d290eb0fc61f843a4874f02ce07148ab4edb874204c40cfc0c120f6067a722c4e9092e13ea66dc23b19b538fe1d289369c2743145624e119b362d7c206851e832b0e840ca4e0d80ce09620cac1ef0a261f843a781311886428c0e280f3032926a638689a896cf092411d8b669b3746245b3cb671b36378a704c131103d37a6027914d1ffe01f228fc51f249936862f591e90cf5366e17f83131b41))))) (q (q (q (ReplayFast.packedGroup 6 0x11348ce409d938e027449e81ef0e1e40bc09881750c6e48341c985130fc21d3c275928f22ad05d649e813103de1c3c7b885cf0df227341dd83a50a26376c3f187df0fc20d141a487490eee1d3c4d789b322ae071c0bc8177138a26ec561916904c2073c85482b8813b24f44e381ef0e1e3dc42e786f9138204cc80c87e30fbe1f843a487770f721d3c5ae834522f2050c1a48ff1013a26bc435886f136620948ab819d20d6071c0e281750166059c0338029021a07740748341137e081c83790970572013c563482583de1c3c80c87e10e9e04cc5ae83451fe226ec1a489b310e221b44d787df0f721f8c3e7902f00f61bd417683050926118c9038825137e177c2ee853b0c5e0b7468f482587861c3c0719097104a10640b881792081481e2f18e150df2466403d86ff0dea1bf4376814b02a60cfc1a089c305ba402c7f292070a7545a60f786f522ae06740e281710166059c1c780670b66493204ec1cf039a2d741a2870f20321f843a787df0f721ddc3f18749026607bc03d86ff0dea1bf437685cf0df20d244d7886d10e221ac43789b3067e0d04103900b1fe226ec16e853b0bba16cc4df8f4b01c641bc84b83930572455c0ce906b013a3fe40e2877302ce00a48b44ff182ee0e5c7f85179938e24f44e08133205e273438790190fc21fcc1d2862b0776050c5628d3d0bce1a3c69c4b5d8e1e40643f0874f0fc61f3c09981ef0bc638548178f7100f61bfc37a86fd0dda1be48508b5d1bb6019c0e2815102a60e4c0cb89b3138602cc1ad845b24fe475c805922f1fca118c5b384930b6618741c79179073e26ea948c1ef026e310a91fc1d5072140be4e589c703de40bc2e784d309e227342e1923ea05f40bc4e5528f82f22712946c04302814a1e0ff82030679484e2d99062a05f24f40f391fd2426187438589bd0afa40ba93dd01b0ced48fe50389bca4271c2c49e81e723fa47c44e68131241a0e4c6ed520d8dea1bb436c51f1874a47c2903c5dd2339376e0f385130fc61f843a4874f1bb605a28f8c62523b146ce0b884e8a34b15a42ce518b8cee1b842f386bea2f31bb437a86d91399435e0a7857d1f6700b47d98e4ca19f177c8bc50c9a07e059a85fc3a51279417e09b86271515411e0a881ef0692481a820c4e913893c261eb83d3098d37461a489b299e721b4438853a96cf080c1eb86190a7521e6171861a8f1f1e3c09390c923ed212e424884b0a7521de43b88790a751e360d380da8cab2d9c28f441387b6104a25bc03d011d055632a81550dea1be43ea878d096d2d760f78133208240625a7cdd10816371a527c47309a519ee23c84f4896f12dc86b846305ae186a33bc67b0dba19da51ec6d70c8127668d9824522391ece3d989fa905727ac15e88e48f7723bc15e89f48f5b1c243bf85cb0dea173c3ef87e10f721fcc84b906f2132293a3bfc7090a1519d607781e288871c34313882a87e31c340f8928713f507060608b5c833f1c34312850b0fc61f8440e87f30cea1b84639407b80f6176c37a86ed0382110c1f8819f0c761b641c984eb09e2249c488891f11f6249484c81eb0f75067e1f8807b088607042ed85250a461bd437686f924e6249c2cb877f123e433c36c839309a61a741ad8915033e13bc1d6842d124a09d448d82e513b1067e47d917f03d6067a3bfc1c112210fc60e083f11259110e48381c180f6176c37a86ed03821dfc51e84430c761b641c984eb09e21eb451f8a5312a642640f387bb818205e485f87ba8f5b07bc28684f109d60e4c3ef87e10f721d3c5a790990f5a252a5a7c393169e2542221c77f147a01ec0e084430b2e176c29186f50dda1be48238a45219e1b641c984d30d3a3c241a2835b026e28340a88cf309de254c0f3905f169d33ce51f842d09ea294c1d6841b04ea28741318cf2a08f1dfc03d81c10886165c29186f50dda1be40f790cf0db20e4c269869d068a0d6c91f83ad037609d462b4a3d8efe070437a86ed147a18ec36c839309d613c44fa89f3127e07bc823850c947b070451e90cf8c6a134a51ec07b0886165c4f789f503de1bb437c84d30d3a0d141ad8137147a2782823c7e101821d3c8ad477fa19e0704221822301e226bc03d85db0bc614f44de89bf05aa271c3bf81ef208e270427591a50a19411e0f7886f10d6173c1ed850d0fc61f7c3e787b9213241bc84b89c507de1074277875b127a04cc24885ff092938d60538276888701ec2ed84431c6a0aec4c791090382135c0f782bb208e2644275850d20ca2652823c1ef05760f6c28687df0fc21ee43a787b72132265427789390266030421f8299033938d6221807b208e16540e089cb241a176c71a84eb2315411e221807b0382176c82384eb138e07bc28689bf234b41944e2518b9396429e4e389bf138a41ce0f7850f20cb1efc84c504783821bb437c84d30c6a1a741a28e35938e270490981ef149714343f18749026e05aa221c07b0bea01ec0e089af2212135c0f785db0dda173c37c8a4b0c6a1a741a2850d12fe27b43f187df00f21d243dc910d02d607240a9844313e2106c26489f309de45fa525c1c1135e135c0f786f50dda3bd428787e10e9e134c31d86d9072613ac27889f3127e1eb6060915a83830fc403d85db13be165c4fd8a4314be28e407181c114961bb42e786f90c721eb2525ca3903de292c1ed81370a1a) (ReplayFast.packedGroup 6 0xd841268fe502be2d9c1a1428d8bb60a5c41784d3051a290c4ac84ed14be41cc52c4de98bea17642ed807b0df2308412c84d103fe21d480e428d89a6027414b82bb105e37a493b85f50bae01ec0ca81f31ec20a34100827504ee060c00f84a71b420ddc0de4da1894a125c8d1428d813a36841464f6183e61bfc37e81070202069c12f825903c60cbc1b04da19b4202726f4d28912a536860dd8c56905f079c0c985db013a01ec37a84d31b42297c45288a70e0a407406085cb105e287427c8477031e13a47c583bb071d368667b809c99c70d5c4414c6d8402080c450925b11191ece3828512852f0a5c2fe89f6852f27e414b87b3127e27d463684f113dd31b60f7850f0fc620743e7874906ae04dc313816b0cee125420789ea8f67027467b89f48c47079c5ef429793f227ec4fa8623013a1ecc0f785db013a27b449f85cb09da143c4f987e10836443c3db829708791ece3d985cb23aa4622311c9f513f61c340f3809d00f61bd41d385130fc21edc3f98ce313e62214443901d0b96030421e8c6d2052106423b91b2832b02740ca83f1917e0af44884195832a02748af83f1057a23bc04e82bd0596176c37a81ef11ea239c2e5850f0fbe1f843dc87f32132425c47684191b42231427683a30c4623a26d0c5cb0e0a0e9c06090290c4605c478b88e887e323641f889f498db27ec3d989ef02663ffa1f8c09d07e2457a0cac09d0596457c6368da10f761c342e785db13da43840ca893f09de106c4f94da191b231b604e915f057a23bc04e82bd0596176c47380e31e5a088c2ed88e70b9e33dc4628c6d09e223a2636c35703de1c34313813718da143c3f187df0e921f3c40e87b902d6125433b802f081e37a42224cf786ae236e38683a111010b1e46d82c7130121e623c887888e31a840bc847099e7189438691d899c71c34865829b21d1332e665828519b917f604e85e30b8e17f2661c5b304e931b60a9864f06ae417a527cffd0526330a43ec57d026218940b748778c4a368206bc0d718ad21d652784c690e70a146bb428d9ec20a32433d119222d219614a827f19ed212e14c82911b612096275819089270d4423141558a1e193c636409d938e01ec0aa809d104a21d42cd85d90bb6175c37685cf0df221f434e84c90c6218dc433884b10ee2194439849303de1c24811487d8b9e02742ed882502aa21d41ad84c9203521d64e3807b02aa027441289070bae176c2ec887d099a292c4e08dd110e9292e37c919908b6057c8ce8b67098d21f6483834506b6270443ac1ef1366054409b8f94904b271c4128907013a17642eb815500f61bb437c887519e618c42fa869c90eb055404e85db068a26f426489c302a6259c03c9083221a1b743a29249137d21ce43a88730a752096483809d0bb2175c03d86f910fa209452592171365292e04e85d9043626f403d85d719e6176c4e085cf0df226bc4b380791366406c104813708f6338c8d78bce904b2b1c5b384cd104a49fa43ec9c1137a0d140f7896700f2292a43dd03f0a19219e43e887b203921964338865203940be2b8922ea0470fb48118512a037406c4de50238f7e41ba80dc9af137e270c4ff89b29ee307fc12a4b5d88f2186a562c6e10fe631ca3abc9bf0836271204ec09d139111c60cc875718e50e2e0a886511515055648389cb138e0e2c0aa809d135e27242ed84ef214d0e2e8fe847123fa1c3404e807b0dea27244368871127a175c80e81311bb60e4c1cb838b137505564e391fd02aa11c692089b282ab02744e485db02aa11c44d84155813a2b144e4807b02aa368c93a415582aa0e4c93a4ac7867e0cf40ad821c958b27340f78ac487170b741c54ac58e1a47c449e48838e1222060988dda904b497c7f2478f8dea1be416e923f0685124e44088830a75118e0f7850f2036118a0aac5d70dea060c87d838d040209dc16e815488c71c343c74155803e40720a4c7050291027604e8906829307ac8f8409d813a0524278902f029205541a289cd138e07bc38785130fbe1ee403d86ed0b9e1be4436887108c6177c2ee853b0c62170c34e857b183d118e4d784631379055603d85e3139a05244e381ef1c2a1c3c28987e3205e1bb42e786f910da21c424985df0bba14ec31885c3183e15ec34e835b099226cc0aa89c2892726f44d78149138e07bc38785130fbe1ee4231d02f137e038c81184c91385058e29a85e0829327044e381ef013a1c3c28987df0fc61f3c3a48f7103e613f409b846309260d244d789b302c6059c03389bd02920eb44dd882501d206ec0864825935e0f0c4df80e309de1c940bd89c482931bd437686d90c3a05220b1c3450df2271c0f7809d0e1e144c3ef87770fc61ebc2e781c90296054c0b1833f0682270c10382b9137a098485288291fca0fac209449388c6270409b89c703de178c70a809d0e1e144c3f187cf0e9240bc03d86f50dda05a40a889b306b626f41f083db092a348c30e81b90db1118e4e08137138e07bc04e870f0a261f843f987e30f9e1d243ef8f7103e61bd44e6862b092621b44388463104a0d141a489b3158e059c0338ac50726368c87d85b324e12b162e18ac4958f27340f784fd0df207240e292071376368c8454825938204dc4e389cd03de178c70a870f0a261f8c3e7862b0926118c81786f92522316c0a889c313663f941ad919902eb)) (q (ReplayFast.packedGroup 6 0x118e5cd801918b21cc4813846311bd45d616289e0a2cf1c248d54b9b8bea2e6a82bc70b11e12e6e82b852f234215a42ce85290a4a094c12781950192034437c836109a21cac8b38b9b223e1fba8b3c0ed1ee60ffe1ff8064a26b079c0989200a0af02cc00c9057068a31648138c9d0e6241ae3868075210a07249355057803231648138bdf8e6246fc5ef88c4993b327451a502791de409c52d4c5991e631645304fb19f6201fa398c9290e6222fa813c2c513e9327616289ea90fb003c00e80d4905f00248ba4751894e06f2293c0e30571058e2048a74803300640b18751010a176c8ce85d70bb220bc00c810b02061d440ca8527204e327492486ff0dfa078c1be887c905f134437c882f1495327615880c7020a03fc64e5027820e0aaa61bc40916bd30863828a5e8ea300640b180850f5a17d43a84a578812348a43bc6ff0dfa1be41a181e3052e49121bac397142d0a5e37f86fd02420b3a0b1c375125200640ca923f052e07cc43b8c3702c521de00c837523be019c0a58a612202296a1bac195247e0a5c0f9903f0032021c2e788771eda0d1461090b3204e0774395815702be0dd42248a570162249c495891d124609ac27e870d0afa246c82b892d075e06f42788144a0af193c31283bf103644d252bc06706ae295a813c6ff2306058a52bca5d0e1e07bc28987e30e92052c0b38303026e292427884ed14ad21de22b829710ee249c495891d0afa415c496862524f61dfa43bc195003248fc14b8c370296019c2e790272202415c43b4c3781d207cc37f86fd186d21de519857d10ed415e0ca83af249921de3858a5f236621da813c195052e03a40f9923f0032019c37f86fd14ba1c3c841814b186f460c87e925082c7021c15582b102c621f2532c26b016121f637f86fd22f247dc81347b183164992338c39305610dd615585b30f61058e0b1903f0df20aac2d9826b06ee1ec412683610e560d0a1b7ced50bce3b4a14bc01900ce299414b91df125247c452d8c3712a90a5e532923f032a1c2c14b887d124e247447d91bf0afa144c3f187df103a1e4483582b107260eac48d817720ae0dd41b786e105e619c2835d1bf125a41ac31286710dc2437243ec29706ae299214bca650e16065443e8927123a46fc2be85130fc6207433b8627052e49341d588fb123624848b38f9789d6249243ec01914ca48fc0ca887d249a0eac7cb5271867e09341a14f9780ce1bfc37e810302163e5c0f19251855647de05591789f2f1c2c0a591011466254c2be81e71f2e05b4526874b02be208c8fb8a0ca49b1bd43768b650db121f600c8a65247e019c0ca810302161c2c37f86fd05560ac41da837d03c6052c8808a3314be21f44a94a6594ba29948df8a61003224ac52e923f00ce06542e786f90e1e49341a28f6d13f2144c3f187df0e921ddc0b381c902960d0410390570571493638790a2a493057c26847b18a5e17842b98256882b1ec420a523f820e0062917c203024a191a64ec2a9193a08043234c9d8dfe1bd437e82a9193a45e252bca5d14ae24aa90bc4371a892996495813112ad295e0f78a6514ae481e2e1910ea3fb37943acc75919b9447e85b911f22f147ce30782e6a3e31c3452d51e381ce019223ec47d0c35476637a82a5071a45e27dac02d1f69475602f87ac82930d5c0a451bf83d607bc47d51b38b86297a5cdc24f1735462637f86fd1f1945e62d9827aa2d33d7412c51578aa24692890c1f3019e043288fc01b05d1445e3878ddaa1c307bc49450a98ae21002853c1cf23c5422e073815b00c941ce00b80130012084c3958064a0d723ec1d2892c803341ac00c85df09a6134424b8fe506c247cc12a506b889a0062784ca5d06ae249a52cc50d0fbe1f843c8874f1e12456c52c8a569e13251c7e289508033006422b42dfa3320b7a00cc1951e1217d400c4c2191660d5c42848759166189445b4019818e03342688c2104b2097c0ff801903fe13441978fe507ae21d200cc0191ee621d2610c5d90bb6308214bc2971255417e15582b1075209ea820c92703ce254a784c195207e17d437c84d120be04340e78f09032a40fc2fa85d90bb6308443a4a598e1a067488f8131124921d626984d10df221d452c9041098d417e26984d10bb2176c37c81dd119621d452c84c707ae410624c8557203940fe10082aaa0370ab41c6827a9fff15a42b982588a5f1bfc37a86fd0dda46b48d285230bc1058e29781628f5b1bfc37a86fd0dda1eb27fec5b108613e9607484569ed3028404f81e29ec31bfc37e8cc31c6a3e92727c009001603ba6f4c12506f20b8a465c05d08090b1e16382bd119533de2c189988f1b02843c64be19ed22f22541c5b304ed2906928827f052a393c723840d17c123f605581e291b70aec4f847ada01608822fec2951c790a360d080da832b0274146876b051a02740ca9272852f24b40a488fa827704ec47e428d852e2d9c146809d0bfa29848df895511b6296a14bc28d013a17f45318a61237e2a0c1d191e114b50a3667b8b67051a176c04e82971482299451b87ad14b933de146809d12ae29740f38eda94b34484268428d851a29645b3c4f109a5296604e82970576065449c8cf709ad06562fa85d90bb6065403d8c2109a2296412c825f06c20cbc7f283d71bd129662eb85d90bb61be404291c5105e095c5258220905f) (q (ReplayFast.packedGroup 6 0xa24647505789be0642820c10705613f367e682a1051e35e27e6cc77051631827d9c00f002e023a74dc059233938a64c68a35058627aa701c4c922d937be02b8e8a8dfb38a437e8e9a99d739d46c2822b1bdd2a4e3858a9296d71c3c6758b6a97e315cc10d4a0982a628225eacbd517e117862b985e097af2f9c73482371bd908fe5eb8db1047e2f225ebce03047e089c5eb4e03981e08a4701423f847e08cc6b74f959ece0a2c7b5497792c625cc47f812712ed2e165c2828f05422ed27c0c57124553d260f78f94972739a4731840f17cd2e3e5c7840917253cd6207840b1e693bce02888129adb08041544bd59ada2f5492e4edd9a4634bc2448d28979b08fc5e6454d8a9a3a82745c573043938b6750848f1a1520d641a854d0a9e3a12713ce27091e122c7794e279dc6123476e4bf19c5a2fc47138bb69c5b38b47e68d609c5b090c1148df69c572fc41208bb69c533a6c246848f1cfd2cee0068b3a9c4f090c1158bcc9c4b2fcc5edcbb705162f6a6f9c1eb20f9341e161891099c7296c16189f4996f218445782c3110d31ce26384cc97db31cc5f88bed08122faa639ce8b081a103c73d4b85970a0a2c5c145e5972a17945e44c71840649d25bac04f009a37ca562cc610816318a52cc61914b12a3e2a38fe29517398c732840b17cd22a67418e8d08162fca33dc67b09990a1e14388a89513363c715828b1d39287e62b809c940f389c1458d86915b36241458e28850f3d2471682871b2122a67128e7705163612422c70f16e920c60f5907e8fd3134c8fd84d087170d441c545f38e1e17ca3dfd1bf20811ece007801d01b517ce2e385f28f0f14442be8b748be315f42f84747867a058237ec8311a0d19ce2058cb68c4f1c3c2f945eb89a611d426845598dea061c14b839088ef11dc27d44638ca20d2c228c70d2495110e3868a8f228910862d884490859107e37f86fd0b6609ec8fb80a703c50c9619281c506e50dae7b681e4863f42643df850c862f3f3c63940198f6600620f4d12b0fc21d3c0f442df87560ac20ccc08b04b1065e4148fe480df014410840198032065c62c873103320b7c81381ed04461c3428787e30fbe1f3c40e87d906ae13c418b88ad1152291c3138137088619dc8978c4321461b843268495038a05340a7806f0a82161c27787f714aa1c6421084d8862f0d5c3868a89026e0c7a04cc1530132442a16fc0190e62066462c9027062e48048ef862505be118c8f0431fa25e327216fc195032e0b7c2ac4319894e134a18bc70d03da480428787e30fc220743f983570c4a462c91e41998032409c00c88f1003206540cb8c5911c2114418b88e30e62415c13e82230b9e236442281ef0a1e1f7c3ec87770fc620743e784f109de066447488ed0c4e04dc24a844302f61a9433b8c430632150426c81c9029e0dac20f831e862f1cc482b83af04fa088c37a8183071a0b5c0ccc1ef0a1e1f8c40e87cf0f0e13c44748627026e125433b90a318860c5c207814f1f65065e00c8c590e6206643398197148e49147c09026832f066400c85eb0e6219cc62c924502620d5c81391f1032e13ac52a419783da05e480c87e30fc21d243a7816b01e6065a339c0190e620664922813118b21c2c1ab9027214603cc8d045eb803206643988c59240249141d28ce3204d066600c819911e10c6631387490f0e20740b4816b0ce60c620ccc0190bd60662339d0d70ced17ae39888e1118a04c462c9057204e17ac47490a12032189c3f187cf103a125433b840f11c917ae4628a1f20ae13ac2f590190fbe1f843ec874f032e23b482b85cf11ca281c2be8c7108721b843f4419980321cc462c88f511c223c43128a1f20ae231409883a50ce606640e2816915162b143a351758b8644da88fd17511bd3ffe1cb839912b1208601e80d488e30e9423842df8f660b7a3fac25f065e09622f5c8ed02f22312228c01911c223c462c88f520ae173c22886250cee20843fa85c30bd53d5612c8fff20712f7e05182a8943f079c462481b903648f216fc01905be409a473c1f10a1d0b7e16f87b38bb6006422c42b984c20ae2228c57d11c90b7e93580190e62114416f44638732287a228c3570166468216fc46308a222e400c8f550e6249ac0ca86f917be034406488e10f660ebc473919905be1cac19f911f0551239e231825f04ae015c3d6445180321cc493580b3068a46840ca9277019203441a280190e6207bc9358f5506c21ecc46c88430e56143c3ef87b90dfe1bf427781a7036223b40f1909908a2239a3d9c1ef0e1a23c447a86250f66170c56087e10dc24a263f986bea4ef0d1493580190e6202cc8d08bdf803202cc5ef926aa4eb0a5c01250398dfe1bf48ea90390441444612f8257007a4442935c01920f63162932c11d251905563868154a4a3180c946524d946e0d5c48e4b9b94da0ed41544a598252120a525cc1108163b8a231cb9b08c6296452584d091c323844794a598166006462c902714b23274398915786ae41aa52cc0191736118c813915718b215ec05981950dea1bb4398835703de1344269845b05ae23c428887e3103a19dc31288f50db213c42758393075629628bad175141d118e2fa8f6d08c549164aa923f858a24fa900ca63058a27ea8d9c03d0115292e2b485970bae176c52544638032409c3988c590166118c8d0d06b1939) (ReplayFast.packedGroup 6 0x13cc388811f1d5e0f3c08b8e330b5a025c14784f5032607e41ea87010b6a1b2c92c84331d6a111c009801d0a8a17fc7559175248a1594230875b01e2401439b8bf90052030a08fc615023d1abe21d80691d6201a421d84391d5a2c94106856f094e1eac26986af087601a49528d99164e0c2475247ab894e1eac2cc84d28f5702cc21c843b00d23ab472c8d9905422fec2b781ff094e0f543d58d1701ba1acc2794d17841a2c947c94bfb813a47e415547ab844610ec0348d9915ca1d843c187ab17f2396407982a10bc60b52357c5a10bee17d435785b525264002357c5f50bee15bc0ff83d50cae14ec8ba87010d5e13ca3d5c03f00ae094404740699f0e01a43d58eb71a351eae21c87ab09462fea3d5c53f00d2345c2068f87199e0a8412190b50f5603c46af844108b1345e03484391a2e2dec7c38d149a2f3e1c68b4b7b96f6111c7bc80090016464420240b5888e1012034c4a300d200341f14069a54e4ad4033812d087210ec05980691d6e36741f0916b07c602d46cf8ebc80d34a9c95a84391b3a4ad4096843901663adc03483e11b3f148c5bd83e3001601ac2188ec51d7211042068d9e80d3019c75e83e122d601a41f14d9d890212ec6ce8bfd1d7e3ade2a9918e9b3b36742068bfd1d6d367624084b517fa14fc6ce8eb704861eac8a64d9f8a7e367c75c82430f56357a95ac43917f52ff626d848297f70f8486183e30a462fec005806b0c0a2ff2952c5510aa63ad2941c2fd061e0c4c6884ea9a5060bec1868ea8a50734f417a8d1e833705dc1cf819a832f065c22d51758e2217d495250f1801600f482c50b584864a0a84dc2b32361424e7ff89469fc3141c84d4fcd88aa3e2a257c61305d5070e257908c81fb013c117856500fa424c87840f781ee070c07e47db8a261f6c26c4edd857a037c07c4e4385fe364a713c70722e92f36290852d0c890c961cc832496b71c3c85a48fd84e6029c47e4b57844e08a45f34b55979a37b25a3ce271db92c8e295853305d22b1a586ca591fc92c062c985990a752aee55d8a909017202c0f14ae38a6214a42ce4ac9969e3ad417d8d46953f151c2a0854b1e8d1d1e3a381e2950314ac291859c859f0f1c0ab82cf13d3197419f49e38aa63f824bed0af03791d0e80e85f884cb3f347218dc9051232ca106cb0d006a25f43a18a81045e013456482d116462d6c54f8b010b5a4ad495c827d15c615240168f570eba1dbc3b3826505b208324becac905a22c8c5868a9f256a2d6c1e286ff0de20f1c5ab85f90bce27a416c89e28e872d1c5868a9f256a0f143a1825316aa25f23a1cae315920b443a18b2296ab2a7c56482d116462c3495a83c705b225ea5a3cb0d006a08945714ac9953e4ae405982aa9567111c8f74a9f96b60f145798b55153e02cc55982d1168e2b2457152b996b60f1495c8c7d22ba2a7c5aa52b996b62c3458092b5050a26ba95bc01b001605022c3c55f0b0d2a7e21c8a9ea56b00d41598b00a09f1a3c827511f9f1246ba779c385230d27fe2ea89fe9c270d2488f4d1983f23bca5f1c0f3150d29de3848e12891b0454246881b8bfe11b2244c81b1a3e122468c481b891e122c7634517808a0352107c0971036145c28a820f04cd206e7ab834b0eba14643b782668c73150c1218e4d212a2f8a1a5ca771ead0c961a582d90ca21a8c40d878b0f220c920b4c13703de05a2318c6390c6214ea959c1eb20514ac62b68400831306340c452af8aa21672956c18f0d6e0e32955c56d22d94aa624384d28c7b154431e52a78a4a0f820c4c18900490206040853aa54b48ac38052a38d5613a2836c18f20d91ace35786b30a754a862b5865f0a754a7e078808aa4cb06d4932529d836e40d294dc0a300494a6600a821305c52cce2a78b328f571eac38d87650fee39342e38a74a52f1af42a285cca52b18bc31a90cea5270f1c32e8700822f02bc08b4bc780c62f1a947c5950b1e14ea7a8c65b0d392a360068a8c97833d441104b4fa51e0c4c17e8d128f472f043d18b4e978f15e42024bc1978e2efc2048bc0a5230bf45f250ef86fe43ba947ccd505fe366293fc52b0a46168a935c61305c9404e15280d88c2b185430887009f97197c3808615098d182630586090e0137de127901e8cb31ab41c845638baa08242b146578cb2195c29d4b15a0263f2a041c42908a5020600e84328003020c0008080848349ac4cc4235962a37dc12082351ac149de2ba8700a27746b42ce4eeba27628e264ecc9d11c9292e5258eeaa4eb102c742526b92fe0b144644e01844a08e4700408d801e005c04645f18e1617c292fc9bd20fb0e8c51c4b159cd241f46c14aad961a2ab458a525d808e0f8a92cc5b50859492e37a86e90bf11e1e3858786a48b16642c980dca45716542c780dca3f716442cb80dca3e315b42d051a1849e329a543c04f0bce14fc124855d081a2a1a089c11502263aba8cec56916c5462e49c899d073e26228a2c70f0e12298a671cce3132d42ae09090aa9ecf315c7b345e18b661782610c70d1841442e38591f0a0df1754837447b8cbe11ea572c54915c943ce333927ea1af15e492f4fd18b623f42560c3ad21e501a624380688e731c1456045098a121ce2864c05924b1211642285109bef37dc1138d8ea14315cc92f507d845637b27cac1ef21913dae0068015011d3d9e7b38f951ed6)))) (q (q (ReplayFast.packedGroup 6 0x66c21c8d9c9b3f229c0f5870903261aec1ea83d7108e144c27c87e120da1d3c6cf888e9c67229c0f5870903261aec1ea83d70b8614443f087f31b3a223c70cd06d09f1384e2668727098d383e7f8889a9c1707bc2884e01a5063aa23a9c75322b537f63878179026240922e8c5d10c4d367e05d819a91170f4c1eb86510c9e222c7f2889e9b3b0e7c89b4d99911e1a846b5d06d1145345e1e983d50bb6114a65fc84710e20af44434c6ba17241d415a4c658a4214b42c7874296f3197419e9033158d2dc68de8c6a959734ec6de83131e2925b64b6830f1d5125b64b68cdf05f2333a4b6c2f7062236923b8c1a907690a8e15180908c2b18542414415875240da209c44f1c9d0a8e5b8841315961dc403383eb12da1154714890113361c340f782a3082925b602c84b7011e0ac41f584050a5643c41d5896c95972dc402c9103096e2b2c20983eb032a1dc470a8d1703de17e422a8703080a144c29587df04ee1ee462b896120de25aa5b8c9970ee32b2c3b8439b82ee0e6c06092b294cb062c5324b4f96f210ec5514acb8826169422a91ee882701640838b4f082615b48f88ab322da148c70a90410556023c88190f1142a0eac1d4837d20ce13e2402c817041a1d1e21d843716e1104e2098747169e041c70a869905560164047803f220e35ac40b843704191d1e40284138ee22d3c4808e151c523dac02c808f21ae019c1f58ce303de1d1c4cc85110fc61ebc2098f6e8e8f31bc083810302162b2c02c84070a56410487882ab078a0df41bb874698ab1c4434e86370999201662a880518aa041c6328059011e00fc6268693062632fa402c80500b2441c6cc86991ad53666106843b16e135ae8818c6f020e01640ba8acb0e0216dc50a82b104ed31be2ba865b22d928562db837f04f520165a78107055638523d4cf1d08763cf23b8d0d70f52315440247698ed228543b84c5580b2111c202852b220610c23d4d0d7020e1ea462a8437118d315602c91068f53315411287a898ab31bc11e8c54969f01640ba84550e2a47bc2fc496d92fe263c4ce8901132e038c2ea896c80d32d3c0344d17a4e623fa67bc0e30baa46aa33acf690ce92f7e2a78bde94ef18ac53b4bfb876a0a9a403c335100d1806291860097f3283c1a4892897c718bc31a853a97bf00ec83c83dc964b0e945114b1584ee09cc2db838c95930a145644ae5840201641e9803d25352b2615985ad2326000c13349f79c261cc2478c9ef0586291a474c9ef058223a2463c8c71ad208c46e348c7847a08947074805900a08f41128e18900b37641188d6a8f5308c46344781900a27dc16088f08ee31da46b282311b5d1da611e8e008cdf2f7c15843df87be0f8a2aed0910a2114262c0870f16290a8e2be8cf6853b0e4c14e829123850a761518d91053a323a242c09d0bf109a61348485118e01e445e448580ee01d447f426992d2234c03989088227199c78f410f9cbe0bec68640699592372a018c069087639640878dfd0062044c7538d98822700c411885e70abe14fc21d806908723ab43ae875f0ede1c6c38f909b0b0a38cc3358f8b22e2110475580511c15043e018853f087210ec0348ead085e3aac72c85e700522fe40878d991cb23a9c11e8112823f09a42194113885e3aac2ae875f0e3e1614335805709a2134c24b8fe50431043e72c842f1d561574111824d1d4a3664753875f0e3e1614335866f16ca3ad2014c02917c500c6034843b006237f4758811f0ade344c089810f00260872087c43b00d23ac408f8d13006237f421c8ead022608345928485021e2fec2848f910d5f16d427084328a1349fc2d284550861121621d80691d62047c68980311bfa044c828442f888e2f1a087c069087600c46fe811f1a263ac40878113849e36641838ea4821f043c034843b006237f48008eb0821f01a421d80311bfa018c02f805708723ab4758811f021e15bc1ea820d20e6044c21784330a4616d493f850913d1044e21d806908723ab4758811f006237f42b78d13164a138422c844908c217dc94985a3254a0c4c6cc410f83fe0f5405981d703ba016c054844b0632136c095802508b2040c0244031887601a475886af1d5601443c080311c6610e4756811709c211242208565041a2c9472c8d99044a2b943ae871b07f612d47c884d0806310ec03484391d5a1e0422484410d5e3aac0288565079607e408f8d1300623ac41068b25012e12142fb8e5921361dcc3d4800707f6043c08984b509b6345a242c097087601a421c8ead0f02112422086af1d5601442b283cb03f2047c68980311d6208345928e5921360acc3b987710f52001c3b483fb021e044c3ba84b509b6088c11684850b4a3a9434b86149a2f18542424781887601a43578eab08ae01a421d84391d5a3e2c719809700a20f2c0fc811f1a2600c4758820d164a17d472c909b05661dcc3b880070ed2044c3ba84db044608b421692591d4a1a1493f46af80d210ec21c8ead088e1e0208fc43b00d23ac4357811e863302a4225842e823f01a421d8dfd041a2c9421c8ead023e13845fd8f9106311e0621d806908723ab47c5845708b238cc2f180f1051e3964159909b0ee21e0416982251b312fee2fa844908ad1eae29685250b39047e18c84a709ea06e42798711023e1bcc33e86d8823f10ec03484391d5a2c9410684a70842) (ReplayFast.packedGroup 6 0x30de45281ef109d30366b6886c980f19641d8483b80ee01e441d439d90da22d41ce888c973b08047b34b8584020a1c5c285fd84fe17f25c2c20110e721cc6de48a38402228c5c28c5f050635da5c2c27f052631d2451c20121f121f6098807302d51f4e43e903e8db7080c10083ab20411b26067903e8d8f063c45144458d921b6c36343ed87da1ee43e984450dca48125adc00f002e022a5aac2db07212bbe25d86de94af0e341c485b720c522de33f868b0e0122ce0db80a520c122be2a785411b1d229e00886b10d6a4a3a451c20304021adc1c8489f83d602ec7ba42418f02090244dc4e90d5613ea44cc15f0cce49a244acc8b1cfa10ec74a488f911e304c2068efe911f102c2048c189117103476c488780d230dc6cd475183e61d4243ac7150bf121c615290ee90c3301c2048c0c90af102c2078ee690a33a242058e7e908f3d4426647bd96ae2d522f2cb850bc91dfe32e83408e771ab41d590148e533a4421a8e988d873d0480b8f21087232d21c5c1ed07151afe38985f88a6f07bc62145359c46360c1458e6a89ff295c69244918baa408a1cfc39f2055119694487e088372d6c40843d788ae11841eac0e908a50f4e2e9862683b7076c380433d8cba0cf2107c183071100ce019820e87a31c24814431f9fd63d5a11ac76f1ff105ee2a78f5680df159403740f58d3a008e37986d8803f1da411a4011914e008c42b81eb110e14343ef87b9003e228c84c889901ea004427a40f587a603d407483d508a6173c22a88af114e008c42b81eb112a22cc3c38019196d0046008817b116e0c7c44783ab01ea0f4c453802310ae07ac28687df0f72221c00f88a32132226407483d508a61bd477786370db10c7e453802310ae07ac286801f114605e43f0874f072e43b4428401f914e008c42b81eb0a1a1f843a7817b116e0f541eb906d09d6383c44740118046215c44a817b116e221c00f853507a200441ea83d704ee21c418f88a320da13ac447889b01b6098c1ed80c118ed0c7e443841b1132229c011885703d60c7a20dc8a70046215c0f580f5110e115445783998ba60afc2f94023914e03d444383991132115445785d3004621c42e38d9e804705ec45b84f102f622dc1d780f5019e0e6444c80e907a60f54229841b111e13bc45188a708aa22bc387850b0fbe1f6437c802300220f5c44d84ff113e131c0ea81452391106e0f98023003e14d400890a504ee13c4067814508290e660bd88b709de228c07a81f3110e007c29a84410836223c35690a5075a060c22b827709e20e6484c80cf202a226c3de87cf0d7d106e443817b116e13bc4ed88a2873322540bd88b709e20f6c44d40f5914e03d44578847110e41dc423817b116e106c45184ef0731106e423841b09aa221c07a88af108e41243ef87771fde09840bd88b709ea1ca4852888e883705ec45b84f1073302ec42b40f582f622dc443884701be0e6445381f10836226468b81d703a2077444a850d0fca1cfc2488465113613c442b80bb01e912461ea83d7254511960bd88b7114e07c428687e30f9e0f6c35f848707a60f5c45184f50a6e06f4361812d0de612442638465113d14de27a853700460f440dc8b9d00d11b0e0bd9015116d1afe24383d507ae187436586d7092a13a40968aee8837211c45381f10732221c20d86bf063e228a35fc17b116e07c400f853507aa0f5c83684ef04f6223c42b80bb055a0e4c83f441b908e07c444383d507ae21c465f80bd1dba31ac39d82630f72223c84c8d6a8733211c0598895110e037c45381f10a1a1f9439f80f598b603d20bdcd9d10ae0e640bd84ed0c56226a0bdc41b02f61afc44c845511151afe4518e33110d05ee45188a70e12221c42381f10a261f7c3dc817b213222620bdc6c3110e211c06f86bf02f51b0e445841a82f7228c20d8399114e1c246ce88570d76221c1e18d1703ae074427985cb10e21d441d48875111e13240bd889f1f36214235fc8a70e12211c0f885130fca1cfc44380df07321aec059907701f222bc16085db10c244e443a43998d7e229c3848d990d760f541eb877f108e07c428987e10fe61b0c1cc84f29117170c457477f91161afc20d88a70e12366435d801f0a6a0f541eb84f30b9641b4438877f04f61f8415687f307261b0a35fc41b1b3a215c44384ed1146170c45786bf108e115444c8e33a0ca1dfa35fc41b1b3a215c2e188af09da228c45387091b32221c0f885130fbe1f843dc87f321321b0c44c83931a2e075c0e88751114e221c38481f1112a037c35f488b8836367442b80cf0b9621c235fc0b318b63dd220dc6bb11161354279841b0d7e1dfe3bf88a68d7f229c35f88af0e12367442b8d99110e1f7c3f087b90fe6426436288990726345c0eb81d10ea1106e44586bf115e367442b801f0a6a0f441e983d5016606ec719884708aa033c0838899112a09dc438841b1152392c1408f0c9c67229c384888701be07c47ba889518b701d4428488b9146229c3848d990a161f843f986c507ae0f541ccd06d0732223a35fc8a7110e174c38484fd1b320f0c42881ef0a223f543ef87e10fda1fcc44586bf116618ac18883051136316c264889e9b3f0afc5b54d9987aa0f5c3518d989b3b367c6ce8e3308aa22ba6cec8a703d61c2444383d507ae226428987df0fc21ee43a787f32132425c451906d111e)) (q (ReplayFast.packedGroup 6 0xed22b1c98d06a624722b0c03f0281141e2838b4d05ea2cba283c2fd061e2c82281c5070d361342248c68f201d119e34d836681f31f9439f80f887cb054c29b438987122b3c55582fd15690e2656c8b2f05f62bc2190c009156d0b661f183e100123e9a12dc709210902e63ac831308cd023601e8ffa81170454245846a803b022c04680b9041e080c00e800f04b603540da851f10be20ec449425b8116023405c82011ece40fc134883d05b1022e19081ff0116166c78f4155910a080c0ff825b07ca0acc6b28e0505fa37ea045c08b06c2005c0078388811707fc10181130922005c007808b04b215ec458889d186e05544524491802e003c1a2838888470c4c68741cb8ece1c7c70d831b03950f9610182011c6235d417e8e3a86430c84421432382260d82190c3210172005c007808b05b20c8c427820f040600842948201001e0f946c98d8105fe33340dc814087cb01d41f28e2f021e05040a281b5090e32441448bdf09563a121f2c07505fa0c4c7108cfb028205140da848719020a245ef8f791cb10c8e039884e85b3080c16c425b840606667368d8305fa395205cc1990642210c0cc80b904b63cf205cc8a503e202e42ed820f0a7214a40ff863f0da617e42bd8cbf16b609541a283e48333229405c81990bb6083c29c832304b614a431f86d30bf215ec0ff8b5b04aa0d1442181f107cb22c40aa820303fe227463f81130ca22222191c20303fe217c6b18cbf0d220cf419188888333066442f81990a5214c42d08d628713022c7b8419984b614a4298859d033103e60f880f886db13b4219425b802e07fc00786930d1e096a191c88503fe433216ccbb721ce2f9205cc3e50171072e8a785888273080c098812f9a1a33ec17e8ccc8173072c16c88430172229442a81f109fa221406f820f07260f0c41c8897111a175436386db114222d40bc90eb0e121a84097910e8173210c16c81cb114a21540f8888502720c8c05c8edd0e7e1f9487588b5111a1ab46364139827221b2191c8690d8e21fa097d16721b61f7c3ed90250b561fb4314812e827307c41078393110a02e43a98edc825f188468b8423027204bc2b08d1885b30b640e587d285b3072c10783690761072e16c88ab1086072c1078393110a225c45a83ad075e22344368263056a1de4277879321ee22820e5c885040607fc0e588a503e21c2444b8889022622742488892839722940f8820f0726221444b81cb111a0ea4363886d114220cc88787df0fca1ddc39f82b5051e42e20e5c8850baa1a8438481f109fa037c1e1820303fe080419288b10646217c10485631bce37ac1b681ca86471c240f8859b0a2607fc3f2873f1c1a20da16cc8ab041e0e4c44281ff0712210c79e889710da229428185d507520ebc0f8888d116a1a8c38488e711120c9416c88b10b36095c1a2884f02a20c8a473c8850786080c0ff811318862274458864f1f46239a79ec8850582217a78fcb5b04b119162a886449e2b01848cd4f0d815e16e413b4d979b7e0bfc6cb4eef81da00923edc17903d61f6a773c11508d93b96298856f0ada01940124ed98b2a229c762c6b303213afe35983870321293635586d88a4f17542934a3f947e27d450689ff14990a3649f8943129627fc4a740a181420a3275ec7b50bf13ae638385c321d12f8e0cb8bc721e51ed637c86ed0d3916368fa806e8b1716dc29d45158b1a14542c545718ae249da1fdc56500a20acc1fd87b50ee900460088be298cb00446324b0180222c02318c0110c61020600880808d6700443594eaf80224a823a1c0110e850626008818892fb00444be4ead802242c2755c011215d3aa600891fa9d4f004491546578022195a752c01120e13a66008929498e300446384e95802242da3d8c0110f613a4600890b29d1300448394e7d802248ba727c011219d36860088da09c9700448d14e43802244b271fc0111f8d38ce00890689c47004480e48278022209a707c0111fd1367e0088fd69b3b00447dd40dd80220372395c0110e5536660088f728c8f004432340258022009229dc0110a75331e6638f649adb00447cc85b70c6132ce14982951965331e1498295198d35ae7218d809ac707fc5ea82231f65345e10181ff0626358a426c34706a621320edc1d903b532fe29485310b450f460f583d0996f07ac7f8496d872625b25abc22516ad14260f78508966700ec59945638582158a645c551233931de0339124973b028c5ce4c75a36e083a5aac18716a905ee01d817a98d712a48b5483d907a2212420c841110921c6051887098bf07ac7724c5b8e12460239cc1ef0e7130362d98f60973b47649094883874a220a5c2c1e71c7d15ce2b9903891470d5c92046c9844614a40ff85310d92041c5ea85a30d361dee3de8d611b0608cc5db46c9973a1b2443646e78e12421a107cc0d041e2e12190c88510860b14455420f841e35b41ca886c841f080c100820f204222320ccc01703fe003c0cc425b8116096a0e5c77d0ef6072c19086e6873b044c2684389910a0af4421420f910a30341c48263041e08041ce8e3c87130e24446439d84023034107888504c6228c6bb438987120e72451c295050d0e2610182010712060c606827d0f650e7610788a31819083e45a8c0d04fa080c10083a7073a083c42a46a18d3e1a843518c6c9887080c0ff835b0679) (q (ReplayFast.packedGroup 6 0xa448e18cab05020a646bf810704fa30da655c2912386041c14891c304fa36f41428c371aed323611088971903060c87f43a7874e28e25a1c4c3080527564ea898e9597476c8e6484b8a420882148c1a104fa0a4413f82950526212c64080f11c7a2d24655921320c6028c29585230a6616dc13986851bee168c2ce8e070446094c22a8c1b009a3e0c2fb8f010fda2b2c2058f0709821002565c54f1636121c3218b43159532064258293052a09fc14881a104fa38f45a48cab2426418c051852b0a4616dc13986850b4616741298c1b105614ac7c185f71e021fb42058f07121f130420380092229212e14882951e2232b44258107183609f413f8e3d20c6148c8228f01081e00b42a1912701e2488c88485e308aa09645e3861f1e0d212e656829504fe0a4413e8e3d1e22418c0518523208a3c0413e882b081e473460d42479f0a087442a90fe848b0ca48be41a184fa06841238f0d048a36e44258dbd121e3e0c4bac4351b69243e123827d1096418c29182450342243c8228db4921f09140d0890f177a36ec12f8c8c921f243c083884ba386091648780f104fa091c0d0824510960a54640897522ba484c8318c1b0a56148c2db8d0f1a2e09547c18f010a9e1f4c22a8bc71e0e013c2058b1b060e121c5a18d3a9a2f09f483185b72426457447e927e9a1f091c13e897520c6148c0d082951902306c12f8f112212103c8228f00991b103c8844c81921e041c4ba490f84fa091c0d08c81121e097c12a8d0f2386028c1399063177a480c4158f830bee36d43f6840b191a36da687c295052632ac60d827d014609cc831920310563e0c2fb8f010fda102c7838c8d89821b7a640c27d048e30dc8e1827d048e25d461bc03d222925d60d0897490e70c2c6df45fd86ae457a123c1a110e617f40d0c29105020a640d08d7e835720ec11041a184fa0a64148829d15da484c83185b7048e09f414e80a304e6418c2db852b2426212c1488299190206840d58255186e010c6464c37853a09f461b80e700be0424648c85501b530de10780250442061c16d8a568357028c1399063041e00f404287b10356295a0d0c27d053a028c8e581a0835730dc7b641a184fa0a74051827320c614ac14c829115da212c1078255179206ac1f8816519ba434402181a114ae2b8461b8896835709f414e80a305320a4457681cf03a206ac646c30319b9320689c82cb05320a44576829d11fa31e6083825e848f0b24123871518db23f42fc490f84fa3cb2123c2471097212c4874065878e07cc06580c5020e040439580651d56078a61cc11d0049091e77a835724e509164878239045a09141238d67177a181c6dd490f9b4e0a5476a410f821e35aa485c3070616364a482c9051206242448589ff121d30de16d827100492f966c98f631d412f06183830b1ec92dfe090816096b70a344a44b4d85560df4158410f8626043a456c8ad1d19275e43391191cd5275615d89ec93a70b0c4fd49b98c260b9a00bc015002e004c2c78ed8851f0a3c4dc8cb90512391a4dcc28b054231e24d8c9d713a627544d889ff13712d161c3827a93e30b044f84b41878a229c3804b35861a0c3c6864b318fae0eea147cc631ba60a3c6bd418b8316061c0124b2f803606347cf84e8964307cc42a4b1d9c02365c6694aab955608ec11e8c3895e30ddc4144ae180be016c0f14add825218647244ad98bfe022a567c38103c52af62a5903c957312cc7a74ab7807e1e4a55ac0ab03c52aae6c98e9f04862fd2421c10910852a6e74e8e83081e10245f98e9b1d1926866468c87081e10245c38e9b1911267e2fb8700808f011c78a408d808e02322b8c0470ae1262e0238d6c916f011c45b4981808e49aa33ac0470ce918560238614900f011c403480b808e202a47ec0471f2123ae02388fc895f011c25748e7808e447a167c047059d22c60238fca914b011c8c248a1808e44ea44ec0471ed118260238608912f011c5e0488d808e4a4a43fc047232d21a602391ac8faf011c3eb41fd808e07f2309c0470c25215602390fc9087011c71f4123808e048a41ec0471f3906ae02381aa901b011c4064827808e209a41dc04720151a1602386849073011c7074837808e3e623f6c0471f851f4e0238f928f27011c7c64779808e3e22380c0470e01078e02381e284970d1412589d91c551d6e16088ea8eb3267c4c0898b13b62682377c04703423e32350c0471e2a1012303c05704a24142283c52d0a4a1682282c5650eb5140e3af871f14e912c60bc902489230d6c268438989460f7a023c0470a061bba0a3c24f0c0d011e2828491168a011c598830f15b9011e2828491168a0e2458e8add06262ae408e81b90a0e2cd42588047028d141e2828b410a0e141456e8389163a12445a28313157204742538f4e8d23006c13c450788762a6a1c4c38905ea141417c8af116fe2b721c4c5050a0e0bfc1c48b3116fe2d321c4c5070712141417f869116890e26283812d05ae0e22283c2d70a0a141c3508ab907132bac1c4475384762f7a36dc00921a9141e36d850715c11b6e55e85051fce2cc2314c4a7235d141628284910c521b6c578830515c206e47d546db892218a41848301169a1a860dc8fae89231bbc25284908d233fd434786ee8c5318a4578830b155518a61838309159d0d3e1a8834f14dd188615882ab04da) (ReplayFast.packedGroup 6 0x395612c825f1caa088206bc27d0012004c13b80d69e9f05847a0c4bf1c95381e0098e06953f2a7c0344f3d83c60cce19987009e4b3de412c8009035511c609884709e030dfc13a4ebd8c4a2972527ca39143f189451b45778aee287c8dd90a7050607cc22a80fd04fa315c71a8c0d0a5617e446586eb0e2a429c9344a1f850615dc0f980c5019603f40d286f11afa293c22a827d1082442450f8c271e9d293e12c825f0fea15cc8ac4a1f84fa21048848c271c3515de14180fd04fa15dc598807b0bae3af450f82770016004c7bc8175149e442275ec27d01fa0a0c598921321fe05d452091089c431c5475e41e183a60784086457781fa09f471083b1050609f407e8b310bae315c88d85769c4309f407e90ff0aee0ec2598c5f90e260eea2bbc28301fa09f412c825f0aee0cc41ad83bb032a1f5a2bbc2210f5a15dc5984d958012034c5704c7b8bd62272581c87106fa3c6244ecd7d113a0642141cc7b16060f1c1658f3d24460b2407e827d04b2097c1ad83290662065471082831e0236541d886ad0e021b4c7a084d29e0309f407e83b306fe3c92710c27d05922c0c12f835b032a096419883c705963cf407e8bc701d246ec6a983ba98f73cf4710922296070b2c79e9223059203f413e825904be081c8be8035050631ec7808b030d5a0ddc1b087111076088400986db15061a347084f0185963cf413e82c904b2488c8be828318f63c027b0c29324653d062558e109e7b0b247a0825904be488c79e80fd040e00d413e835b032a3d461988d529e7b09f479e4f4f9e2a29027a0c2cb059203f413e8259040e00d47a087f507660eec0c18d7c9e8309f491182c904b23cf68be8a411c363c5683180450a463de24f9c0fd07260afc78a91cf13ea432c4f94f25832a3c7e38b87009e3320ec44b4d7597f20d246ba4f1792aa3c5615f893e98d331a45234ed981fa0e4c92191ce9cab081c01a833106b606543804be197c20a549274d95a14e46ec0f983ad03c223aa6a9c6cf1aa535f6084810103c531ee58991d7237607cc71a852b112d31a615f89ee850731ec14982831afa39542068bb4971f19943804b8d9b66365417f8cd0949f3b64339cb8d171e103c339429b949e0a6c14a8c689dbb13ec27c849720d9216e42d8edd01253c1e92481e29e0b06a40f14f01877603f277dccaf0e013b7676c840d24de0a546314ed985260a6c42d921101253b5e388888c9dab3f942664e9b96764a32657c66709a131a66348c60971b32bc658840d1719395663182831af531ee63d827f1afa49845c1412b82560092723c6b10a75198e7f086630a75227e0e3889e84f314cc13c4c6998c610246344847908e134a53bc1ef14ed38fe25e84d09b2f23d4477819f11e528365068d9714b938f61bf8dfa9c7707bc45f44738c36048c2398160997700443da4b97997632d42058b9696bb1acc5ae4481824612026a9c6d50e01314690b8d52989b31246288435189938c60d981f49a9715c42024ba99752350c5d6840b1a952ea6718840f08122ea2718cba7081a34fa332c6650cc214ea665c4c503c60df441283b890cb219466545b58b6a1c02717cf951ca532ce65990e29c573db44334e2190b6024c2078cb324ae46e270dc7a3052a243a6d7cfe120211a36340868d0e0136ae6d48daf081236aa707c3770c353836034851f081e366a703c01b02c135f66be828318d1381626284d09c030d846fdc6870d321c026f5c3c511f9379e88182769b7f280c1a4891c9b7b116c2684db9a272480a15ec9e1057a237a6cbc351124d35fe2fb810102121c0406d86691b3221526bbca0f1aeb0afc4f04c9b98063b3c2058ed099332e2464c840b193535be87984d0985707543d888ea8de31bc437f85f8923324643b54c279b32467a487cf251e32309c2048c2a8c3f00bc2a0861e911f223c4878efa9adb475c8e44d6b8f6a44e26b3c7130bf201ec0ca8e230c5e1ed268cc8c106a20af44f04d17814a10c406d852b1fb232b256fc4f909f61acc78b491995be246244dc89b09e9343e1ab91ce95bf473c15f8ade995b081c01a81e30e56225a61bc7110db12b7e1a889e0843f087c755872b03c529d637986e90d390e9e1d3894894df06c40d381e2814304240504843881a187a050c04310860284570497582c2078a487cf05081e3052396ced70626348214cd10304f10a46170853a850b08f411d8c188503195c41c41a18076150c53a87fb0e661e7c5378137101d03f61428c370522068413e91c312ea0a0414c8d7f15da484c83180a304e616dc342890f08aa32b429585230b46094c5e480fd08162b7c6e940fd8a56148c2d18253179200bc0788df71ade0134111853315da01f4396871b0bee04243f68c811ba603f47dc831b096a19a2640d00319021a82487c97505320a4461b81a1238609f41408d7f20c614ac291921315da16dc34285a304a62f240518273050a20ac4878cad9f063722487c52b0816243c6e94adf880217dc26087ec921f17dc48787ec850b30dc14881a104fa470c1428281053235fc5768cac850b0a448e18c37034209f456f8dbd050a35dc656d21320c614ac29185b70d0a1672655c045222930de148827d238630dc4ba8281053235fc90990630a4641148dc92230bf21c4c83e49758522470c13e8dbd050a35dc83185231e1a36e48228974986f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c3dd84d10e1a48e43f187df11b220743c8866d11be0f1c3338ca10e02238c359826320ba23b2139c07b0bee09f40ca80fd10e245748a8870106ee192409983f122be01ec2bd87bb03de31fc1a28dbd0505067614982548267067409982c8833b0aec03d819d0bea315c099807b01fa09f46cb8359220637ac139435981fa09f46cb819d06b201ea15dc27d05760674099807b24fe315c13b8e35220646ea1acc1e111f90aee03d827d0266067415d87150bea21041ac910318ae09cc3418b4086b30aec38a813300f609f44208595033a03f40f086830ed50aee099807b08aa17dc13e819500f615ec07e839324e63bd426b91bf2212275491c870d0fc61f5440e8bd30cda20c41ac82bb1272260c1cd86670fae26221acd2390fc61f545e9883100f615ec386881d0cda03f41c9827d13be0edc1e2869f05770aec1ac8079127e440406081c51be51a7e4c190530cce1a7c3804865852a268a10fc1f3034a032c43f821e88ef11dc27c419d833a04cc1b3819d0d3601ea418c8db13251dae2c78b4110720eda2a7c49d0c35067613e80fd033a06d474d419d826603f43b581a503e649cc13e807b026602cc07e8f83102e153c831819d24fd153e5d7883d0a9d1dae13e90ff026649cc164884100f6153c8319151242614ac29185f719421a0c2d1454f896e2eba2a5c54b0a9e2a3c6f246798aa21b3445045778aa2182431f43b9814a114a15fcf83102d0af65af80690a3e487414acb5f00d2102c28f42938ade225a146c94b17ba253a13fc28d1be620c40bc8a1a840b32841dc413382660af415f807b01fa09f462b8d971e1a08148b2922319662dc41ed8295052631a4552827f0b321a0c34788fd08ae125c6618e0f1c9d09fe099820512321342102c0fd04fa04cc62b8d97057a01ec0f0809304fe1664911869b11fa09548178a83040a21ea13fd1d704fa315c78680fd1b2e01ec0ca8a811c6a46ec22b8f1708a6030426884bb09d215da099c107026506768ae867882670af403d819d0b261dac07e827d0d36095410380350cf22f8413f81650202115c4328043036a4994099467990e2484c47e41c19502418a0cec2bd0ed6473c03d857b01fa19e4885923909a21f8c40e866d1aee0f1c0af8d7d02e206940e08f16826719e40f780fd04fa48b4059839321fe3c5c06d80a50a1a1f843a7819d02662f0422986f51b592f0620384c918d12ebe5f0827f02ca219259dcd4d08162eba48cc2bd00f6094412990f31232219a35ac6b10d6a2c0215ec0fd057a06ec03d859b09a201ec2cd827d032a134c15e8b3b0f66165c2c880fd07620f142fb8455021204045e08ca10de6381475785bb1afa063c7ed4ca1878a1c043f68e46978321c40518ccb0e012bfe2dd8eae958b1bcc6ca42bd80f60af42fb827d0b3606540f080fd18ae365c38084d10cce0d84715487b9966102c7b08cb308162b1414a8cb88fa33b84607840b1dd10af603d829b8b360944129886701af13448798f6c80f709f403d8f2d1c7209f406b807b2206315c13b8523054644248a1829a81a702cc8ed80d3213e205a03dc27d00f6035c56582bc81a700f406991db0fa246ca15ec07b10f6035c13e8c5708e644e403d87bb22be035c03380fd04fa476c1f884d104ee09cc093852b06ee248c12681130579248e12b845b15fd11ce8ed8a8280f7035c083827d18ae080406b887b0de2042c61580fd1b2e01ec268810303c6057c0ca8e0101ae21ec081810b0de209f462b82011856078c0af8e2b00f7035c0838ca112461a1c349835b10f61c5406b808501fa09f462b82011b2e1bc489c810b0206203403d8c0d19862a0c7118bc1218a006c23984f51c9611e40b04ca192461a1c349835b10f61c5406b808501fa09f41d983bb03e62f040838c5697831fb41e282011b2e09dc1bb8e350e02006c42a807b1e9d248e43d827d1172359c13e887b1172035c042871504ae395433f80fd07660eec3d887ed03e6041c62b8207006a365c71a8f19107621540af891f8c621332455c915124624444ff891e910b015c0d5487b84fa480c687867910f60afc3b580d7010e346403380fd04fa042c081886704ae315c5898c2b03c6052c442865d042a057c39584cd18aa45141d98e2f04e218c45e048859aea1daa43dcd0f06b6035c1a2876b00ce328452d90e1141e054443d910c857f221415f88aa9cab40cc34e865d044138e608380d68cf319e452d4e1b818a3ab2650c0d700ce0afc4fa8ca113c1343e13e92031c3634643b58d0f13ad386e26880d704fa346462b820106c20f1c0af810b020630ac0f14d978b6e3c026cac5bb0cc9346606b8107059532ae39583608fa31f4441e4a418f6236640f149f38d6e496a42dc15f03c515de4f98ed884ff15dc71c827f1b6115de14a926685070fc468c915e81af0a0c2bb80d70bfb1c4c209d07b0bf10b1e2fe83f081af0a0c2bb84130e2a17e42eb8cab058e216c52080d702e9216e2bb82c704fa484c541885b002605d2655c2830e2a17e42eb86f50aee0074632827d04b239548178013105609dc52044138aee03f41c9827d1e5a20ac12f83451956104c04983f100ea365a655c57704fa0a0c0ca8f2d04b2097c41585f90dd203f452082452369104e13e80fd04b215dc14186f101b206bc6ca81a520c632ac88a852b1c36104c11087f503c5) (ReplayFast.packedGroup 6 0x83c00886d885972264268427599423b12123cd990e560e6a10fc83d096d06862db8274826b0f1c29d86650c262b1a049c09308aa068438a813505960c8c32c85f90bb204040848107078e01ec13e8405050e2a2433688ad081a26345ea8c7703fe091c7458f850762004c10f43238596068438a827d0646028c54185f88597068409a865d078e1154049807b04fa17d42c786691ece041c0848f83050e1a7c33d80c5019606941658d7d0e561b24431413583421c543358455012601ec13e85e301e219640838109074e1bc42fc85d924262fc42028a89050e2f5433688ad16ea10344c289a30a2a1fdc3fd871b0e664534000807d02a60d2409a8f48874f024c32c827d0212041c0d0845500f63e0c2c78669050e0e9c33d82cb0d3640b4163476b9cc2360c14f8e6a8d3f165438a87b30ed519a613e81a10cb217d4334466d8cda05d233dd0030cdb489c35046698d061c54100915d168223f42db9176876f0edc65246599ece0c8e32c86690402068438a827d053a429c2fc85d7181a2a0c66190c503e6002c19183ba8cd3068413e829d1b2e15342fa88fc808f011c5a181e28cb3153414e81a10e2a024c13e8d9722062a0c636454d80f62a5458b82a115a9135e1b38d6e876f10e477e435f949a13ea19cc333078e365c1be8f3c86670f1c13a88eb0b6e0cca14cc3c702be2b3c22d4273881e2fca131ce7517d2103c73741a183420a6422a8093067106862a6829904e6024c03d827d0bc603c40d0835f06ce09f40d080a304020404084809300f6178c07883b70496098c26b86590cd24704065872b10a919a68988a830fad196613e915084c7028c10086f12262098c1be8d7d0e562a0c0658b3084c7098c8bb435f86be28441dbcd831cd62f9c7328e69223a15241db454d85321154049854d06730ce41d3807b050e13441b3815f08b62f8c30fc3791af91536049927f04fa418a202c07b1c49068605182010202042422a81a104ee002429584048a6b361473a8be90486135a165c07b115a22a4165840b17b50e9e03d8af9162e0a2c56a439b8ad619a219cca1106ca0b1a14cc273012609f40f091d7214e0a747b38201053214ac29185330b6649fc3a18b3122621c4c43f83b3043a0ddc1a1835f1422275a14cc09309a209f47b3829d06ce09d44eb837708b63db2139c10b0206041c049829d1ece09cc1e2837d03c60d9c19c89d684e7041c7b3829d012609f414c91310de209ca19cd24914210a6693f82988343028c8a88c271921024e0d0859b012506861d38092814333fc1898e7881270ce412c8207006a0e6c04980f10bc6088c03d827d08aa0a1c0808bc70142135c78a807b17da06846c78bb71b12187c6c341a180f62fb414f8e8317e63a7474681a11a15135e6c28e7517d239c42a183b7805a210a1d3c27d012601ec1438f0d08aa0e6c83185b70a66484c8a880a322ba164419c81091f0617dc64087ed076e135c65785f7041e09f46bf800d01960e9c36c82e714ae063c89f44d780f622a414f83f1976e36242058d86876f39dc73984351cdd0e6e049829c86b30e841d189588673024c083829d80f60a746c28c85054239da164c9171262244c4ff8934812709f404983390e2a166c083924b04be0964084835b05910ce6049859b04fa3d9c89c85d91506004c19c825f250a096219cc0930b3644e47b382010b6609f466190c51506002c19184550026006c7c5924b0216303419c835b0776058426484f3097e1fc219cd1390bb2166c6b58923123d0c8e2ec871500220eb43da9195164e1d0c7258da10cf50b2610380350356489c78c429b93b629a2102c32b0cb1024e164809304b211545e3829b021209f426882051c2e081c01a81ff018a06940658d991af9081638985f911321eb491385728127024c14d827d040a1342165c07b140d08160848101040a0d841dd83b302be2152102c5f70bea093c1b083c702be199c0898d7d0fae461a049c2c904aa3dc42c885970536024c13e8455020204242fa85f709a20b2c10280c5034a032c65642cb840e00d43808eaf0cce16ec0d580091a2d0b26083829a858f01ec29a42bb9c8646ea14dc0931ecd0a0e01c8ccc81ff1fd41b04093812644c437880ff04fa1154268836102be09cc1bb8113178e49a2139c27504c720341d9409381fe09f4127809322a20ddc0cac32309a104162a4854c812703fc129827d1b2e07842fa809281ff03fc63c80ff0de209f4100825f13ae040c0858c2b03c613440af8f6c81ff09f46cb80ff13ae3db41e385f50bee3bea07fc27d01fe16442cb82550bee065207fc087040245740519151020a03fc52084d0832b2c4c100921322a20df465081091afa0ce458141338d3627a207ec177204901ee13e807b02663cb203dc07b02660b2a069c59b06c1024e4cf84d10cce0d8203dc0d300f60a6c069807b0b36165c2c882630126134407e827d18ae134c2768261032a04cc00e807b0af60e4c415915f07e21eec03a870d247217dc47687e30fbe20743c8866d20ba237c47186671941098e03d859b09a2034c07e827d18ae098c12783b106c20ddc089426381a601ec2cd8133058e219a069c26304fa03f403d813322ca034a102c5970b221bcc754820484c701ec2fb81330b3620ac2cb859107e209cc5f0807502660fc48af827d032a007403d857b01fa)) (q (ReplayFast.packedGroup 6 0x7cc5ad4405a3ae3d52007c34500ce003c42788b5242a2222007c34506ba042c0818455010e02140338715000e44e437882ab0d26003c26490c3164e1d0c202847b04d60b8c7a0841e8d931b245c8843517291b2621d843718611a7e055827a8cc737cc49c46538cf60f445ad45c982622ea2255ce4509f1119600390a7083e0aaa20ec1230c29064e50a82aa8187427464740658e121194289400f8cf619b4384920923ca2822003c00f0326001c38980650d92030c1e385f5195e4a1c088cea90e01030e0c986c900ca024c20e400f8326001c3898065001e1b2489885f9233205d4165400f8326001c049800f00ca12ac38980c3040e45f401a924b110a044227ec59b11721c4c378913118ca35ac4068010895725a41f7c90907de273a242cbc70ada43cc20040078126064c4e38455000e241c0f789cb135e26fc61092390fbe33dc3dc83eb212e20543ab43c38c0e43cc955400783260194007809301e2482c48384550786001a20ec3c3120d0fbe4e8849313690f0e4e389b30926272a0c9c1930b361b220c9c193040e00d40ff871500ca1b2422a8bc7227231946b585d70c621334197845b02be3f945f18a59031e097c199c10b0206078a197c7ad00ae097a0c9c00f0126030c2cd89668187019412b86c880cb030c0c9871300ca1b24127824d08aa2f1c049848506c20cbc19989bc877f198c380419380ca1b24127824d08aa2f1c1a280930186064c1978329137a271c4218393066612140368f591b450cce43d8bec8327030c1b04111a26217e424291d50fd22fb2061c0650d92093c1268455178e081c01a81ff01261c541ad89bd2496319489c84850356175c5f68009002a0f8c4158f250a4a12ac7248e1081371c5463240658136030c2cd811100ca083c754817d96ca4052032c09b068a030c088859b06c217d41e387130af6024c4e5886d1d521c0432480650f7e31fc4e34065813617d422a83c702221c4c061859104a607cc1d6869f066601948dd85f5078e1c4c2cb8ea90e022b1427783188223030c04d859b0b2e16442bd8345012617dc2fa89cb120e271c0f788430726083c63f86491942368a087c12d021d030e233809b8dba0964364407184b20d72036d0bf1399001e4b0885910ba23fc4b1897912e625ac4b483c302a21c2427e81ef1ca6038c2ea89ff241214dc3ef87e112de33dc03680710f721c943db840b07de426484b8171022225c420c809b083a001c38c87210e6e030c0c9817720ce1adc4b240c382fa030c1df843f0ca617243a646dd82160d1404986dd02061b241ad8907138e0f1c033809313961c3488090a30296078c4368e91241d1b7636e8360852f0a5c17146dd820e11543648087068a024c4de87450bae176404e86dd10da00448ca8a9b134226cc48389c70876327c6c3878b86263a1236ec093068a019c3648103020e11543c590c3099224144db86dc8f17024c04e89bd010e2a6c4d086930f1646241dd843b1a0239bc1888e848f171bd463a86ff010e021403383451d561fc23a2d1390d911b764d889052412271a364c00f0126259a23cc2391b062eec1178d64869b1e8c5d4830d111d08e63de8b57047608e45e743279d4e23f2125c37b05c908fe004878d15c1089e570821c840b0314065802480432f1c165400f840a11545e3800f05960082102c223001e135c010400f840a17d4010865d078e089c40682050b1e16541118ed70502083c42086cd001d089e01082050bea089c38a82230b1e19742ca81ff19420f1c82880150495089e19387150446008410284550b2a163c2fa888d0f2e1974049834d041e1acc34d834121e6429c8cf9045047e089c4ef868f137a11e411c91c688f3326c35e8a4a869b1c542fa888d04460ecc1dd88a710821b22193c021040a1c54111858f0cba16542fa8fb319423dac1e3824b8d36229456342278eae089a102c0210cba1c541e382230126092c40685f9090a492c2ec832706461ed44de8831040a2fd45ea8bb706524a42102c10b020637bc6f3834d07621e3c43b81d504090d361e384f10352216c266424b80421c5411180930bc603c422a834d0bf2121492585d70bb231d41258bd5223a2f1c10e8329065e11e400480e710560f8c26e84ab12da14d226ec3bb16420eca23ccbed13790d3601087150126042c08184850e2a088c1a68def0bf10d3611191030e2a17e49258a83003e0d3467589cd074a368c87d893c869b0eec1d991b506562152193cd630021082634987152186133459384f50e8611e4725413989ba13ca010c2230126241c4d989bd138e0d340a888311f5a420c3a286dd0f160c9c10489ae801f0084049800f10921b2442981410271232e7bc81e4915b182432143ed9d4e1a3c80a416d82a605b41f6874491573b4c6d38243180522a63798afe9143301c1dd487b89a2199c3f444cb8cce132a438d2b31279219e27084f290c7081c10d883b806a20ea421c9cb033e2732418d21b120d20ae318916a8ff707bc48347f183c6052c3f889c70e1227323f8c9c72106241a3ddc3c70e5600940f1812506851ece70381e28d3f232c35081a5021919ee51c8a43142629444ff89fa8cdb22ac48e4669907a25d232fc24b223919661a98355125512de32f8ca0880b31c401281231c95089e6c58df5044e399a1d3c3c503c50e6e40c8bea8647) (q (ReplayFast.packedGroup 6 0x14a42fa81e1107114a6023817d04fe1a3c003873b22ca0aac579847596e20b2618486c284ff1c4c00785f90bae17645f88cbb003e217a0bec2c902fa14a493f8cbf008e09fc8008007019a031c06780b3001e134c0808475209e1cec275847914da45cc1c989971272266c86589948a5305f4800800f000e011c13f82c908f21a0c067871310be3a9c81a82bf0bea1c02164c10704ff05f413f82c924fe429c003903f09a214a42a989e31d5e1fa2193c3ab04f50b2613f817d0bea07840038047207e0c9a13fc55902fb011c389800f0bf21bc4898924b0bae17645f8827f020e0a5c164885f0212001c06680c7019e05f426984d1075636649348175002a13ac44e42c990be32ea13fc0470e26001c2fc85d90bae492c898800f207e32ec13f90a702fa0eac9348175002645e4155427f801e011c38980070bf2175c2ec903f197644c4378810b05620eac1d790f10591011e023827f14210a461078291071d11d62b5856d09a613446cc84c708ea3b92023c539008e09fc2bd89971202266c4c18651194514e602390010a72003c08384788acf04940f1427f8a72011c0038f83019a031c06780b308aa19ec2b385f50212040439286530b1e1c543418595041e32848c5827f132e1efc81688fd133a00d410682d114fe2c7c384840b063a25ec67b89868ca7011c392865284ff1bdc350885f0dee265c816871519421acc39b827e8e4b14e402385f50ace19ec38a8455000e16542c780cf04661a0c39288fc8e6f13246cc841d098d1c963cb884d0f1d08ce01a8233045a29e2350c58f0e2a4ac480186a10cb6005c0ed4721806a2c2c1178a7c8cf7159c38a8455008e400429c80070b2a163c067800f08f219ec10782a91f1617d4341878e8cf7011c329c5950b1e001c29c80cf0bea1a0c42f871519420ed22b3c1070a73011c003853903c217dc2b386530aa63de415882ab0b46002c50a88688ca7159c50885288acf001c15880470a7217d40f085f7000e40fc3418b4111fa0ed4890819381ca064a29cc0070562159c29c8a108c7f2c5c21d8a948a731c5422a80470b2a163c8b28007207e0aac7c585f50d061e3c29c81b91009159e0238559a2ca14a229cc70122062852294c00f01c7001c1558fcd03c9011e2b38455008e038c00380cd018e033c3a2917282ab061c6be404781c6159c0838007019a031c06780b3078a003c1c9845522620424080865f0ab2284402386530a5214e431f81548ca70e4c508810102120f143c984d309a23664263867b0fd23ef424d88648ab3159c07181070202001c15281090e2a17e42ac8bf10bb244c400787ed0d3a197c22a8393019e02cc1e2804710be18c471991e302ba13322b3c00701c6115415882ab1f160ea476e40e3801e038c3298566808f011c39281710cc5194e083865301c6003c2b3c65f0acd194e00780e3000e115450882ab1f16159c00f900d0a42450c0f245679336260c4c4832513390b7e602843b181d0b268818f6b011e134441e90c90ace064214bd23517ad038e00387150bf2175c07180cf1735038e38a85f9000e0ac415583b522f207cc8818464801f001c390800f07561cec356869302f9003e8aa80070e420d7414b8107019a115400780e306c10a6e4a983971439038e38985f90bb244c4378880d24961a4c8ca82590aae038c4134297800e1c848aa82df000e1c841ae87130bf20a5c32940e38d260c8c1d790350e6e132427590a905921e3414d85c901c50a6e4fe829b14cd0a5e39080070e2617e481f810b02060d841558693052e107a2eac5f508aa4ac4260899e81c725144ad80e3128217544af4721a2aa1d5c1ae8721020204240838455000e033406380cf001e0aa41b08259178e492c37887150d2644e478c918922f20e043dece1114651d5e390835d000e033c1b09139076a3f4476e4725a2fa2f544cb47218e4a11540038721076a0aac3a2cf8b1db91c86003872106ba07cc1d4836108ca44e2390c35d04a6115400382ab1f16040c08586f1207e003c1b086932272175c3a281e3052e1c843ab4297852e45e470384c9097e430c2ab8e4a88f70b8c23d82e48f1f2b7c27281da8f1b28945138a0113ce27fc5144757947e28ca164c2c9125d038e4a080e312b51d163d8869e8bab17543e04209949a13d2069c6b30c35003e1ae80d306ba001c0078209020e0334067871308aa44c492586f10bf20404084880d0bb20d84191869307560a5c12c919503fe2c9c29d8da10e6d0826003800f06ba0d8489c859b0d261cec10486528e6f133427a847b10f1194e1558259071b45e400987ac8413001c007835d06c244e437a8693202a0ebc39d859b207e021c081810b232a0a5c5938da104110afe05982bf0de10a4613682910719003e1ae800f000e031c067865306c244e47e89139000e0aa476e917889cb139427c47258562001a390c087078a299452046dd9ffe2c9233dc0b31afa05c46f98959033e255a329c65306c119b62688007019a031c067845522621bc412c810903fe2f1c6cc84c70ace31ea329c35d001e001c08380cd019e02cc1c9859b22721a4c22a83b504b2040408491890ae645f40b883790ca613246f99081110e2522007c35d01a6003a202c0870c8e366409184c6801f0d84007835d068a44e433684c9080a07cc27d466d88aa19ec3368883080a) (ReplayFast.packedGroup 6 0x8cc390424b8c2e092a2c5c03b2245156603d8b328a6b136c24f85230866006c292848288cb081c41d44558e161faa148c00708ad0a161e38806830f33f46c183131cd9027603d809c82670c341878d2e81c7361c74182a1190d011e03d8ccd1a160a846204021830e0a4200bce851b0e0c4c680400f91ca0b044f5400781c61c54003804708aa003c32e83c7101a005c0108133249617e42ec8323158e0eac1d7828508ca03340638101021214d40ff8f85178e08746568015113a13ac26f8ed48a6b0d0c5ea885f0e551196003800f0042005c071865d008e0f1c40687150266492c2fc85d906460eac14283af0f7e0e4c22a903f214e00441a18bc7043a40d40048013232a3ff4232850d0fc21b0c3a785350ce62ea448782ff006114d64a48a17123a0a360bb90ec850b48ec878808e808f04cc00780e3002e1c5401080070bc6115492585f90bb2175c14281d503ba056c0ab828d214e44845ce80471c650a360ea8107011e440c80d90f11ffa0ea425542858cba2b1c1e380f106862f1c6f78e8b0026016c89086db0a6a35f434981710ab225b4142828d132d15660b883930f7a0a36059828d1be613244a49081052914d67fe91d7095504ce071800f0cba005c0038133019a031c34d81288267003c09980e30e2a17d44468021000e429c88182ab142a0ac2099c0e3001e005c09942858a6a0a145de82491b750a366f9828d129104a619f92870e55038e00b8021001e0d9c6de404797b2083a00bc129008e1c5400783c70cba001c0678101018e080c066872b0212078c0928e33002e17e408380b30042038c092817122f22e8415487b507260ca45ea8663132d005e38a85f5002e1c02232c953124e1724519417d923a04c44a44129808e1c5409485f90bae001c007924b02fa11541018c6500420f1c15582b1065e11942428af315e207cc005801300362cbc0a08d4b043a2e845ea91950eb21e8c5d483130d8504a600780470cba1c5410183c7025105f60238715001e197401083c7000e05f42fc85d722061216155832f04f505f638a82030253319400385f50b2a1c04309853b0b6e0aaa071c37907020aa2023c455001e1564023810701c6001c0638203019a1cac1e3848502fa0cdc6be85f50bee04a2071c00f0042011c89880070ab2031c10180cd0e560f1c6be858b01c60aa22c5c12507022c8c34f40e38ab2011c00380cd001e031c101872b078e35f41bc80e28ab3003c003804701c60cbe1558377056104a67798700808f0d9c010c455001e011c1ad81290042093c1ce4021801e011c1ad81290042001c06680c7065e083c39591310686084c5e3833b867638ca29cc619251620a2094c00f008e001c01080cd019e0d6c7ae8107018e0cbc107872b078e134429c85910b2e0aa40948fe5200600546be8ebf0ba904a625d8129211638ca29cc00f008e0d6c0108f5d020e0962197c0470042001c08382a5001e0d6c268832f022607fc109824f1c66492c5aa866c865f003c010804706b613443338107078e080c7ae82590b2e0cbc389880d1d5217d41df432f8042001c023800f06b613440af80cf078e187c1da4021801e011c1ad83c7000e40fc19791310042093404280870216040c15587bb01563c1a010c32f001e011c1ad9169004114a675e8a5e895f10ec6a344718f7e249c52f895314a611c452e4021801e011c1ad832f22621154853802106850cee26885eb1fc90cbe003903f001e011c1ad83c70b22165c12785f5055617dc1ce832d0c26162c38040e397c61342023c047020e038a13ad2871d49038e023800f04ea166c0714275800e03340638f710e560f1c12e91311afa084c19f81251c6505f600380cd018e1cac1e3908b067638cc0928d7c81c73dc40078007008e134422d90f3042638cc16d845517c5011e0078007207e011c042808702fa166c38a913918ca35ac2eb863101c613320bec047010e021400784d101c7001c81f845b0556115474a8be2808f011c2cd825e81270d5c5244047801e115426890f30cce0854003903f17c6097c2fa85970bee3282007c00f008e05f4071800704ea0cbc7b68255040e00d43898455178e134429480cd019e3dc435d82230126178c08481010f26097c75485970bea0efc2d484af24321f442a485cd10061d940bd91291a4514a67c1825e865f09d400780471ee2001c071871308aa05f40f090a71eda0cbc2cb8ea904aa06ac15580091f16232a257ca33123a28dc2498a02865f1c4c2fc913104ba40bc9344275820e0cba071c17d1eda05f402380e309a2001c29480c7019a003c29c8f711b323e0c06785970b22095453584550bee17d46be8bc7116214ec110801504ea0a9413684af1fe63a8a13ac5910b2e3dc42fa8255178e3e0c53584d11b3217dc458853b22e609d47ed818f076909d645482750b7514e60838529808e038c1978455214e07848eb800f1ee2165c2c8800704aa0aac7c5822110fe2b7a197c0e302fa003c00382ab08aa45947c5836a84ff2bcc5fd40e3808e003c63c8047001e097c0be8f6d001e011c04280e32286212c12b417d801e011c2cd913902fa0cbc12e417d808e003c2cd88b90e2a3194042822104ad011e0be8a1102fa011c426885e808f011c13f80070a5216542c780cf0d0640d415f85f5107114a6023827f0d0616542c78007207e)))) (q (q (ReplayFast.packedGroup 6 0x5761198b0b14fa003c3c688c881db05740764297897642a206bc0d7052d027e04f83b8852f001c1f7825d052e124c00788c91202266c03a82df07fd1eee0db906089272e4c4c643ef87de124c003847904aa23244c689010f7601d442c4493800e02cc23c8255131a2324480899b07ff41ac4cb40ed81da0ffa1f7c0071006124c1f7485985be3262427c075120d124e401807b1f510fbe427845909a243cc1f7849303ca3ea42238c9901e60b7a249c8bd11ae235424988ce90a710d4604484f9006001c134884c90070954003927f09a211e4879880320c60b1a426c2df17110d464a188fb06a2255a425cedf11163012412c4ed022d200e1348976896f001c00e8af3096e40423decb111b5d07ae0f881eb11751eee0f29171055518ce319863b0a75003e007898c8f1b01d4480477b889603ba3b8c9f309f11dae0048406868f0d1c92a4769a2c23d5a305c4b30c1620da35cc5b70d711d5e232822686832f1c1a04745a182114a322c2010c891cde00384588c2f21041d845619ea6158430b8e788c8b262c322472d81da414211cc77b08f208e48e3457590d214ea1a0d0f30802467c2ba83408323004c0c88ae08e4b2b1c800472188822dca2f6c5c71cd5106e20d85ec8d132b848284669a0a2005459146458d1219f441c86090c89182e30586cb0c89194e1798d808c3f1cb46d34617861236122bfc08f05d1159e03d876a8ac33d4c7304539894a13ea27fc1e302461d5a26bca39074a2522256ca370afe28d21bcc32b06f2078a24ec96d16390f6e0d98f04803f007c0838090874f1b3443442a78cba1eea0d7c0071c2906960d781a503c50a6637c8ac484ff148481d418590063332090c9011a0e24a208fc025011f04842b3401f8c2e0e9c00f803f0122040c085811f22063dac047856100aa385442a861e823f007c01f827f023e02440858103003e00fc7b58cf5011e158402a8855030a1dfc25691410666068c87a4185874e0a8c00f803f011e0154048810302163dac2b088550c2e3854881835d078e0ccc0d181850e420a9a08fc01f007e047c13fcf6b0289047e00f8f6b0ac20244081810b007e023c02a885519ea0d9c256849d09a2135c86490df0df63a8c0d18332803f007c86184a3003f047c04883a70546185c2668f6b09a6007c1ac868f0a0e09fc17387251c5201a61ed806884ff09fc22d401f823e134c2668091074e0a8c30b82990d2614e43928e29227a007c480878d026e13fa14cc11f099a0e9c30b8e290c2e0e9c08f872501220a8c443827f06ba44f47de801f24aa2d1a13fc3c702be21347f2411f894a09fc14c83a7023e024430b84c91c2a3dac881810b0206187c1e28b4d0cd1187e3a2905884ff3dac08f8617074e0a8c70a8e29110e0cbc171411f894a185c1d382990c3e440c08f87450c0e0cf42428e14823f185c1d382990c3e132432e806718aa1a74381811f0ed20d04480814b19c6420c7178303061626644ce85c318b5047e30b83a701220a6430f845702060a8c3da84530cba440c2648c550e6e002408f84ed1c2a38a413f832f110d187e7b5910305321a6c3498091074e185c1ae83c705463854714888706560ccc1588379035220941bc87708c33187c3de4299874e0a8c048836709a2212c14c86590c2e16944278dab0c3244f43b4890109fe0c340988653075e0b0a27fc4ff1a5518661b386170b4a0e9c15186590122212c268829900ce44f46718769228a24048f289828533042c08183c708b6057c7f282990c320ccc89982a6909f185c71483a685330a640cb484b8c2e38541d3478d86a629ea345cc4d18a210e421d8d40874f440c1d3442d8b6a10b21d3c3a71ed618a21d3d1dd10960e9c30b86930d1e1a2c33f80c31f521e3422b86af0ac6112455687008a730f1c0af90f308b60ccc29c90d71fc91816302853317f9213629c83329097212c1ae880690970e9c30b80910206213440384570d32030c224884a909b1e34061484ba20a1abc44648059a062014747417f878e1cac86981e302fe13e21d3c84b09a504960928121074e0b92425c4a310960d8c32c8fa8900f201c0c3484b81861e3416548498b6a10ca421cd01188210ec685483d861a20f2420cf6706ee0a7241ec2fb1cad030e0618894868f0d4c1a3891490771c4434e45b58b6216d2418c3f71ac119b613e866c82d704c40b5482b89b61bf2413c6931fe5201e4858ccd06123432402c3131b11200e1888d92882b07cc20a412f825e363a32cc65912020d5c4cd40a1814236123f8c63510711fb619782e88fd70cbc5d0412f9a120c4c74f410f821e04ba3e8c94b212e24fa3e0ca9908762cfa30fc5830c3e29823dec61f13311e5e40a83648f1b111c8c891c48eb30f1c5c740c3818610d43ac42c3858625523acc439190d1d5e26f848285d70e047ee82ea8e8b14ac29185a08e6f440c67a82748e4b23c44c8472188ae045c8bc84528d43060c34f467b88ae114c339c117255a2bca30dc6f90dea186c727466d9e1a3d9a331c7171f7d08ae1158e808ca73b4476984091d9d187e2c0857d13350b0e49c82c3127d08ae6f8822b1b0d022600680888c2f001c04845f38e2a2d02144ccc717c900ce14480328bd7083c4be45d580f617ca2e4c07b1eed0d66129846680db0d64036428780f60a1a16ac07b05a90b4e03d82d28467) (ReplayFast.packedGroup 6 0xcea3acc3b121fe0eec35681aa8c33033c1da82a509f21dc40c790ab1af9092e125829d0562475c8e4851f11da1a641a684a306bd147e12c8f5d09390b4e2f382d28497096428f8f5d06522b74125861911ae23b44208759214e225c4de84a317d9225e3438c728eb302746fd461984b23d7430c832f076a4a647e087111296184a28fc75911da3d3428f810e8eb31d6444b82588a3f03c403d851e912f25dc397c07b0e5e02e66cd85e701711d663ac8897044623b445d451f8a3e366c5af90b5150e47f245dc4a3090e03c445e4897912e128c3ac466395e6045c1d58662912f096430c82ab23ae225c00c810e912f155c1b08331042a07fc45d9171112d22ee003845707aa205408b48979aa62b7a3acc6190eb2225c45d9225129522ee44b88ed055638f40038af307aa115a44bc6190eb20aac8538259000e0d8419888970b663e043f4489784b20d8419886190556001c4dc83ab06fe3c7a30cc2ab214e475c12c800703e646ec1d7841501ca064c20f86190a56225c45d83311e3d1d6612c875906b60e4c1a2917d136e45fc5d447598556096400387590bc200644e7c44901851d6612c836106620aac4dc855703fe0eac136837f0eb126e66a983b48f0b1e1416a498580f624f2489c0c7021204041b0817f12250e561ca8984922738cc003891308ad120625f848085bf184c16f8700851f0a3c6804759800e37ec1b087170eb11c761e5804f0e3926de0038a3302fa24744a491171469236e00c80c28ccb07cc4bd42998cca0a62397c00713910d7e1af84f48b13401c2c44619882a4162256c4ad0c322632364c37712c116de36183b706221a2a2b8c571080d16be36485ae89cf1cbc46d40ad8d321a1c2298dfb015a139a0edc0ab03b616dc5a249b59e5230ec2058f36936315f433b49ab961a116a0cec19d04bd268e00385a493431b4436581da817302e47668de505f635722a5c54b1fc5267e0ff8063004920664e5910b1031139e273884893171aac219427981560e0413c857e869b0d344de45e59d921ea4649437586ea2522147cd09081e2e7a0e0c1c104b109962f2826508160a3a4c3c6dd076d26164dd839712790ede1db89aa93073c446ac83111e8d21768f6885d0f5310e43d4497d8d7a243a4bdc00712f512b611184ac92f73e9408644ad8c3212b2478ce33214d0bae0f1808f05d521c643881ed11dd09be137826d027a0ed22a6c54d11d521c64ba8926903321c44e3439b873620645df822517a11cbe478872e915f22bc6c385431d0125e603d89ca85eb0bd467d495f973e257c5fa49779eba043a443c3b3110d25d60f88e3a907b33fc41e8d84925f24bc4dc497380f6270246ec1a30281227e7428e5905fa361a3b8c771076907a644f81e88f670b044fc475b88ca0882010c01b004209ea095ceab025511de3ad88dc814f09ec34f80a70f65034e27c847701a525c627c818915bd251611e824917311bbe16d894481c701ec07141d983b21bba442c23115910bae05582ea827f04fc6d145318b722212259c4b3147910560678414813714c404d496f840630e24b6c3c5191922a637c88a887db083c1f646798da619e24b5c1ff19591bbe0e686ee86471c44191496586023bdc75141eb83d6144a1cac3a1072a251a09fc3950746288a09ec13f027a0092439c9530742271a330cb53139107ae0f781ea8c3f14b43308ac68603187c180896510e6334a4b2c3050606337a30fc61f026704cc6d9831119a10efe37583be8b3f197c2cf823886030c1c18083091a79258e173802105c9258604782e292bf0c4c5db495b9c320ed24a5c35b0f5a09624a2cf5b00492506724852d1c3d24d620f84529263003493c437b865a0dec380492f878a0b8a473c8e70379248e26184d0923f3a3c93a8bf492333b7436e4155878a055248bc25906cd244e07684d09217480447a49099b2637e41148bf4920b040488248ff97aa0ca42854655985203cc65a450b8caa043a07cc0f90a1523c6124823d177d0aee8eb82bb239123b612c835b22f9236e6c38e8104862faa46bc3291509235617b883d1b01233e946811ba4a2046408d8d7c91970cc41b048bd953e0af2444cb4b111122ee12c835b112d0aee09e813f057522d62078bca91630cac196838503b6078a36ec6dd2125086686b821917e2016c229489d81d63bba23cc4e308f122560058af4911707b4549438583c60e142bf48898e560d0a443c2e509391bee05d80f687ef35c41fb8dd4877f1bcc37c86fb077d049609282e6910b02bc1c1827a90f3494c4fc487787b613ea33ac1b1034e19d2432cc2d1e6a3c6c2068f2689d31acc2744861935e41bc4df485d997a10d46584665884e19921d3c3a7209d216e6f8806f1cf521662058c4a90af037436c484b80f626f2201c0a71569047608e88a488031004201852b16c1200e425885710c11b3603d890682bb2bcc15640d782ba035c35cc7150927001c20944798896078a1ffc6cd116d0fbe003801d0bae176465d43b987fa133216fc3830d71057606b815d078e0cf43bf865d02ae17d4119c715000e00742f988a482bb035c2cd800704660d1c0ae42338bea035c2cd8683068e08cc34785950b1e001c00e88fd1072092c23c88c9131a240403a8c1117ee265c4ce82ff0e12428a119c0d70d1e1c54003801d0d0617d42f989811d45)) (q (ReplayFast.packedGroup 6 0x91c043825306620a9e1e38c43067a0a9c2158b010d2a184a198cdd10d990b860c6800708ae041c2bd80670556030c7b3809d01da1b344de83d503de0fac2ae89c8831b041c0c6820d162206d63a38ad715410636100801f000e115c1488107048e16642c98085010e0d340da818d1d3211d20c6c10716e2030c04e9041031a06e4183868a836b007c0438085048e164c2cc800708ae0d34100810b0206094c17092ab18de0f0c41c89711b3e3a4400d81b523050a46083801f048e16642c98085010e094c1488331067607941a6c0b523f20b8219dc20d15322c4421b8b388663041c00f808504a6088c1988035041a2a6456d8afd16160acc21b80331672014405a8b3686630a4400f8253048e042c083806706623ea40f282ab01da1b3419d86950b690cc6341824685c308041ea8645015e16e48088af3022e009432b86b105c211f2196c20f10ad091e198801f000e115c0858103020e0cb457187ab010a021c129904105560d7c1a68449015e045c588802521a6091c331434d87aa00641a6435f803e041c198916504a62acc0f2434d9cd6320c21c8e668663007c00384570216040c083832d22ca2b8c042808704a60aac198834d07863db21a6c8db07a90cc60578117162200947b6872b21a50cb68b2801f010a094c083832d01863ea433680b50596482a196c07b003e094400384570216041c540916504a6019c07686cd065a0cc419dc1ef0a1a1f8c3a481e5221a052c23c43319ade482a196c3c7041a482c3e042bb8bea0a1e41b88ac84f3001c4644273800e41ea05ac56d016909be02791e6847f1a5c2fb85a4846b1c041968980842b00b47d841d98e6e115a0dac4c302c1049e4bc89c71366049c48340ef80a603ba0c6c6f509f23b74255818d22f106ae2e5823e832738b47414191931225fc4c789db1329044e7428bf5081e3a7a056c1130d36064c0f9897b032607cc05680430202076406281b50ef2083c0128ae104b10536386833a827b09cc7414113822619941b080ad027a044c127834503564adc8eb857b000e1eac54082771ece49f41ce8ef719d2009c7a5814d0321070604e80c2835702b495b8361027a044c1278007150212141ce413d815a04f40898665028506460038190827b04f410781130576064e81a80ac827b044c85391d7015a09640ff819310fe04f48dd419384b2064c05692b7035607045418f5106c10706089819304b2475c1b08329114106ae1dd819382260ac408980ad000e07040a18895077a0ebc89083a90e2e0964155819322f206aa0e0c113207e429c8eb80ad038221fc890813d81ca04f20e0c1130556096405692b703820eac1b091791ea107060568113055640fc7c38557015a1b6c12c83611eba09bc1da8331042a0dfc2a7853a83571c0419881aa8227044c10780ad0086040408488cf03b2078c0628caa822702b40da88ce8163261409886cc815b02b434d80ad022602c46b68f4d0af60d1414e82b106c2053414e82b1046a0b2a0a6c0070f7e03b4366898502622724435886f13961c3c2888623194614dc22a80b70c9619340a7814d0b8216f4409411386c202b400382790f5602cc058824f0202042408981c1050e1274561832b070a35f442a81710f7e13e44de86d90e060d344d789c9139620642e9878710e50d3636680ed1c12261219dc70f13b909e605680071502031c058820f019a0d8439580ad0552093c4898d7d0d3e0e1c1c086d90dd62222089c109020215fc24e40ed80f6271a058c113067602b413c824f0d3625ec0f983b106c202c41bb839c81630d840038ae312f607cc1d886ad214e2d541a6804909a2001c22b897b03a2475c07680250162111c44c434d800e154c2ce856d10f5044e19d83ab015a09e4853824f000e0aac57984570d360aac00387ab15020d8413d801300361fb40898343228e1be41ea433b84f2429c19d84dd03a225ea19dc0ad04f2429c00382ab067607cc8dd841501ca064c13d841f0d0a2a0219dc0ad04f2093c1da832f032a1a6c0564279815a093c003869b09a21eac1b0815f022644cc6be424b8dca31fa0b0c06102c108fe2e38a62846b0fac00389af139627242e98291088e16dc1ec8235137906464d789c90ba627342e18190846b15f42f887950821085e089815f04f2078a0c8cb6b138d055611a87f6815b09640aa835b22fa055434c868706b608fc056824b04b20cec06281090322085c143834d208a1484292896d110d085e5418216832304240c8433b82aa1a64343835b047e02b4125825921fe001c3d68217120a0a1c826834c847f092c06780ad04b205541ad86870d3208fc36f84c906bd08fe12c82a9019e042411f82171fa215cc76e91f6842f040400382170e0108fe0808007241a30dc10bc67b0a6224120aac51f015b092c084810104b207fc056815500c640bc36f8e1b077613046a94155815a092c12c815506b61a1c34c81090202001c10b83b309ba25b48ea852b120a3efc7e4421782121d640628191847e225a0aac2591eba1cbc08740ad8496096406780cd018e02b48be902f133e1fd41988155137102b612582590676186434c868706b6001c22b80c7019a033c084810103fe0eac5428897002a2b8410b8191015a22ec275904a917713ac7278b5d0999225e00382210f5a06ac295898b12090cee0ff83610426) (q (ReplayFast.packedGroup 6 0x34341c5c03b0a8601ec11e8e1d212a058a124c5410492357c3e4816281df03bc8b28d4681df0e2c0408459044609441298cdf1a1a33b469785590eba1d9c0778d4f00de0c6c4fb438b81020e2c1288090871717dc2fa8d0d1aba45946a380ef1a9e33b422c856500a201ec566822304a616442cb8cdf1a5e05ec21a875d1aaa1d9c0378b6d063a33e40008613202103be6ae8ab3086a355203ecced0a2a03bc629807d069f48c46a340ef99da14540778d5d042b12bc108cb7b08723552077c2370abe01340168e1d0eba1d9c10887630e661c6c0338d4f042a103431c84dd078242d41a7888a80fb08dc2af804d005a38743ae876704221d7c38f87630e66150c2078d1d00fa161c077870b0715146617780008a2b01ec68645038bb607f202ad1b3155e014c02a8a6e89cf195c2684489926218a2240c59b09a511d6306848088df186c22941cb8f32072c3cd443792aa48fc46242c5881a0924162871c869746cc02b8380842b2ec410a8d4e808b01149314341815a0d9a19dc0ad04bd080e309833a823f080c58880af023d0bb6098893a85a740c465b42679c0e100a112c3210cea03620a7c48f1579010603d823b1f6900c62a88b62800b053c10840038b4a407c06b40019cbe00046ff8da500f60894766854900061d742ac912900823ad2001c2d31d8600c46d28ecd0a9200046ff822500f61dbc3b387c30eea3aec5bd9171088e3ad471b803b0b5a46c41338c97000600147ed834b09aa100428d84b508de12ec76342d38062369476680011bfe089423a8c97086a3ad47c180451d960bb43ae87610ece1e0c8c98e5105a6012c94f8c0085db3b3421a8eb51b4a15240008dff044a01ec89480419f0e347a018cecd05da00046ff82b31c6e00c47618673054a3c32018cecd086a48c475a400186823b2c72f80010bce3b32000cecd006236941a08ecb1cbe01ec21b8ebb09ba30040208057253e000221bc03116f610dc76140319b4a397c1a08ecb047a150c03d8eb502f61d7c38f843502c63b0c2178eba80033b340008c0100ae00c45878c9680030d047658001081e139c75a8ec31d9a10de21c9231192d00065968067086e0d0412f80ad068a36947658e5f00f639343af871f0ec61ccc016823d00023b343d385e70a32156c28a83c30e7223da21bcda506823b2c72f807b216a435c75d4341886e0d0223ac4391d9910de28f84371cbe140c23a8ebb009e3b346d2823b00f615247da80f11f063ad45ef8435090e3b0c0dd88b30c0612245fe853322dd11d6031856f080e435c12784748a07140c75d80631f0602d47668eb5086a3b0a281c40b0a0510de21b849c8a3f181c6004437886e3b32281cf831d69139e207840d1d6a2dec75d44dd8a86090c726840d0a0508562a18243081a013c10a447d8cba20ea23dc6df08eb116c8be44598102024221bcb2d00620a4464b43419d9a0bb60188c9685c3093400f41af835e3cb215fcaab09ce22d46f142978e260b320c2c8291fca11ea050c0a1166a0612143c5510d1e12940d3863c81eb212400d861480230a1c1d780f500220a5a157c701116e42ec6ce429783ca45ec1574011819e0a1c0088460830343cc86b819681eb02341d782971eda1c440c080f4857710ec5a44181875e0a5c7b6862f0c6a060429586a912c60d1c27e8bf9050e023415d82ad22f60edc06182ed0bca179c7608c95086e3aca0c0c6cb03010aee067846083030a5c7b68711075e083c31a862f0a761194046834709fa09740ef82971eda1c441d7820f0c6a18bc29d8465011a0d1c12e84f10576060444a91c923b50aee14b8f6d0e220ebc156820f0c6a18bc29d8465011a0d1c12e827b1582060c3b691f3239224c214bc4f109a60234388865d0d3a1b2c04687110cba1a74317863509de0f1c1d7820f0e02393c62a89ab052e0d02049c09312410a1e1d782b109e24202142d20d0d7d08a610787110b26166442b41b1a4f648e2011c6eb0045023628e80cf011a11820d3c6d10d9618242ba408d800e11641d782b1011a13c47ef85db0e260ebc0598817034e0a1c80a41a781920ebc35686a914e103be0268229042902360db851c80230ebc15d86ff0bb2004415880070362069c113808d01ad00461d7820f241a175c2ec801109e2176c00382a9056219bc13d81b1034e2b04307864304be095c07782850ae50aee38983af041e0b842fc82b11d5206dc15f84f105764052170c007075e083c35f84f108ea10ac753858f012230dc06b867d05c110ae003842a88eb1654269442ba03e105e04880d687d73a9c925426984d22f9a1e1c5490ed10e7654682e8870f0f841f185210ed50e1624081e28703095c00f434186823f921bfc223003e197a1afc6930b4d0d360ee8744867b271c0608952867722c40924331813a36e2170c207006a07fc3f8416983de193c228415182a20d240b442a7854e1c3c4d442a7934a1c2c4d34291836e233a123cf6710821a44171418d8ef223744054081803e021c12385991ef20b840c68107055619b44e387fb003e09440038457020e0b84336818d05561124042810b0206091c2cc8593010e094c0338291054e26f4224857b000e143434186950fc61ebc20b863f0fa616d435784e1010211e470386a7099213ca148c01f04a2001c22b810705c219b40c682ab08920214148810b0206) (ReplayFast.packedGroup 6 0xf2e1558af3036902de05b8b51253a08341e5843b07fa2df417e8aec87fb2d4459543cb952e2a4417e8aa6816f1bfc05b4379841a0de40598b4e86f30c8c551404d809a00bc2a0855f081e16221bbcabb06474a7440b41d3800e105a0dec4a5099a07642268211094a12ec26184c107fa0ddc44d8b650d1e06f461288b7249611820dec4a523d62d9444d83c703a60f1437b87fd0dae00441918ad10b76457458a889503790dde4d087c486d315bc392435f83fe388c30f8bf0865b12941af432b89a222641b1431f84f22332148c04f0aca08bc5b6428b93f6267416088f481eb136c21080f4834f0f2c28241a18fce40620b4c88f10ca0c445d441659e1a23ac0d08cc3069a1c0208dc597034e0cb206dc1bb0885028e29a849f1efa002c0068604804f059421a8439004e32c414880a31f0e313a051cc6b06263312013c29102ca10d491880a3001a009c0218d43041a1524189830d05f60c1c7938eff1d623b7c3078ba123e644cc1bb832b1c8235f414581688147059421a9231041a0a442a480db1e4e118c08d8d43006e0c3417d83071dfe3ac476f80a30c1e39040b48109020215fc1bc812482d3183c0dd8603174239241b48169063d046e0db811b1571118e03d8e8081b7059421a92310522036c1898d42888b12fc26643a7820e015206dc165086a48c410683a68147028c0dd82a501b50a460b284350522371a217c4f109de29621fcc1d5039e0774047832b1e960b8a148c165087210d49188f7b231d05960b28cbd0f523e1c6a88165197a1ea46ec8c6b085d05965b7816507f20a4479f84a50a721b2c0ec850308c10a461488d5106263762221c6d70a710fe60dd8f0b052235441868dd882cb48c478e82911aa22dbc0838109020230bc749807b08860fe406780c50376032c537820f1e1636640b283111e7d0596252890d099e05943498eec88872dbc243848f09163cfc79c860d08ea13fa1fcc107185e48c478e8b6f07f2102c0ec8f2b089a11142214459888a13ec27a84d30e4e1c446a98a4c888b129429c86d10d961c9c3804443852235446ec842f86263cfa1fcce9300f6041c61787531bb10a465b78290874f06dc08d8b2882c715040b140b795d202da1a6c6f9069903ae1ad801e810703ac04142d392ea21c20bfc00d02fd0b1633490008457088c2cf42138b62474a0b9c6d3074d05a6463822a82cf0d4c43e40bf8726235205bc60b0965003e0078007146a01ec4de8a330e1e02dc51c8169129202fc0b98a1705a6059a0b9c07b001e001c4de80bf058a2b0c136826b255a38a444980b7147205a44a4891d146607bc51a870f0a261f8c3a4817305ba0b6c32382b1016638cc3118213146e2c0412c4173940605440b3c4eb145902fe007800700f626f405b8a3902d205f44a48a3102f228cc51a870f058a207c05982b0816f003c162807b137a02dc06782b0816f003c48e8007146625240a48a3702fa1aec26b81ef146a1c3c4f585d30b8614445c2902507f23f5453b87e3017e02dc0e281730dc2059c51642c5801e001c51a807b137a0b141d78a390b860ea450b86a30e0e0e4c48e86c5105a1f9c7058a32858b0e4c007891d000e28d403d89bd1292079c1628a390756285c0bb90ed0e9e1f8421742c5801e001c51a87070d7624744a481e7072627ac2e985c302fa110c50284450d8a28b452786e1146614445c2902507f21f8c05f80b7038a05cc0b3c7490faa22442648167145e0b1425c4443801e24740f38007146a20b43f3842f8a2228ca0b4c0cf0a3902ee74891d6801f28cc0078a3711ca212c64e81f1017625242178a3902d2118c50140bb91ca02ec0078a370c462472007cc9d001e0986139913882d31aec50f8443072609840b48eea8887212c22186a3142e0ea40b48260888728cc47281f121b905a67ac82db05ba212c00e816908b21bba130c6bb146e32740078019003a23945198a4f03e249341308eeb088628bc33385f90b2e1644650426191ca28cc0f88cf3146d05a600786eb23320d145198c9d0e2a28dc48e87130dda1ba451c888312920ea487d82610bee05a400783a91eb23d6c3358183218e007448e88a314060b7416d8459113a009410982b104b2016422988151f91116606887ec82d3001c0078223249a247445192390fbe1ddc3dc8a2b147227ac0b485270b1a41ba217c08d07831c4c24943bf856201b21a7c0ad06b90c9e2568e6886430efc273416796b2059a18cc84f11a108561588327055501f68b784db0a660c6424191a9024500a60148d471aba151c03e8acd087610d46298d551fa202940ef86af176208446a7804f042a102c6ad88fd08c21694078822325522c6a10acd5d0052351c03e81a51a19084622381d8834b00bc2f38a870e420922077c447238900a675b802923ba2ec2014cd0d005248c462940299ab6357401482111a9d01f60778bb11aba343403e8c53034a356c01482151a9d06966ae807d18a63adc257407d99be0d3c0778bb11aba001c56684351aaa01f4207840b1ab6353c2b680b522e2491c02e8321105e0694154407d959a343403d8d5d01de2ec411d84351aaa02943578fd117be01f46ad85f70e02121c393407d9a1a01ec0778bb10bc6137403e842f1a9d03be8ee8d47000e0f640778d4f00b20f048d98c52878310ec6ae40ef99be351c0778d5b0bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x13e229bc443105d14d6539843089bf0ddc32042f98aa217dc16d82f90b450a8e26f82a28a63265c16089f48a4f01ec11d8f568717179c1c5451f9b5210ec6d842e5a43e372a167c2cf1d1238ca171c2e3187a0b92177c2ef24fd14763f782aa8a37189409880288a2b24cc098895c895f07cc7488107095d141604780248a071a4c1a7428199760a0227fcd99099913a60038081015a16920b5c07906a605aa146c3970519139e03d85c50c4d108e02b91a686e72e341b9802905f600021b9c2fd084503d60bb8372800b001407a407d800a01f21a7c005069d0fe600283f888b3001422c4165800a059223ac00508e913760028c2489b700142814267800a099a19dc00506750d06002834080ab001402a4225800a0892201c00508050abe00282ae831b00140c6421f800a087a143c005050d02b600280ac846b001411a44bf800a15c2101c0050405085e00282168973001436442df800a0b7a0cec005033912ce002896086f700141bd4227800a089a175c00505d5029e00280a6895f001447344ad800a21da23cc00508f108ce0028232823b001408e43ff800a0ffa231c005115905ce002817288870014537442d800a1d5a212c0050d111076002857e882f0014424408f800a023a1edc00507b5102600285b4880b00142164401800a10721fec00508090cce0028332879b00146a943cb800a19e21e3c0050aed0a4e0028292878b00146be43a7800a3c621c2c0050d190a060028280870700145704379800a2ada1bbc005116d0d66002898086470014452431d800a434a17cc00510d107f600281fc85ef00143094123800a048a177c0050d090b9e0028d9e85b7001441b42d1800a1e4a15dc0050ef10ace002870083c700140f142a3800a0e120e9c69b03a50a8617783071a36344c2048d1484ff07b4844427b90ca25f4447424b93a62672118c2f705f200a2116c00511f907863c3857d0495066e13f92ae82bb1f843a787df0f2205740cd41df800a37ea0dac4c9135506c62be81b08223001438981110bf1058e00682db025105768b1908e82373f3c36040ef800a1644003801d0e26203408d4089888e1002038ccdb175901465798934808b088c00f8bd48083075c22584e88043008469880411d6e34e2020cd3b00a234ec0208d35008a10e46234045804248c4698404180e22e9466980211a62010469d8b7b1a66137413e82a1008a311a038c02123ba34c2028c5e719fd00866698cff00a234e4010815d174a34ec2f3838b1a6615e407781b480a305745d286070043339469d8cff004234e40288d3319a6156421a875d1a6a1dbc3b3888522e233ba028cd3b0bce08c4204805100e2058c15987f719de1c6c3ee843508820222010c15d174a0d6401040899f1634d2010ccff19ca05745d280411a4208b466985590eba1d9c0108d3300de0c6c18e8d1103c2077c292820d01120b9a0f0c00519fe334c2ac875d1a6601442b28d21045a1d9c5b68cef00de0c7468880410a5607841588a6d070621a42fb846083bf33fc66985590eba01442b28d21045a1d9c5b68cef03be0ac40f041df99a633fc690822d0ab21d743b3806f063a3444028856516da33bc002815d174a34ec0ef81d90bb617dc21a8613202234d20f0c27b1a7500860ae8ba519ca33fc6908d3b25560a8c2b690f303c20acc677820d004209ee78681b483c333fc0ae8ba5054634840f0820d8b323db20f0c56d19fe01ec4d7802182ba2e9469d82a9056219bc57280210b7206d2010c20f0a7609ec358802082bb334c0f08d3b19fe01ec11d817b0eba1c6c0ae84351a6a33fc04e807b0422076469984410816013c1fa8969096a44e4268415d800a010469d827d19fe19bc154823b02ba34cc2058bdf086a121c69a8f8b08c21abc28141e1808211820dac4351a69010667f81b5174a010466941b5803e021c69d8107188e10ec8ca8d30808303c40168d3b0a920574699804f150e010469c840b1d6e34c20aecd3b02ba34c45bd8d35087248c4623415d9a7610d41088d34816f11240ec4071a502058a025c005074d00d62a485431d3900ce1398460800b00cc2518004806700cc0028071006a090400f908103c100d60258005006a081c861825880e31bc4025cfdf000900ce0198ab115aa012c58c8fa105f62c22025cad500660c4c55840339f0e001605b83fd016e0f140028af3036a0832002c04b0af600d410383c7006601c401a800515522b4c0ae87f70ede426c576415d806a001456982b300ce00cc15d804b046201ec2af820d0a820f1c1b0866b0b0a17a41558903135a4794076400580660f1c1b080350096157c10685590ebe1c7c3ae876700ce0aec11885410cd616142f482ab0d9a03b41e691e5000900ce15d804b006a08c42bd820704ae057457e8a9915b60a8c159803285770d1415d40338066014459b42bb809615ec01a820707020576025857b006a081c12e80d703c20902025c2bb009608341e280b702ba06d215dc04b041a0b4405b82bb15390b4605b820d0c7e0c8c1688a9706ee0be45534323878a06d4579843b084a2c1205bc0b30645012e20b80b706f2083401a83c5102e02cc21d83cb035e088c0da8aed15e61564582875d05661d9c0198775009602d45b443cb902e02cc10683c50795105e05b8817041a02cc31f40b7816e0de21fec63f0419) (ReplayFast.packedGroup 6 0x25e6c3821103b20fc46c4844107ba0c2c3cc8d830e36093c418402b8bea17dc75b8481094a152c253848704a6165c2cd8591055e08440ec84410056025c66b8b99009e00bc14240978b22166c2cb82531d6e12042fb85f5055e00ac0ec8441042212942a58497090e088c01c82cd012e373c5e2804f050b102c1ee87990e3649b41fa409780f6025c14242cd80720b945e58dd507ba1e643d0871b0e6a0fdc57d8df71b650a169368ad8812f00e40ec82110a96001c00e85e30f8e1c8c3e587ff0f3a0f7417282850bfe0c4421d80971b6e318c59e82a5037602946bd86af0b5a0acc2e686bb09f20b1e2138320812f0f24003801d0bc6102c5c18bbd014a2cf415281bb0d5e2ed441782b303f616b43a685cd0aca1aec5d984f905321d6a015c21100f612942a58497094e121c1118007177e33546e28dcb1b8200ac08a804f058e31840798097059a1f3204bcc610bfe0f3c6e4881b08d6135408b82ab1af2234c41f85ad012e0fcc40942cd8bc61e12163c21103b2112c11184d1014a1abc1598dc1088212d444c87bd098a35e422183fb105e1d6c6b442af80f617d42fb8eb7090212942a58497094e121c2cb859b0b22001c00e85e316e20abc66a8dc51b9637246e185ff022a16ac26884b508d61f1c3ff85cd252e1aec6da8b3d054a06ec454878e855f3adc5b885f50bee1204252854b092e129c24382530b2e164400382af086a2f0c6eb8ddd19b20b1c14f92210816003a14fc29f03b10b1e01581d9000e007425a8ad90e461e741ee840b1b9a113c088c4c1056604442a042af83b23adc5b88481094a152c253848704a6164466e8039055e1c8c3ce83dd050a491c227844303b2113c2c892470bea17dc2cd8007003a134426081f50566044427281e2855f12042538eb719ba125c6ef84a51bca07645b882530b22001c56c84b5001e0a1414fd247089e14dc8a34287974e308c1438c28852f24bc1bd8322850f04542ff926d08d5094e2cd84d104a2094c2cd90f31eda0a5c0038acb22ca094c1438fa8852f0944129859b22ca012c15584d121e617d42fb85970b2212dc1b5428784a609442cd806700f613448798126850b374c6e4840b17910a0e3478c8b15021eac14342698f66266a117c23b045e332210ec939072e26220d9c32d0c7647aa0c8cf5d122d05ce36b82b08197119410e40bf800e00747114069817e06cc03480cb003a3fdc0c883ad04d205cc141845f050a3a641ff42858cb20c9a141c01f0cbe1afc66183ef0cb20b1c4b3417380d202fc0b9819084d3007416681731acd064603480bf1fee06cc065801d0322027416682971ace0fb42318551095210aa0c8c069017e3fdc00f81b30196064432c856704d1064603480cb003a1c4431b86350c5e1a3c3a181910d5a0abc74c845c832302fc00f80691fee1a3c32f87110196007431a84ef0c6e1b2c1578e99032108a66668d0b053e0082112c25704be015c3ad41c1939607844de40bf817e01a436586d109e208a435f8400836f097c12c8385119502fe05f80cb036e17d422e41b780d2032c00e80bf0aa23a642ed91a4817f032c00e806903823a640d980bf044a3d740db825e844b032c05f81b304b206de23980690c1e032c852893105d102fe03480bf019600740e085df0bba18cc74c81b31582330c0db809d1ece47fc8f58fa8836f47ac12b842304bd02fe0e081b70a4a02fc0d99213214a032c1ce41b7819600740348e4f0c1e02fe0dd81b3013a06dc05f41c18196070411291108383089412f806907ce0702112c2250dda1be40d9806909de101414141c189de1be4376840503660702141cc6b038108960d9809d00d2032c36b8af7242608941fc80be848f091c1418d86848f00ec01b8d0084530b6c23140bf907a02fc17a8ccc8367023406585fd080105966808d05086a342a034c0cb08c201a412384fd16cd03be4b7812880d3032c230871301de0eb41d782e304520a1437986f9226208d427881b31fbe07640b28f67138201a44de428581de0eb41d782e30452091c1e6809d09e2330c7b389c1021e10bc46b90c31fbe0962077c247241a008c19c80ef05090ce606582e304520ac490180a085c710043898247019600741718ea9187d0b8e0dd82848397157c0e540a981520e0c12c40a98fea078c054877a8453091c0658b67045206e42ad4229837208a2123c24703720b8c1b380cb003a30dc1f5846085c7091c27f80cb05c64834011833905661a9c3568ce91d450ce614b856085c706e4123c55d0daa15b41ac824705c615741d684ff03661b3c2a68cc303ba055c76b83390646150a2b6c3591ece0b8a1acc1bb0ab9091e1ac82e30aba13fc0dd807b021e3d9c2d9824686b30b8c03d855d075a0d6408742e389fe0b8c0658f2c85c7043c2ae83ad09fe20a42b684870dfa201c171832912ce3f7c022456d89fe13c44e0455d89fe032c79680a08ab70a14230455990521bf227fc3af011a0a14200c461019710040dd84f10196083c062810109fe110a200c1f3080213c4861897a880307cc4bd84010372083c278801f020612ba2a7c07b10d9100627884ef03e625ec00f8087010a040c2f583af075a1b5436b8401013a152639383cc880307640b280c3016e100437e8f67138110be21786fc8a8719641b9449d8652218a101c2030939150635992470886)) (q (ReplayFast.packedGroup 6 0xc2428c415782ae23c2099c5a30056167207bcd2d01ee348c0999231188904ce07b8d230872349c05183891a5103de6968185174603dc21a8d2719fa334403d823b02662f7a0c2c43b00963112099c40b04223492018c0310056413a07bc0f7090e00a40998d23087610d46228d27014a1abc7e881bd06ee012c06d8d251746083c0c28d2b19fa179c0d282490d7e110429a4185850605ee01582f8826745ac01440f7890e187407b81331a52028c693843921023112099c48707bd03de2438d23168e10ec21a8c4500fa349a05ec62b0051027e03d89c880e32514038405d868a017404f825f00ba03dc05e8133068a001c1a582b107523db45f1819702be113c1ed40f78266134205ec345026602f404f805d04be21e400388e101be019c8ff807b0bf21c0c16980fb1e1102f61a2813310f2001c47091ff013e00642e7805d01be095c12f820700ce0adc3be8741017a03da08dc8330e12046a099c71500ba124a04fc34500ba001c00e801f0cb21c54898924b013638842fc804f068e175c563860f1c46155406b80cb0026005482f82e9108248da02ec02b0cb200ac00f83451d6e035c2b7821b026616541a2802b003e3adc06b805d013e0d7a02ec02b068a001c34185950e2a007c75b80d70ade00742f9805c826700ac00f83451d6e035c034817b02661974015818506d104ce09983450056007c75b80d70ade175c11386a103520aa2099c5950056007c1a28eb701ae001c00e8069039e04cc0bd89e9030a3a2c711801305ba45e428e41858cba165438a856f000e007444686b305be013c155417b80560d1a099c02b003e0d1475b80d70ade086c1a281cf1d6e27a404fc02b003e0d1406b81330dbe1a0c38a92370bea013c119888d013e0a7400d90ee82671c54015813305ee0b742ed90a1030904ce2ca87150ade00ac003801d1c46223435990d7036904463bf834681e714c447740e380560962069c0e31d6e15a4040800701e602cc08481010222027406780cd018e076494e844d02f625ac0b880d317e2003c6718121058604c46f9829500520c14194813281a703cc0848111013a03340ec80c7020215a40bd896b03fe11342ee80cf01c61be404080ad0032166458082cf044200540e8861b03a6034c1d5905683a715a437c920d01a507460ea8de905d645ca0bdc0e3010205d40798111013a0764226929d018e0334080810901c63adc37c8081000e1694283869b04ea003c0928294822303cc07180070222169434d813482230444071808102eb02b412a411181e605d408880e3253a1a6c0c3417581c603cc1a281358ac2045657388068223038c8178eb7010213a400388350b4a088c08882cb1ed9044607884d31cca2a2c5f3826f1cc503ce75b800701e6169400c89cf0a5d03ce0ec8081214e475c26e84490d36038c75b90350d860794185868a81c7001c645409fa46e09942b140978426030a027c2610d721a6c02781d8812b1cb4229404f809e17d404f8f830b2a026c38a8007003a1a0c01b845303ae074410f842501ad018610d805d858a04d2029c02b04bd013e0278715000e132401986df0bf244e47c181d2809f4204583804f00561a6c86b80d6809f1c5402781750bf1013e003806100ba14da023c05308a501060dc82b080770ed419783ba806f0acc359841680573adc12985970b3616440038481094e17dc2fa803b006e34045d3804700561a2c62480f309a212dc15588d0805700dc75b8481094e00ec01584a5005235141298ba7005a088c2a58007008e3d5c1878d310eba1d9c68085e303b217d42fb85970b2200740888b3d054a06ec69f8cf1105e16b414883c319ce1aec11084f90d660a6415940379d6e1204252802b0076001c01b827d00f6038c59e8e85061e39ba01bc02b006e178c1118eb70902125c252803b03b217d42cb8591000e007414f8f29009e1b0c79081110b56114c1e180410d7613e40dd830d1e05013e01d8eb70902125c252829f1e4604541e78f290446121c01585e30b36094c25380370a963d5c3c5875d0f860a1c3b0878303b207dc2fa85f70b2e1644003801d0422112c78d804f0e32025435782b3012e0b6c26a842705c611b204bc5e30caa0b5201dc02b0446001c24084a7012e011c2438bdf04a605ec1088b3b007610ec42c8b808077094c24084a7012e088c0158487000e011c5ef817b04222cec0ec844b007617d42fb85970b3600742f180a50d5e0acc16382da82f7120424382230056001c75b84a7012e011c129817b02221a2a023c27d00f6011c59e822882f72f7c0bd8435167505ee5d5840b1a91025e0158481094a129c2438eb704a6088c003809700f62f7c14f817b0d8604444da84351e5e102c619417b84a612042438497094a00ac01d8223000e3adc253809700f62f7c0ec817b053e0b343ae87c30bea17dc2cb859b0b2200742f18211089626d421d8b97014a1abc15982db09aa109c77382e38bf614ea16dc0a5044610cc2d483c30d7613e47028442859b30d47a2840b086a3cc42238f3a853f0c4c015411183b2113c2c885f50bee165c003801d02220a7a04bc03b0a96025c3b1879f07ba076416684470626247a166c3131d420abe21a8e96812f05ec189827d01422cf4144402b9d6e1204252854b094e121c129802b048e361c6c88ccd1b26025c142c4351b15) (q (ReplayFast.packedGroup 6 0x4a62b780630b410476007880680c7018c127811d0b2a0d9a08ed1a100c704a40318553023a0aac57981e4823b04740c581ac823b047409481868317062c2cc8129033a018c2928523003204241e28101083a138c23d81be835b06b40c5411da4fa04720c5c031023a1694367846101a608b2094c5250a4604a4106818b042a006c3f6845b0dbe0aac0318af30b3200ac2a980c300320f5a094c129041b08341a341298432040429280630212107406380cd0252197423d82ca843306b40c5c2190062169208ec2a90a46018c53682b080c715bc08e83ab1eb6148c906873b03fe0ac42308109020203344b584e30316018c1eb42198a4a1c442cc905120022de400a82e9023b1ab41d586d8812b025c0e8403180623adc015801f03a6035a018c095033615bc0188219005606bc2fa871320020cdc3eb811d100d086604a819b005606bc2b7803102910256015824905620aac2fa806903b20f3404a811709d6116204ac219012a199c36f4249805601a4003882f20a10916800823b9d6e035a11bc00f00f61b34032c0651399016602c84be846713440cb8f5e84630e54356806c845f1aa43538b0114e900162298005098d08a61d59008844f128c27d41c98392420a10fc8c106a207a45064217808642f204fc5e7013d0486003812102620b0a109c007125204c44aa41a383461b6a102c069127907e67e9828c80534364880400186e60004184802883cf1b2c27b41e383b2137427d41d7888a0cca088c1110cb1071e11882ff0041071631b8c368337074c34d81c503ae0f2c0cd41c583a6083c141869b03ad013611b804c834f07e40d3402d805a149a0b1c01b02c5066624d8198824f01ec09341c391fe197a0dfc007120906c61178ce0834b27c423b419983ba11d2014c2f30616333a000c02900020bc41b94183815a0d920bdc5f502f505fe6c38bb7081e363a0a4c199030a194c6c9413f8fda14cc2424043827e01060218041206904fe253814300d200fe03d86cd139a00fc00740ef87260efa062c08100560242032c709007e019489587e50e7e09fc06f89ae80cb07bc01f80650b860f4c4d740659392001c468403f80f600fc0768149127a07bc06283570c4a1c14468912b225e096c8ab84510fbe04dc0e286e10fb2270427689c500ca10e426c40c5800e01ec4e4803f06ae189403d81b1138d00fe4bc81af007e01ec07781a5027e0d141a489b30cba46642a781f30d76020c4bd80c5040a04040bf413f8d7606bc01f80ed03de01ec07781a5000e272428887e10f6e26bc2e981f303860e4c09f8183010625ec2e180b314ae307c21f857b081e0f6448781bf048a09620e1c0ed00f603bc0d280071392070c4b985c314ed070e01f80ed03de01ec07781a5000e272428887e10fe63ae427689c481df06bc0788330807f01ec49e803f126e271a01fc1a500f624f409883a503ce06bc35d800701da153c1dd8883004243ac1a283490db64adc3ef87e1139226cc4d787770e9e197407785d3073e43b401f89bb038e05c412a825f0d6a0e3c10382b8834b01ec468410d85764a74323810c831b3e2c2dc8478823702448d3805704ad03ae2a88132808f016402340b9a2fe0082050c14303c5025e06980328107025c04181a50171020e0408083012e01ec0758e6b020e323c0c68e9d0afa042c08180c1034a1efc1bc833d12ae189c68580a10dc60c0c185811b12b1069604b807b010603ac00f8087010222e47358107031a01a410983b3034a3a841848d90834b01ec0e18d91108249f40de82a0831b001c48e8a35146607bc0a6c39913d503ae00381ab00d2171c05cc7bf000e25544948edb14b502863888097003e020404188b9010a021c083810302160a741d886ad03160e047b3846501420a04138896a814318d48ca8556812f020c4e3890703de007c04088b9010a021c033800713921c3c28887e10e9e025c034893d02620a3471789bb0296062c199409783de001c4e4870f137a019c4e685c318be24f474880a1012e481c51d89c509da270204bc067060638bc0a583328107020c04b8007068a007c43689c7120e0534050c0672106428c0a5813106663a4449e409781060b84083810302163d9c1b0821709a1020e0d2810b0206041c07580070d26020c03d829d05123d9c0d584b91b220bf472e4083803e041c081810b03b2069434980a101d602140408087000e21b474883330426272404184c9031a2dfc05c810e8107007c0428087000e430c26682e70986025c04184f284273a4408181070ea212ba050c37900da0eec01080b1014106960858103020e076400f8087000e01a438883790d0e1a4c8ca8097079a069204bc09d0bbe025a101c07b0cda030a0f1d17f01ed07562b78132835b00ac230419d835a09447c781cf03aa078c19a819c83c715bc0188f8f06e649f475141ad80be41420d1c1a3035a078a0fbc52b0a4604ca01bc6950d0600da0ebc4e908c1074e34d802b06cd07461168132836b032c02241a9902a28420d2c2030601065e6358197034a128c1ef8f871aae3d141898dde834b12ec24c8386832f31ac25183e107c614840048407097606d492e908107be06940cb81a8836b128c16c83e10a420f8c00484070982491c227844d079a12b20d4ccc116f610e479d41a598ce2dec21c8dd6832f0c4c1878d36830b) (ReplayFast.packedGroup 6 0x1efc28687e10e9e3d240a980b9051a255c264894e817328842648a188163251c275905b12a102be0748419086a009c20880d32159021e8cc8163010d020e38780fc80db3be477184351de101960ad8156807f00fc034805980b2249a01fc03f00ca129c07b4065807e01a4002800100a20d3c1a0871109d601940d6829b00da1b3c446842100f64a74061407b80020592036c001186e008494e92b70d5e0eda032c051015a001c671403f80d200fc0a1806d00a201941a080ad132e1a6c038406d80d2050c0008a4500d200fc27a882b02c901960a180f7007f04ec28a4005800a249c0608059000e296c4e3806d0b8e342c00289c7000e296c2e380c1067a01b474d8c8e800b00fc032808300ca001400389290e1e00fc034812d120e23ec1d084b11f2d01960028907000e24a42e3806d0002014403280c10f7e041c09e817c80cb241c00389290b8e01b46854005807e01a405880af00f601940f7806d007e14443f187df0f9e1ee405c839304620e841078c37038a3b5c4a6861d1d3245fc24a8005086a1f4205cc0b100f602bc03281ef007e02e4355810b1dad02e60f780b10a221f7c3c8807b015e1974032803f206a02e408183cd0217173c2ea410380da00fc61b80210d5a04c44a889471f8a071c2e38ea0817318dc5dc80b8818301a401f40b1807e01a4003806503de3b6c4aa40af80ca00fc00380af23be298491c87e30fc21d243a780690cc225540609134815f02bc0f7814d00c902be0f785110fc21d3c032806d007e02bc0f0839913f102be0348371031501ee032800700f60d847b680af00da17b2057ca611146283a03dc0510a0601ec03281ef007e001c0578069033a2fe428887e10e9e0dc2057c0af007d01ee032803f09d601ec0038069069206745fc8a0b074237f203dc03f00da01a4735903501ee171c1094065807e001c4e4870f00ca26cc823820480cb001c4e481ef00da00fc03d865d0a221f8c3ef87e10f9e1ddc3dc874f135e174c422857b00ca02c41ad89670a1226f2058c83b0c6e02be03480a080cb15ec4d7866b10da0d140348353107624f430e86370c6a18bc09889c1092a32dc4dd86ad00ca393c4df8861056a425c0aa914a80f7001c4e481ef00da47fc0e0406d807e0004028800700f606bc04e89c90d9a01a407681ef130a02c438785130fc21d3c14689bb0d5a019403689b31dae272c3118ddb01660e4c8eb8f4b20123c340f281b3015901b603d800713921b34076803f00d22614058870f013a07bc28987e10e9e0a344dd86ad00ca0f944e187e30e92228c0a889cb099225ca032d1ff06923b5c4d9403f807e019403680070356297c531892d03de189c0038a630ba627ea036c00700da296c05785d313e902be081800700da296c38380650746172c7f685ef14a6204440487550fe6281452284ed06e2254a036c10300ca0e8c2e5800703de29dc0369053221e02bc37184e709da2952081c0650746172c00389271252040c37186e68207249c2e58b6a80cb26f44838065138d01b600381ab00f60eec0368e76805f00bc1ee4041800201440208102820f01ec2e3841a8207033402440bb91f624fc2848948815f001c52383d313dd003606987b4800b0f4c2e889ec800300040288c6b000a134c1198182800b02ec00086870d32014463580ad032e48c40ec80e906ba46548c784a3001a00240058523099a07340e781f3000a078c1048e8b042a0d0c30b8966801b46548c784a3001a149426680af1fc902ee000805118d602b41ae8f871d6e070a057c2a3090500060ec81971d6e31ac05587b507aa3e1c8c784a3014614942668e131fca474400040ab8946134a053d23117d9018e031825e810f083c71982b0810b154c0ea408380d2050a040c8c90f1a2632028c083020e014415540598262254a028c201003e0214043810302160144057811723f2009418e815909a213840ef801f010a042c0818087023e02bc100810d02e60002028c0510402007c0428087020e016405d818909f1016600380ab07ae1bd402c8051003e021c083919509561ff43a880810992236a040c1d90bba05cc00f810b010213443da808309220ea405340ab86660764028801f0216020492384c30a5615e41dc84a70156029c1338edd082a09da055c49107010166100801f0206042c02c40518402007c081810b00a20166091864701560662028c1d700d2014439385bf15e6226c8fb81da80a3075c57981030216007c0838083040205cc04091dd0aae076402884c90e22057c1a6883b0562124436784b900b211ba0afc1d715e6007c042808702160ccc20f8fb703fd01460b981030216007c08391dd03b202042ab81d715e60804268815f0666100c0288e7d098249c41b0836a82bf1344491815f096611ba0ebc0830402007c04280870206042c3d8822904d614120ccc49703ad05ce0b98ff3094a007c0408693117219fc0b98085010e042c0038bcd09e606241998199248e083400f810302160764266842907f908363fe86f507ad07fe0038e0307ad05ce0838173010506b635683ab186d02f609b80bc833b0d244a1418b91f60d5c4ab41878a3e317209dc137027504ce02082d0825324e416088c480fb128403e40dd88d2302a031c56f00c604ca046c1ff0ade018c06e808d20a2004c0948007105e085415585b303a1)))) (q (q (ReplayFast.packedGroup 6 0x2474025800111ca00fc519803b131a003c039806914721c2407d800111ca00ec4c6807303910136025803b000226344728a33137a2474039806914721c242e44029a4721f9439f8028809700044a488e500762634007891d00e61bec48e89490002239401d898d0e7a1d240b340498322014a01fc1ed123900ee01d803f04c200ac925924d1466001c4728a3714721c1400780410726497c26b90fb04da09ac4f580df01f202cc82f4041833e28da01fc261007628e451b800711ca285c77586a3146607c418b8832807700ac1e0403980021182016c23309a5008e788802d1dfe10ec0118ca8805b3c448ca918f00d63c3c051802680470f647888027005a0844011402d80023c4401380a50f76008401c8f13005a3b4c1838dba80730c4c6dd402d800239d47888027014a1eec01080390d5e3f442a3807d070a3c3c24583dd0f421d940168069007500b64108c19005a36ea01dc6410c020db2011c04b111d003600380910056104c02a8713001a0174077803a801b001c048802b00aa046c006806709a207947d482111132008c093403b800e024401584130e060034033805d03163c240f488e08047001c015825700ae43941a582b10726081c08d84130e06003403384d116ca38c40118b7105920792011c4d3055608440c681171132052c276821f030e03dc02c81eb21061f8c17d91131229003606286b8800b127c1f44001804600fc3418023007e15ac37c86f30dd60034002800100a203c41e383410082088c26881d10e4e07dc33384c10a7a0954243804923ae0ac414981f30076088436d82bc8093381437c83c509c606fa020c9a3007f008c37c86f300a200fc0db833a807f008c37c86f3008200fc1bb804100a2008c01f806506fe001c4cc861d0c9219644cd82a71efe208c49c81a1132d010602680230df21bcc3758005000201440f980cf2242429c8eb903f05620aac07280e7085a0ea457981b9009204ac11a811103c900fe0008557004600340028051007e19741a7834706fe217c32b80410c4100fe3df80010aae008c324800d000a014400383670cb208ac01f899913360104197814919c611441254041800a01044b28ae7022a048407b404d801a0014028800700c6040408480cf0266013403d806d04be0dfc32c89991336267407b917f0b8618942508ef880f7013401186110df21bcc006805106820d9c82181b6809b008c37c86f303be008c026865d0de61bac3418224809b008c031810902021be4375865d0cd6001406781330de6000402880f106ba0d1c07b8863024237b47318be7009a08b4734403f801a1b741da8051000e0d0432c803f1cc1018e01184bd00c6125c267406380da018c028833b00c60144011865d069e196c3088001068e125c23f81e480db008c3418e3f0045018e00680230936018a032c6f90de61a040db836680c71be437984de804701440118665001a00040288007206a018c05b84f904221384159871700ca08b45d483770d322194185880280cb40d40118001001e05f44214063804600340008063001a13ea031c49709f2256c8368986807f22ac0314023800a008c152800d019e0ed408081090266031c066800100a213e43b8818f0d6e1b1c04783c51c6636640328161070604948f9852d0a4a0d3c0ba8095068e200c08e4023800a033c011800d0a71008e0028101019e04240998301041e001406780c7019a0034028834f0e560f1401186dd031e13e2011c0050202033c08481330042033410780c700a20d3c39583c502e21efc059800d000e084c02c91450a261f843a787b70fe6454c4ac85c31c4e10f44a384191db90036006806d09a500360068693000a004401f80230cb20284036c4a50019018e4cc821d06dd00fe0028011001a18dc050800d007e1be4011800500a2001c1a392870dae3a6403282a90bc2044201fc00d0cfe0014008800d0c6e1c4415986ab03cd008e0068b7700a2097a006c00d09a200340118051000a19641a2803f00c643ca006c023068a00fc32e9287001a3b5c117847d000a0144032808d022100fe01f8023068a00040288f6d068e3dc4117800d1b7e129c116825d22fa2ea41858864807f01b4034803e80db008c03680051eda0d1432c80511ee2019404983ab00d2050c00084cb079a0cfc00c855880db008c1a2800d0a91008e02881d9004601a403680a1069e0d0432e8143000201441e680b701a611348bf8ba9001e01ea036c069004600fe9068458804713c40ec803f000a014403683ab035a008c1a084eb094e03dc0be8213000a1efc041895711f602ec4518939010e250a041c50d0fbe1f643f187af026224ac492857d02f231fc22a80af0dc21362036c03f000e01b44a48a17146a0dd40be808280db00fc0008051015a01b40748ef918763ca41a0840f0d363d1a056c7bf007e0144003866b22160d0428984a70fc61f7c07b881d0f22084c4d8857d06220bfc63f86e1018204c407a891a80db1efc0ec803f0002014407480fd0172143410981310fc61f7c3d787d901621064057806d0b0202b449c40fd8f7e001c49488fb123613ac3878511072e05dc49287e10d4a1d3c3ed843922a503a63df800701d224a447d891b09d61c3c288839702ee24943ef90250d4a1402074c7bf0a1a1f7c3c880b9062204c417f80c1928e3f1427589508173) (ReplayFast.packedGroup 6 0xd4411403f858200fc4f0862506aa116c01a82d70f12208c33b823d062900fe1aa8651006a208c91e40358e960b040b3891080370d5491e401580ca001c057800b0036018c00a800f02d61d243f181d90bb600d491c8058806b00c435f401b800e018c0058051002a04c4382862500160d54007858300f205ba00ac0f100d9002e005893900d2001c4cd899d0c4a1964480839323c203b2005c00713360e4c076870d12021964440400986ce001e01c80070bea03142ca809b0e2a1a6c3418eb7019a018406b4007802a44c438a800b0d3a0d142fc800904f2176c003806912fe24044c780e901be07b405e89910992003c040816d1325001e0058009035e24043df893900362674003873b131207e4286401b801209e449b8530802b44c438a800b0d3a492c2538043042e05141de811906ba032c1a1400b835e013c38a85f90bae026c05b801b001244c43498015158e002c82f92550141006e242801b0fd5005600f809b0e2a17e42eb80b722621a4c563821b211a035a004c04f01361c540d78035249617e4022804d20aa175c02f805b007e12740288009002a02dc05c813700e100560d7804f006a492c38a804d0bf2175c022805f00b600fc24e8009013641542854009802a004c00481a302820ab4350901a80a301941608910807f00d4022809b20aa276201ac69b018a17d438a8035111a091201ac0c50bea165404d87150de603040308238805f0aa4002c1bb0009005e0478360800b48c40028017007600e200bc087002e00bc4578801000a096494e8247044609f4053817f22fa1b7c5778f57065212d43ae87c3037a0a3c089889f05fe2b6472d402f800a00ac01c40298f4a235a00bc01700aa00e200bc017007a001494e80b1072602cc1a283b50052093c017804f249600fc4f9839102e200d44ac8df314bd00d63df803512a633cc4ab403587a211c2017c345015603940678883013d00a6071825916ee1a6c05580e5019e146c04e4017876a02340528edc800b119c002802f002e00e402a8087042200e476e804f133600a4076401795d648c400b801f253a2ea43d1831310c900be94e801f000a01c4022801724622bac15f90d706261e8a00bc00f000b007c94e808704fa00140178051006a48c41238f5700de029c575801712be04bc4028bdf01c2064a037c005010e084401c8055009e3b744cd8029132d0146918802f16ee0414002801f253a021c13e8091048e3d5c3ae87c300a201bc48f8ca7047e025c02a84fb09f2121c24b84d512be214455f848d052e33ea037c051000a021c13e802f16ee041494e82471eae1d8c399801f015a01bc0449051011601fc1898bf480ff2dd403f408b890e0bb2044c27d16ee04141238f570ec61e7c3ae87670b161a6c1b1831b113e051c42d4051800a021c13e802f253a091c056805080df2ddc6858d01086a2f7c68286fd014a0222028c05104220592028cb77020a3d5c3ae87c300a23a847428211055d01468a384b516ee01448a48e7f0dfa4632028d147096a2b6410891490e5100be002801f253a02c404880ad1b2235cc66685ad005e3e0c02890511ac101465bb8d931b0e36440288211050901466c38d910a8a36241f8814f05fe1e646c08767034e01bc2fd862c805f007c94e8ccd000a02440569231176e361c0bf8051091e00ba028cd871b22363c29f880f15d6364c17f8d811282072c6b0400580a20014017caeb1b25001694e8051199a02440568005008a0bfc4a08d80800b021c0288d91003e4a740588d73015a414404580a51b1600147c1802e800b001421a8d868117021c00f8051015a02c46b9929d20a236440778d87005e0a14044d16f0d5e16c4177402f9b0e0f2430e8bb701e635846c885450b5a07ec666827d1b1a17fc01787730e9a082c2b287f91b1202d46c5402f9b0e2edc3e5879f011600bc21a84b507e202246c54051a53a2bac02840f383620e6c247890880a302b400f895f048601440978147021d00a68df850f133a24e40ae898880030004014408180020202078c001025103be0008516806f0004244401d803a00da030c01d00c103b600080f2815300040544033800200ca074c0010515039e000831e81cb000421b40d980020b4a06ac0010349034e0008930819f000448540cd803a3282063c0011165030600e88a6817700043c040b9800223a205bc01d0c6102c60009012815f000412040ad800220ba055c0010e61027e0009026813b000462c4095803a393a049c00123b502460008602811f0074395408d80020352043c00101b1020e00081f4804b0074012407d8002232203dc00111c501b600088c280d7000446c40678002237a032c001117d018e00088f280b3000447c4023800223d200ec0010039008660d802100460164609806317d20ac404f81af013a44e4055405980b2018e0108023177a306c5f4923118260e2c21a8c150422305a010c03900562fa40d782b11f06304c3378c1b177a000421a8c170d5e1eec0bd80210626307202ccb8b0876306a02bc03b1469015601883c080a324244af83130361013692581b4800f001c079404b809e0d9a014c2d30051012604e80ed0d7e08da014c9cb11a2241c18c8029138d00fe01580488023013401f83450076003c000898d11ca28cc025891d05a600440398a3913d61c2406f80fa807f)) (q (ReplayFast.packedGroup 5 0x5c22140198002015401d8053015a0244413802b04b200a470640018036178c01a8019006200045f981971d1a103402b4001804600ec00d8001003200d401b803f081a10e4743403f88722fba01bc1970061008e01d8031003200d400d8b87081a065c6444001806e0d1400c8035005600ec249866d0e2a008c0004031806a006401f81d90056111c018403f8032030a018c5e317da015a00cc261004e00ac01a80370032008e15882ab15e60ea41be8361010602a200cc02b004600dc01880190d7e14a441386c2804700fc01580d9006200dc1a280190d7e00d4021802319e6018c2d780750081008e01185af00ea00ea021c3930562009a01fc03700321b3449380d900560d1435f892b125a19c46794037806a014a018c03500a6065c013803505620aac018802b01fe00ac013803122621fa2018c02b04b2492c38a913906b60e3401883a9010500d68ee8035004e00341a2803b04c200d41018000806b003413980d3012604fc1269139032900c61c6837d074d009e0158048804301a40ec886709b5006e010801b0056076435c802709a2111c44c8360805f00bc8e64021804200ac9258de1006607f401b84a50061008601585e300ae008401a8211121d00d601584a301460f7c7a140218056178c02b8021121e31ac7c38de100633d1c1898d58804300ac00d819710ba00140de929d1305006e0068052802b303c00a8c0500422e2400d84391812028c06e4021802a48c4602401b802a46546024015981e008400a801a80430f64426401b87b2213407b8bbb00360c4c608401b9776036c1868020802b031c429400b80161c440188846801718bc31a800b017e025422b400b8d960dda003c00706ce002c0d7801b002a0b04003899b01be0ac407680b301023cca00ac07d006a02ec00a80310045005605d803500160054006805d00ca2ddc00780791822303c35e8020802b00d4003801f002a021411c4015817600d400581af01ae0054828403580fa02ec00689d8803701ac4bf801b008a02bc0e9800d0471006e4bf800b000e006c3038269006a00fc010835517762ddc1878c10807f01dc0074035815e074c00dc0ed000e09a438680af21ae25fc005800f092601dc2c18713225603a43f187af17fe47a44f783d9003e129413d4015815a0ac2005c007035e002c00a80690752006c16080e900f6018c1928067006a001c268401b835e005400583a9003500d61b38180803701a4035800706ce21e413480e913ca01443128705064a01cc0f689e10132060406a4015815e01540058015058224fc00580150582001c4fc800b002a0e4c00380e906ce00fc06a864f0036) (q (ReplayFast.packedGroup 4 0xc0068001000a001c0614005832e000c0ec84a30bb6114c0ee8e1303fa134c00581388007003c00c8005047600542238011000a3adc00c800f002e000400181af246e2a2a001c005002a3adc2b78b770032003c2ed800d0002001c8288a8b0026000c2918485030a0fc2001c01d0005001600f800f0042000400380048043111c00a401f803e128c010401f802a176c35f8226803300542ed81d310ea006200dc02d06c9006600a844700020caa00ac019001e005c00080151f1600341554015a46e48a400a401980023e2c00682ab002e0d9c1ae87150cba1024218801303a601344b34017801a3d9c00b811722e200344eb819b00021ae43cb401784fa31f408b86b723f245c400b80010351005e11686b8801f000400f400d8002007c006800100950036027800f001a48c406b856f01d604d2007c001000d003600085e3001a003c1bf80e7002e1e3400a401780021962006d2310002004432c8b92800b2fb400840018002001402784d2800b000494e8001000a005c049800d005e200401e802503b200cc4128046802f034c002c0012462000402a802b002e014c002803b17da098c10889190002013c015803b03b22fb422789230885005e0298017007600ac000800500aa209c0b440178002013c029802703b2113c00c80d10192) (ReplayFast.packedGroup 1 0x39000a000c0068001000e002400280010d72006a004c1d30009001e00480c2800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34391 : (runProg 6 (evenMask 217) (s34391,get4 s34391 0) p34391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h87 h88 h90 h96 h100 h102 h104 h108 h110 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5594 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1812 u100 100),Z6817,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2921 49),Z7340,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z166,Z4310,Z166,Z166⟩,⟨Z1078,Z5990,Z1078,Z1078⟩,⟨Z2133,(R Z6946 u88 88),Z2133,Z2133⟩,⟨Z3101,(R Z7528 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1299 26),Z6310,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7085 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7695 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5212 u87 87) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z6713,Z1490,Z1490⟩,⟨Z2666,(R (R Z7202 u82 82) u88 88),Z2666,Z2666⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u87 87),(R (R Z5661 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1880 38),Z6840,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u26 Z2972 26),(R Z7398 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4534 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,Z6070,Z1095,Z1095⟩,⟨(R u110 Z2168 110),(R Z6980 u118 118),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u63 Z3127 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,Z6408,Z1357,Z1357⟩,⟨(R u113 Z2525 113),Z7107,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,Z7747,Z3323,Z3323⟩⟩,⟨⟨Z702,(R Z5272 u100 100),Z702,Z702⟩,⟨(R u26 Z1517 26),Z6735,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2696 u100 100),(R Z7224 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R (R Z5730 u32 32) u96 96),Z985,Z985⟩,⟨Z1977,(R Z6887 u88 88),Z1977,Z1977⟩,⟨(R Z3014 u90 90),Z7450,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4749 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1188,Z6134,Z1188,Z1188⟩,⟨(R u108 Z2223 108),Z7026,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3199,(R Z7610 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5098 u87 87) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R Z6488 u118 118),Z1392,Z1392⟩,⟨(R u49 Z2544 49),Z7129,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z7817 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5366 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2765 38),(R Z7248 u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4212 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,(R (R Z5750 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R Z6907 u82 82),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3057 127),(R Z7501 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4836,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R Z6192 u82 82),Z1280,Z1280⟩,⟨(R u110 Z2329 110),(R Z7054 u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3237 63),(R Z7650 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5193 u87 87),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6570,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2608 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3491⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6791 u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2855 u87 87),(R (R Z7290 u82 82) u118 118),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R Z5602 u32 32) u96 96),Z922,Z922⟩,⟨Z1821,Z6821,Z1821,Z1821⟩,⟨(R u113 Z2940 113),Z7353,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4426 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1082,Z6018,Z1082,Z1082⟩,⟨Z2144,(R Z6950 u88 88),Z2144,Z2144⟩,⟨Z3108,(R Z7533 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4942 u76 76) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1303 26),(R Z6350 u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7092 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z7704,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5247 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,Z6719,Z1494,Z1494⟩,⟨Z2671,(R (R Z7206 u82 82) u88 88),Z2671,Z2671⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5694 u112 112),Z973,Z973⟩,⟨Z1912,Z6847,Z1912,Z1912⟩,⟨(R u26 Z2983 26),(R Z7402 u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4541 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6102 u82 82),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2176 108),Z6989,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3152 127),Z7587,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z6438,Z1369,Z1369⟩,⟨(R u113 Z2529 113),Z7112,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3335,(R Z7768 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u110 Z707 110),Z5310,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1534,Z6739,Z1534,Z1534⟩,⟨Z2700,(R Z7228 u82 82),Z2700,Z2700⟩,Z3649⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4058 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z989,(R (R Z5736 u32 32) u96 96),Z989,Z989⟩,⟨(R u104 Z2006 104),Z6891,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,Z7460,Z3018,Z3018⟩⟩,⟨⟨Z281,(R (R Z4773 u32 32) u96 96),Z281,Z281⟩,⟨Z1195,Z6158,Z1195,Z1195⟩,⟨(R u108 Z2271 108),(R Z7037 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3203 u46 46),(R Z7630 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5138 u32 32) u96 96) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z6526 u118 118),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2548 49),Z7137,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3434⟩,⟨⟨(R u15 Z735 15),(R (R Z5370 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6762 u82 82) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2770 38),(R (R Z7255 u82 82) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3703⟩⟩,⟨⟨⟨Z146,Z4266,Z146,Z146⟩,⟨Z1048,(R (R Z5779 u100 100) u112 112),Z1048,Z1048⟩,⟨Z2105,(R Z6914 u82 82),Z2105,Z2105⟩,⟨Z3068,(R Z7509 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4852 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),(R Z6210 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,Z7065,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z7658 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5198 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R Z6594 u118 118),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R Z7178 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3500⟩,⟨⟨(R u15 Z760 15),(R Z5451 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1763 u102 102),(R Z6795 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2877,Z7297,Z2877,Z2877⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R (R Z5606 u32 32) u96 96),Z941,Z941⟩,⟨(R (R Z1839 u40 40) u44 44),Z6828,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2952 113),(R Z7360 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4513 u32 32) u96 96) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1087,(R Z6034 u82 82),Z1087,Z1087⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6958 u88 88),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3112,(R Z7540 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z4955 u32 32) u76 76) u87 87) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1307 26),(R Z6370 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2478 u40 40) u46 46),Z7096,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3291 127),(R Z7730 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R (R Z5261 u32 32) u96 96),Z669,Z669⟩,⟨Z1499,Z6723,Z1499,Z1499⟩,⟨Z2680,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2680,Z2680⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,(R (R (R Z5712 u32 32) u96 96) u100 100),Z977,Z977⟩,⟨(R Z1920 u102 102),(R Z6861 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2994,Z7411,Z2994,Z2994⟩⟩,⟨⟨Z244,(R (R Z4546 u32 32) u96 96),Z244,Z244⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z6114 u88 88),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u110 Z2180 110),Z6998,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3163 127),Z7594,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5032 u76 76) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1376,Z6452,Z1376,Z1376⟩,⟨(R u113 Z2533 113),Z7118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3353,Z7786,Z3353,Z3353⟩⟩,⟨⟨(R u110 Z712 110),(R Z5326 u87 87),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6747,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,(R (R Z5742 u32 32) u96 96),Z1006,Z1006⟩,⟨(R u104 Z2013 104),(R Z6899 u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3025 63),Z7487,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z290,(R (R Z4788 u32 32) u96 96),Z290,Z290⟩,⟨(R Z1204 u32 32),(R Z6170 u82 82),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z7041 u82 82),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u110 Z3215 110),Z7634,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5143 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z6534,Z1404,Z1404⟩,⟨(R u113 Z2569 113),Z7149,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3454⟩,⟨⟨(R u79 Z744 79),(R Z5380 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6769,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7262 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3713⟩⟩,⟨⟨⟨Z156,(R (R Z4272 u32 32) u96 96),Z156,Z156⟩,⟨Z1069,Z5954,Z1069,Z1069⟩,⟨Z2110,Z6931,Z2110,Z2110⟩,⟨(R Z3092 u44 44),(R Z7513 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z353,(R (R Z4856 u32 32) u96 96),Z353,Z353⟩,⟨(R u26 Z1291 26),(R Z6232 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u110 Z2393 110),Z7072,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u127 Z3252 127),Z7666,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z5203,Z618,Z618⟩,⟨Z1469,(R Z6622 u118 118),Z1469,Z1469⟩,⟨(R u113 Z2632 113),(R Z7187 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3519⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5458 u32 32) u87 87) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1772,(R Z6803 u88 88),Z1772,Z1772⟩,⟨(R Z2884 u40 40),(R Z7310 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u87 87),(R (R Z5657 u32 32) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1871,Z6836,Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z7374,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4524 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1091,Z6054,Z1091,Z1091⟩,⟨(R u108 Z2164 108),Z6972,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3116 108),(R (R Z7555 u88 88) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4988 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),(R Z6398 u88 88),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u49 Z2514 49),Z7101,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7739 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5265 u32 32) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u26 Z1507 26),(R Z6731 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2688,(R Z7217 u82 82),Z2688,Z2688⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3931 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z981,(R (R (R Z5716 u32 32) u96 96) u100 100),Z981,Z981⟩,⟨(R u38 Z1934 38),Z6882,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3005,(R Z7432 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z261,(R Z4561 u100 100),Z261,Z261⟩,⟨Z1155,Z6124,Z1155,Z1155⟩,⟨(R Z2214 u44 44),(R Z7007 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,Z7599,Z3175,Z3175⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z5062 u32 32) u96 96),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1387,Z6462,Z1387,Z1387⟩,⟨(R u113 Z2538 113),Z7125,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z7805,Z3378,Z3378⟩⟩,⟨⟨(R u110 Z716 110),Z5351,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1551 u90 90),(R Z6751 u82 82),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2745 113),(R Z7240 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4189,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5746 u32 32) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R Z6903 u82 82) u88 88),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3049 127),(R Z7491 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4802 u32 32) u87 87) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1236 26),(R Z6184 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2319 u46 46),(R Z7045 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3225 u118 118),Z7643,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5147 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z6561 u118 118),Z1414,Z1414⟩,⟨Z2594,(R Z7170 u118 118),Z2594,Z2594⟩,Z3460⟩,⟨⟨(R u79 Z749 79),Z5411,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z6778,Z1712,Z1712⟩,⟨(R u127 Z2837 127),(R Z7269 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩,⟨⟨⟨Z161,Z4284,Z161,Z161⟩,⟨Z1074,(R Z5974 u88 88),Z1074,Z1074⟩,⟨Z2121,Z6937,Z2121,Z2121⟩,⟨(R Z3096 u44 44),(R Z7521 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4900 u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1295 26),(R Z6294 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),Z7081,(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7687 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5207,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R Z6702 u118 118),Z1479,Z1479⟩,⟨(R u113 Z2636 113),(R Z7192 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5462 u32 32) u87 87) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1789,Z6808,Z1789,Z1789⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7319 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1813 u100 100),Z6818,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2927 49),(R Z7341 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z167,Z4312,Z167,Z167⟩,⟨Z1079,Z5994,Z1079,Z1079⟩,⟨Z2134,(R Z6947 u88 88),Z2134,Z2134⟩,⟨(R u108 Z3105 108),(R (R Z7529 u88 88) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4937 u76 76) u87 87),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1300 26),Z6314,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7086 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7696,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5236 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,(R Z6714 u82 82),Z1491,Z1491⟩,⟨Z2667,(R (R Z7203 u82 82) u88 88),Z2667,Z2667⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z5662 u32 32) u96 96),Z970,Z970⟩,⟨Z1886,Z6842,Z1886,Z1886⟩,⟨Z2977,(R Z7399 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4536 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,Z6090,Z1096,Z1096⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6981,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u63 Z3128 63),Z7567,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,Z6410,Z1362,Z1362⟩,⟨(R u113 Z2526 113),Z7108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7758,Z3324,Z3324⟩⟩,⟨⟨Z703,(R (R Z5273 u100 100) u112 112),Z703,Z703⟩,⟨(R u26 Z1518 26),Z6736,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2697 u100 100),(R (R Z7225 u82 82) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4006 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R (R Z5731 u32 32) u96 96),Z986,Z986⟩,⟨(R Z2001 u40 40),Z6888,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3015 u90 90),(R Z7451 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z268,(R Z4753 u87 87),Z268,Z268⟩,⟨Z1189,Z6138,Z1189,Z1189⟩,⟨(R u108 Z2224 108),(R Z7034 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3200 u46 46),Z7611,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5116 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1393,Z6490,Z1393,Z1393⟩,⟨(R u49 Z2545 49),Z7134,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R Z7840 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5367 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6756 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2767 38),(R Z7249 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4214 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R (R Z5751 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2083,(R Z6908 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7502 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4838 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z6194 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u110 Z2330 110),Z7056,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3238 63),Z7651,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z573,Z5195,Z573,Z573⟩,⟨(R (R Z1444 u76 76) u90 90),Z6578,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2609 49),(R Z7175 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3495⟩,⟨⟨(R u79 Z757 79),(R Z5440 u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6792,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2859,(R Z7291 u82 82),Z2859,Z2859⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R (R Z5603 u32 32) u96 96),Z924,Z924⟩,⟨Z1822,Z6823,Z1822,Z1822⟩,⟨(R u113 Z2943 113),Z7354,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4428 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1083,(R Z6022 u118 118),Z1083,Z1083⟩,⟨Z2145,(R Z6951 u88 88),Z2145,Z2145⟩,⟨(R u108 Z3109 108),(R Z7536 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4944 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1304 26),(R Z6354 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z7093 u88 88) u118 118),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3269 63),Z7709,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5248 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,Z6720,Z1495,Z1495⟩,⟨Z2672,(R (R Z7207 u82 82) u88 88),Z2672,Z2672⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R (R (R Z5709 u32 32) u96 96) u100 100),Z974,Z974⟩,⟨Z1913,(R Z6854 u118 118),Z1913,Z1913⟩,⟨(R u26 Z2984 26),(R Z7408 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4542 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6104 u82 82),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2177 108),(R Z6990 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3153 127),Z7588,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,(R (R (R Z5010 u32 32) u76 76) u96 96),Z455,Z455⟩,⟨Z1370,(R Z6442 u118 118),Z1370,Z1370⟩,⟨(R u113 Z2530 113),Z7115,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3341,Z7773,Z3341,Z3341⟩⟩,⟨⟨Z708,Z5311,Z708,Z708⟩,⟨Z1535,Z6740,Z1535,Z1535⟩,⟨(R u49 Z2706 49),(R Z7229 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R Z4060 u76 76),Z88,Z88⟩,⟨Z990,(R (R Z5737 u32 32) u96 96),Z990,Z990⟩,⟨(R u104 Z2007 104),Z6892,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3019 63),(R Z7466 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z284,(R Z4774 u100 100),Z284,Z284⟩,⟨Z1198,(R Z6162 u118 118),Z1198,Z1198⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z7038 u82 82),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u110 Z3209 110),Z7631,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z512,(R (R Z5140 u32 32) u96 96),Z512,Z512⟩,⟨(R u26 Z1398 26),Z6530,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2549 49),Z7142,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩,⟨⟨(R u15 Z741 15),(R (R Z5371 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6763 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2773 38),(R Z7256 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3704⟩⟩,⟨⟨⟨Z148,(R (R Z4269 u32 32) u96 96),Z148,Z148⟩,⟨Z1057,(R Z5786 u100 100),Z1057,Z1057⟩,⟨Z2107,(R (R Z6915 u82 82) u118 118),Z2107,Z2107⟩,⟨Z3071,(R (R Z7510 u88 88) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4853 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z6222 u82 82),Z1287,Z1287⟩,⟨(R u110 Z2380 110),(R Z7066 u118 118),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3249 127),Z7659,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5200,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1452,(R Z6595 u118 118),Z1452,Z1452⟩,⟨(R u113 Z2622 113),(R Z7180 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5454 u32 32) u87 87) u96 96) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R Z6796 u88 88),Z1765,Z1765⟩,⟨(R Z2880 u40 40),(R Z7307 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R (R Z5607 u32 32) u96 96),Z951,Z951⟩,⟨(R (R Z1840 u40 40) u44 44),Z6829,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2953 113),Z7362,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4514 u32 32) u96 96) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1088,Z6042,Z1088,Z1088⟩,⟨(R (R Z2159 u44 44) u46 46),Z6968,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u108 Z3113 108),(R Z7543 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4962 u76 76) u87 87) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1308 26),(R Z6378 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7097,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),Z7731,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R (R Z5262 u32 32) u96 96),Z671,Z671⟩,⟨Z1500,Z6728,Z1500,Z1500⟩,⟨Z2682,(R (R Z7214 u82 82) u88 88),Z2682,Z2682⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,(R (R (R (R Z5713 u32 32) u96 96) u100 100) u112 112),Z978,Z978⟩,⟨(R Z1922 u102 102),Z6862,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2997,Z7413,Z2997,Z2997⟩⟩,⟨⟨Z247,(R (R Z4548 u32 32) u96 96),Z247,Z247⟩,⟨Z1130,Z6118,Z1130,Z1130⟩,⟨(R u110 Z2181 110),(R Z6999 u118 118),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3164 127),(R Z7595 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R (R Z5038 u76 76) u112 112),Z472,Z472⟩,⟨Z1377,Z6454,Z1377,Z1377⟩,⟨(R u113 Z2534 113),Z7119,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7794 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5341 u32 32) u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6748 u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R Z7237 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,(R (R (R Z5743 u32 32) u96 96) u112 112),Z1016,Z1016⟩,⟨Z2029,Z6900,Z2029,Z2029⟩,⟨(R u63 Z3031 63),(R Z7488 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z294,(R Z4789 u100 100),Z294,Z294⟩,⟨Z1205,(R Z6174 u82 82),Z1205,Z1205⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z7042 u82 82),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨Z3216,Z7640,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5144 u32 32) u96 96) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1408 26),Z6535,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2570 113),(R Z7150 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3455⟩,⟨⟨(R u79 Z745 79),(R Z5381 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6771,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R (R Z7263 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩⟩,⟨⟨⟨Z158,(R Z4274 u100 100),Z158,Z158⟩,⟨(R Z1070 u87 87),Z5958,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2112,(R Z6932 u88 88),Z2112,Z2112⟩,⟨Z3093,(R Z7514 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z365,(R (R Z4857 u32 32) u96 96),Z365,Z365⟩,⟨(R u26 Z1292 26),Z6242,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z7074,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u127 Z3253 127),Z7677,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5204 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1470,Z6626,Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5459 u32 32) u87 87) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1773,(R (R Z6804 u88 88) u118 118),Z1773,Z1773⟩,⟨(R Z2885 u40 40),(R Z7311 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u87 87),(R (R Z5658 u32 32) u96 96),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z1873 38),(R Z6837 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2961,Z7376,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4528 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1092,Z6056,Z1092,Z1092⟩,⟨(R u108 Z2165 108),Z6973,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3117 108),(R Z7556 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6402,Z1341,Z1341⟩,⟨(R u49 Z2515 49),Z7104,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z7740,Z3318,Z3318⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5266 u32 32) u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1508,Z6732,Z1508,Z1508⟩,⟨Z2691,(R Z7218 u82 82),Z2691,Z2691⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R Z5725 u32 32) u96 96),Z982,Z982⟩,⟨(R u38 Z1943 38),(R Z6883 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3008,Z7433,Z3008,Z3008⟩⟩,⟨⟨(R u38 Z262 38),(R Z4733 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1183,Z6126,Z1183,Z1183⟩,⟨(R u108 Z2217 108),Z7008,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3177,Z7604,Z3177,Z3177⟩⟩,⟨⟨(R u26 Z478 26),Z5066,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1388,Z6470,Z1388,Z1388⟩,⟨(R u113 Z2540 113),(R Z7126 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7807,Z3392,Z3392⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z5352 u32 32) u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6752 u82 82),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2750 u118 118),(R Z7245 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4190,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z5747 u32 32) u96 96) u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6904 u82 82),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3050 127),(R Z7495 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4803 u87 87) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1273,(R Z6186 u82 82),Z1273,Z1273⟩,⟨(R u110 Z2326 110),(R Z7050 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3232 63),Z7644,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5168 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,(R Z6562 u118 118),Z1429,Z1429⟩,⟨(R u49 Z2596 49),Z7171,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3465⟩,⟨⟨(R u79 Z750 79),(R Z5414 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1723 38),(R Z6779 u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 Z2840 127),(R (R Z7270 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩,⟨⟨⟨Z162,Z4290,Z162,Z162⟩,⟨(R Z1075 u87 87),Z5978,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2125,Z6943,Z2125,Z2125⟩,⟨(R Z3097 u44 44),(R Z7522 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z378 u40 40),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1296 26),Z6298,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R Z7082 u88 88),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨(R u127 Z3259 127),Z7688,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5209 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z6706,Z1480,Z1480⟩,⟨Z2647,(R Z7193 u82 82),Z2647,Z2647⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5463 u32 32) u87 87) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z6810,Z1791,Z1791⟩,⟨Z2912,Z7320,Z2912,Z2912⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R (R Z5600 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1814 u100 100),Z6819,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2930 49),Z7342,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z173,(R (R (R Z4326 u32 32) u87 87) u96 96),Z173,Z173⟩,⟨Z1080,Z5998,Z1080,Z1080⟩,⟨Z2135,(R Z6948 u88 88),Z2135,Z2135⟩,⟨Z3106,(R Z7530 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z390,(R Z4939 u76 76),Z390,Z390⟩,⟨(R u26 Z1301 26),(R Z6342 u118 118),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7087 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z7702,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5237 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,Z6716,Z1492,Z1492⟩,⟨Z2669,(R (R Z7204 u82 82) u88 88),Z2669,Z2669⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5668 u100 100) u112 112),Z971,Z971⟩,⟨Z1897,Z6845,Z1897,Z1897⟩,⟨(R u26 Z2978 26),(R Z7400 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4538 u32 32) u96 96) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1110,(R Z6094 u118 118),Z1110,Z1110⟩,⟨(R u110 (R u108 Z2174 108) 110),Z6982,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u63 Z3140 63),Z7568,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,Z6412,Z1364,Z1364⟩,⟨(R u113 Z2527 113),Z7109,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7766 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z705,(R Z5307 u112 112),Z705,Z705⟩,⟨(R u26 Z1519 26),Z6737,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2698 u100 100),(R Z7226 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4007 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z987,(R (R (R Z5734 u32 32) u96 96) u112 112),Z987,Z987⟩,⟨(R Z2002 u40 40),Z6889,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3016 u90 90),Z7453,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z275,(R (R Z4757 u32 32) u96 96),Z275,Z275⟩,⟨Z1192,Z6140,Z1192,Z1192⟩,⟨(R u108 Z2225 108),Z7035,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3201 u46 46),Z7620,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5123 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,Z6492,Z1394,Z1394⟩,⟨(R u49 Z2546 49),(R Z7135 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7842 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5368 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6758 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,(R Z7251 u82 82),Z2768,Z2768⟩,Z3699⟩⟩,⟨⟨⟨Z139,(R Z4254 u87 87),Z139,Z139⟩,⟨Z1045,(R (R Z5752 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2084,(R Z6909 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z7503 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z6198 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 Z2331 110),Z7057,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3241 63),Z7652,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,Z5196,Z579,Z579⟩,⟨(R (R Z1445 u76 76) u96 96),Z6590,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2610 49),(R Z7176 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨Z758,(R (R (R Z5443 u32 32) u87 87) u96 96),Z758,Z758⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6793 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2860,(R (R Z7292 u82 82) u118 118),Z2860,Z2860⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R (R Z5604 u32 32) u96 96) u112 112),Z938,Z938⟩,⟨Z1828,Z6826,Z1828,Z1828⟩,⟨(R u113 Z2946 113),Z7356,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4470 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1085,Z6030,Z1085,Z1085⟩,⟨Z2146,(R Z6956 u88 88),Z2146,Z2146⟩,⟨Z3110,(R (R Z7537 u88 88) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z400 u88 88),(R Z4945 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1305 26),(R Z6362 u88 88),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z7094 u88 88),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3270 63),(R Z7710 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,Z6721,Z1496,Z1496⟩,⟨Z2673,(R (R Z7209 u82 82) u88 88),Z2673,Z2673⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z975,(R (R (R Z5710 u32 32) u96 96) u100 100),Z975,Z975⟩,⟨(R Z1918 u102 102),Z6855,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2986,(R (R Z7409 u88 88) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4543 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6106,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2178 108),Z6991,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3154 127),Z7589,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R (R (R Z5011 u32 32) u76 76) u96 96),Z459,Z459⟩,⟨Z1371,Z6446,Z1371,Z1371⟩,⟨(R u113 Z2531 113),(R Z7116 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z7774 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z709,(R Z5314 u87 87),Z709,Z709⟩,⟨Z1536,Z6745,Z1536,Z1536⟩,⟨(R u49 Z2707 49),(R Z7230 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4070 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R (R (R Z5739 u32 32) u96 96) u112 112),Z1004,Z1004⟩,⟨(R u104 Z2009 104),Z6893,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3023 63),Z7467,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z285,Z4781,Z285,Z285⟩,⟨Z1201,Z6166,Z1201,Z1201⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R Z7039 u82 82) u88 88),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3210,(R Z7632 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5141 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1402,Z6532,Z1402,Z1402⟩,⟨(R u49 Z2550 49),(R Z7143 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3446⟩,⟨⟨(R u79 Z742 79),(R (R Z5372 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6765 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2775,(R Z7257 u82 82),Z2775,Z2775⟩,Z3706⟩⟩,⟨⟨⟨Z150,(R (R Z4270 u32 32) u96 96),Z150,Z150⟩,⟨Z1058,Z5915,Z1058,Z1058⟩,⟨Z2108,(R Z6916 u82 82),Z2108,Z2108⟩,⟨Z3075,(R Z7511 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4854 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),(R (R Z6226 u82 82) u118 118),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u110 Z2381 110),Z7067,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3250 127),Z7664,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z590 u44 44),Z5201,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1464,Z6598,Z1464,Z1464⟩,⟨(R u113 Z2623 113),(R Z7185 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3506⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5456 u32 32) u87 87) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,(R Z6797 u88 88),Z1770,Z1770⟩,⟨(R Z2882 u40 40),(R Z7308 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z5650,Z952,Z952⟩,⟨(R (R Z1843 u40 40) u44 44),Z6830,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2955 113),(R Z7368 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R (R (R Z4516 u32 32) u96 96) u100 100),Z194,Z194⟩,⟨Z1089,(R Z6046 u88 88),Z1089,Z1089⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6969 u118 118),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u108 Z3114 108),(R (R Z7544 u88 88) u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1310 26),(R Z6390 u88 88),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u49 Z2509 49),Z7098,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z7732 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z692,(R (R Z5263 u32 32) u96 96),Z692,Z692⟩,⟨(R u26 Z1505 26),(R Z6729 u118 118),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2684,(R Z7215 u82 82),Z2684,Z2684⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R (R (R Z5714 u32 32) u96 96) u100 100),Z979,Z979⟩,⟨(R u38 Z1930 38),Z6873,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3002,Z7415,Z3002,Z3002⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4550 u32 32) u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1153,Z6120,Z1153,Z1153⟩,⟨Z2189,Z7000,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z7596,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z5043 u76 76) u112 112),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1381,Z6456,Z1381,Z1381⟩,⟨(R u113 Z2535 113),Z7120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7795,Z3359,Z3359⟩⟩,⟨⟨Z714,(R Z5342 u100 100),Z714,Z714⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6749 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2743 113),(R Z7238 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4146 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5744 u32 32) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2066 104),(R Z6901 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3037 63),(R Z7489 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4795 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1208 u32 32),(R (R Z6178 u82 82) u88 88),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,(R Z7043 u82 82),Z2295,Z2295⟩,⟨(R u110 Z3219 110),(R Z7641 u118 118),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5145 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1409 26),Z6538,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2575 113),Z7151,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3456⟩,⟨⟨(R u79 Z747 79),Z5396,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6776,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7264 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩⟩,⟨⟨⟨Z159,(R Z4276 u100 100),Z159,Z159⟩,⟨(R Z1071 u87 87),(R Z5962 u82 82),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2113,Z6935,Z2113,Z2113⟩,⟨(R Z3094 u44 44),(R Z7519 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4858 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1293 26),Z6246,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),Z7079,(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7685 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z620 15),Z5205,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1471,Z6628,Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R Z7190 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3525⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R (R Z5460 u32 32) u87 87) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1787,(R Z6805 u88 88),Z1787,Z1787⟩,⟨(R u104 Z2891 104),(R Z7312 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5659 u32 32) u96 96) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z1874 38),Z6838,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2965,Z7396,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4530 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1093,Z6058,Z1093,Z1093⟩,⟨(R u108 Z2166 108),Z6974,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3119,(R (R Z7564 u88 88) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6404,Z1343,Z1343⟩,⟨(R u49 Z2518 49),(R Z7105 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,Z7745,Z3319,Z3319⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z5267 u32 32) u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1509,Z6733,Z1509,Z1509⟩,⟨(R Z2694 u100 100),(R Z7219 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R (R Z5726 u32 32) u96 96),Z983,Z983⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6884 u82 82),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3012,(R Z7442 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u38 Z263 38),(R Z4735 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1185,Z6128,Z1185,Z1185⟩,⟨(R u108 Z2218 108),Z7013,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3195,Z7606,Z3195,Z3195⟩⟩,⟨⟨Z492,(R (R Z5077 u32 32) u96 96),Z492,Z492⟩,⟨Z1389,Z6482,Z1389,Z1389⟩,⟨Z2541,Z7127,Z2541,Z2541⟩,⟨Z3394,(R Z7815 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z718,(R (R (R Z5363 u32 32) u96 96) u100 100),Z718,Z718⟩,⟨Z1553,(R Z6753 u82 82),Z1553,Z1553⟩,⟨(R u38 Z2756 38),(R (R Z7246 u82 82) u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4191,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5748 u32 32) u96 96) u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6905 u82 82),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3051 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4807 u87 87),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1274,(R Z6188 u82 82),Z1274,Z1274⟩,⟨(R u110 Z2327 110),(R (R Z7051 u82 82) u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3233 63),Z7646,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5174 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6563 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z7172 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3488⟩,⟨⟨(R u79 Z751 79),Z5415,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,Z6783,Z1736,Z1736⟩,⟨(R u127 Z2846 127),(R Z7271 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨Z164,Z4292,Z164,Z164⟩,⟨Z1076,Z5982,Z1076,Z1076⟩,⟨Z2128,(R Z6944 u118 118),Z2128,Z2128⟩,⟨Z3099,(R Z7523 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4917 u76 76) u112 112),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 Z1297 26),Z6302,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7083 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7689,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z643,(R Z5210 u87 87),Z643,Z643⟩,⟨Z1481,(R Z6710 u118 118),Z1481,Z1481⟩,⟨Z2664,(R Z7199 u82 82),Z2664,Z2664⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5469 u87 87) u100 100) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z6812,Z1808,Z1808⟩,⟨(R u49 Z2917 49),Z7322,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5601 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1815 u100 100),Z6820,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2932 49),(R Z7351 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z179,(R (R (R Z4328 u32 32) u87 87) u96 96),Z179,Z179⟩,⟨Z1081,Z6006,Z1081,Z1081⟩,⟨Z2136,(R Z6949 u88 88),Z2136,Z2136⟩,⟨(R u108 Z3107 108),(R Z7531 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1302 26),Z6346,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7089 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7703 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5239,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,(R Z6717 u88 88),Z1493,Z1493⟩,⟨Z2670,(R (R Z7205 u82 82) u88 88),Z2670,Z2670⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z972,(R Z5683 u112 112),Z972,Z972⟩,⟨Z1911,(R Z6846 u118 118),Z1911,Z1911⟩,⟨(R u26 Z2981 26),(R Z7401 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4540 u32 32) u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6098,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6984,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u127 Z3151 127),Z7577,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,Z6414,Z1366,Z1366⟩,⟨(R u113 Z2528 113),Z7110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z7767,Z3328,Z3328⟩⟩,⟨⟨(R u110 Z706 110),(R Z5308 u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1520,Z6738,Z1520,Z1520⟩,⟨(R Z2699 u100 100),(R Z7227 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4008 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,(R (R Z5735 u32 32) u96 96),Z988,Z988⟩,⟨(R u104 Z2004 104),Z6890,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3017 u90 90),(R Z7459 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z276,Z4768,Z276,Z276⟩,⟨Z1194,Z6146,Z1194,Z1194⟩,⟨Z2241,(R Z7036 u118 118),Z2241,Z2241⟩,⟨(R Z3202 u46 46),Z7622,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5127 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1396 26),Z6494,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2547 49),Z7136,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z7852 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5369 u32 32) u96 96) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6761 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2769 38),(R Z7254 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3701⟩⟩,⟨⟨⟨Z141,(R Z4256 u87 87),Z141,Z141⟩,⟨Z1046,(R (R Z5764 u100 100) u112 112),Z1046,Z1046⟩,⟨Z2104,(R Z6911 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z7504 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4851 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z6202 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2341,Z7058,Z2341,Z2341⟩,⟨(R u63 Z3247 63),Z7657,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5197 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6593 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2619,(R Z7177 u82 82),Z2619,Z2619⟩,Z3498⟩,⟨⟨(R u15 Z759 15),(R (R Z5450 u87 87) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1762 u100 100),(R Z6794 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2872,(R Z7293 u88 88),Z2872,Z2872⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5605 u32 32) u96 96),Z940,Z940⟩,⟨Z1834,(R Z6827 u118 118),Z1834,Z1834⟩,⟨(R u113 Z2947 113),Z7359,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4472 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1086,Z6032,Z1086,Z1086⟩,⟨Z2156,(R (R Z6957 u88 88) u118 118),Z2156,Z2156⟩,⟨(R u108 Z3111 108),(R Z7538 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z406,(R Z4946 u76 76),Z406,Z406⟩,⟨(R u26 Z1306 26),(R Z6366 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2477 u44 44) u46 46),Z7095,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3272 63),Z7720,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5260 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,Z6722,Z1497,Z1497⟩,⟨Z2678,(R (R Z7212 u82 82) u88 88),Z2678,Z2678⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R (R (R Z5711 u32 32) u96 96) u100 100),Z976,Z976⟩,⟨(R Z1919 u102 102),Z6860,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2992,(R Z7410 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4544 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1127 u82 82) u118 118),Z6110,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u110 Z2179 110),Z6992,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3162 127),Z7591,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1375,Z6448,Z1375,Z1375⟩,⟨(R u113 Z2532 113),Z7117,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z7775,Z3352,Z3352⟩⟩,⟨⟨Z711,(R (R (R Z5316 u32 32) u87 87) u96 96),Z711,Z711⟩,⟨Z1546,(R Z6746 u118 118),Z1546,Z1546⟩,⟨(R u49 Z2719 49),(R Z7235 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R (R Z5741 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u104 Z2010 104),Z6898,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3024 63),(R Z7486 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z287,Z4786,Z287,Z287⟩,⟨(R Z1203 u32 32),Z6168,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z7040 u82 82),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u110 Z3213 110),Z7633,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5142 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1403,Z6533,Z1403,Z1403⟩,⟨(R u49 Z2551 49),Z7144,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3452⟩,⟨⟨(R u79 Z743 79),(R (R Z5378 u100 100) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6767,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R Z7259 u82 82),Z2806,Z2806⟩,Z3710⟩⟩,⟨⟨⟨Z152,(R (R Z4271 u32 32) u96 96),Z152,Z152⟩,⟨Z1059,Z5951,Z1059,Z1059⟩,⟨Z2109,Z6929,Z2109,Z2109⟩,⟨Z3086,(R Z7512 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4855 u32 32) u96 96) u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1290 26),(R Z6230 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u110 Z2384 110),Z7071,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3251 127),(R Z7665 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z591 u44 44),Z5202,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1468,Z6618,Z1468,Z1468⟩,⟨(R u113 Z2624 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5457 u32 32) u87 87) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1771,(R Z6798 u88 88),Z1771,Z1771⟩,⟨(R Z2883 u40 40),(R Z7309 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,(R (R (R Z5653 u32 32) u96 96) u100 100),Z953,Z953⟩,⟨(R (R Z1844 u40 40) u44 44),Z6831,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2956 113),Z7369,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4522 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1090,Z6050,Z1090,Z1090⟩,⟨(R u110 (R u108 Z2163 108) 110),Z6970,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨Z3115,(R Z7545 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4987 u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1312 26),(R (R Z6394 u88 88) u118 118),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u49 Z2510 49),Z7099,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7733,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z693 u46 46),(R (R (R Z5264 u32 32) u96 96) u112 112),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u26 Z1506 26),Z6730,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2686,(R Z7216 u82 82),Z2686,Z2686⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R (R (R Z5715 u32 32) u96 96) u100 100),Z980,Z980⟩,⟨(R u38 Z1931 38),(R Z6881 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3003,Z7422,Z3003,Z3003⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4552 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1154,Z6122,Z1154,Z1154⟩,⟨(R Z2212 u44 44),Z7006,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z7597,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z5054 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1382,Z6458,Z1382,Z1382⟩,⟨(R u113 Z2537 113),Z7122,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R Z7796 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u110 Z715 110),Z5346,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1550 u96 96),(R (R Z6750 u82 82) u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2744 113),(R Z7239 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4148 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5745 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R Z6902 u82 82),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3045 127),(R Z7490 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4797,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1235,(R Z6182 u82 82),Z1235,Z1235⟩,⟨(R Z2318 u46 46),(R Z7044 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3222 110),Z7642,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5146 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1410 26),Z6558,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7161 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3458⟩,⟨⟨(R u79 Z748 79),Z5407,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6777 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7266 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩⟩,⟨⟨⟨Z160,Z4282,Z160,Z160⟩,⟨(R Z1072 u87 87),Z5970,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2115,Z6936,Z2115,Z2115⟩,⟨(R Z3095 u44 44),(R (R Z7520 u88 88) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4864 u100 100) u112 112),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1294 26),Z6290,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z7080 u118 118),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u127 Z3256 127),Z7686,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5206,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R Z6666 u118 118),Z1478,Z1478⟩,⟨(R u113 Z2635 113),(R Z7191 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5461 u32 32) u87 87) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1788,Z6806,Z1788,Z1788⟩,⟨(R u104 Z2902 104),(R Z7317 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R (R Z5660 u32 32) u96 96),Z967,Z967⟩,⟨(R u38 Z1879 38),Z6839,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u26 Z2969 26),(R Z7397 u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4532 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1094,Z6062,Z1094,Z1094⟩,⟨(R u110 Z2167 110),Z6979,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3124,(R Z7565 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z6406,Z1356,Z1356⟩,⟨(R u49 Z2524 49),Z7106,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7746 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z697 u46 46),(R Z5269 u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1510,(R Z6734 u88 88),Z1510,Z1510⟩,⟨Z2695,(R Z7221 u82 82),Z2695,Z2695⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3985,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z984,(R (R (R Z5728 u32 32) u96 96) u112 112),Z984,Z984⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6886,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R Z3013 u90 90),Z7444,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z265 38),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1186,Z6130,Z1186,Z1186⟩,⟨(R u108 Z2219 108),Z7015,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3198 u46 46),Z7609,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z503,(R (R (R Z5091 u32 32) u87 87) u96 96),Z503,Z503⟩,⟨Z1390,(R Z6486 u118 118),Z1390,Z1390⟩,⟨(R u49 Z2542 49),Z7128,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z7816,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5365 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2761 38),(R Z7247 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4210 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5749 u32 32) u96 96) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6906 u82 82),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3056 127),(R Z7500 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4827 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,(R Z6190 u82 82),Z1277,Z1277⟩,⟨(R u110 Z2328 110),(R Z7052 u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3234 63),Z7649,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5179 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6566,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7173 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3489⟩,⟨⟨(R u79 Z752 79),Z5417,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1758,Z6785,Z1758,Z1758⟩,⟨(R u127 Z2849 127),(R (R Z7281 u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨Z165,Z4294,Z165,Z165⟩,⟨Z1077,Z5986,Z1077,Z1077⟩,⟨Z2130,Z6945,Z2130,Z2130⟩,⟨(R u108 Z3100 108),(R Z7525 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z380,(R Z4921 u76 76),Z380,Z380⟩,⟨(R u26 Z1298 26),Z6306,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7084 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7694,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5211 u32 32) u87 87) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,(R Z6712 u118 118),Z1482,Z1482⟩,⟨Z2665,(R (R Z7200 u82 82) u118 118),Z2665,Z2665⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5492 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,(R Z6816 u118 118),Z1809,Z1809⟩,⟨(R u49 Z2920 49),Z7331,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34391 ok34391)
