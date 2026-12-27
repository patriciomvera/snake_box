import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s8953 : Store4 := (node (node (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 1573038) (lf 11677728814) (lf 1573038) (lf 1573038)) (node (lf 51132458639373) (lf 122610311200788) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905775456473) (lf 101160036270122) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 13825064984) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 13422461000) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 4563501064) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657969217) (lf 101162854940728) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280076) (lf 136347495825432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 927843783054671916) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 14495678476) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 6509830169) (lf 864776895462899740) (lf 6509830169) (lf 6509830169)) (node (lf 14362984647) (lf 1116992771199991862) (lf 14362984647) (lf 14362984647)) (node (lf 7584211023) (lf 101158828195860) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 1188989885118226438) (lf 9664036880) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12550856883) (lf 12214599734) (lf 12550856883) (lf 12550856883)) (node (lf 122059683840142) (lf 14965882948) (lf 122059683840142) (lf 122059683840142)) (node (lf 136904835801273) (lf 4966613034) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1243039678253408274) (lf 917528) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 16711688377) (lf 786508) (lf 16711688377) (lf 16711688377)) (node (lf 135804116164807) (lf 101158828015624) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018049) (lf 127550328700988) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 10469769244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 105558217064492) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827023) (lf 945857082320945164) (lf 1827023) (lf 1827023)) (lf 3522881)) (node (node (lf 12953329821) (lf 9150449837458353291292) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 864793390553235514) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679251) (lf 101159633616916) (lf 7852679251) (lf 7852679251)) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 85768349646872) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 12483035194) (lf 1499191) (lf 1499191)) (node (lf 1638544) (lf 122610311200842) (lf 1638544) (lf 1638544)) (node (lf 2105565) (lf 1044943972181000234) (lf 2105565) (lf 2105565))) (node (node (lf 5838675991) (lf 100062001020952) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 917588) (lf 35738222026797) (lf 35738222026797)) (node (lf 136354006221000) (lf 14495858696) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293449) (lf 127550328750148) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 85768349777948) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 1116998268757737516) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 14496071692) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 10847144912192639614982) (lf 13422362668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906183) (lf 1116998268758130752) (lf 128107668906183) (lf 128107668906183)) (node (lf 1675403390463279188) (lf 1044936275599491092) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 3441009))) (node (node (node (lf 5301739535) (lf 12482723864) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 12885590080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14631485651) (lf 122610312216668) (lf 14631485651) (lf 14631485651)) (node (lf 8658034801) (lf 7785234474) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 105560632983576) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 16643981408) (lf 532543) (lf 532543)) (node (lf 53332555702301) (lf 14496006152) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326229) (lf 1044956066809086020) (lf 3326229) (lf 3326229))) (node (node (lf 2214830105) (lf 7600896313666168111132) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 864791190456238134) (lf 1630279) (lf 1630279)) (node (lf 2031849) (lf 127550328750092) (lf 2031849) (lf 2031849)) (lf 3490127)) (node (node (lf 33538124898317) (lf 786476) (lf 33538124898317) (lf 33538124898317)) (node (lf 12175202411205714526218) (lf 14965882892) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130743) (lf 118761349333012) (lf 16712130743) (lf 16712130743)) (lf 3539313)))) (node (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 1425552) (lf 11677859886) (lf 1425552) (lf 1425552)) (node (lf 1695823) (lf 127558314950676) (lf 1695823) (lf 1695823)) (node (lf 136905775325369) (lf 118759604289578) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187983) (lf 688152) (lf 1187983) (lf 1187983)) (node (lf 66524816023577) (lf 13422559304) (lf 66524816023577) (lf 66524816023577)) (node (lf 12618104422856248573974) (lf 108856348868616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8657838145) (lf 945857084602859576) (lf 8657838145) (lf 8657838145))) (node (node (lf 10738704538) (lf 10469343260) (lf 10738704538) (lf 10738704538)) (node (lf 1564855) (lf 102261024309292) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 4966400012) (lf 778319) (lf 778319)) (lf 3424567)) (node (node (lf 6509830161) (lf 7600923335263932383260) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 864793388137316410) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 4966400020) (lf 7584210991) (lf 7584210991)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 79170474967056) (lf 2885787659) (lf 2885787659)) (node (lf 12483739827) (lf 12214730806) (lf 12483739827) (lf 12483739827)) (node (lf 13893181585) (lf 122610311200836) (lf 13893181585) (lf 13893181585)) (node (lf 1153058410315186360) (lf 14496071722) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1243039678521843730) (lf 16643981336) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12752216242) (lf 13825212494) (lf 12752216242) (lf 12752216242)) (node (lf 136354006221000) (lf 4563746824) (lf 136354006221000) (lf 136354006221000)) (node (lf 3285391) (lf 1044943972181000252) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 10469900316) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 927847081589604396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450695200) (lf 118759604289548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3547567)) (node (node (lf 12953329809) (lf 85767544733724) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 9150449853951027707962) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 101160036270100) (lf 7852679219) (lf 7852679219)) (lf 3539297))) (node (node (node (lf 42334217707533) (lf 360472) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 12483166266) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14631485651) (lf 127558314950730) (lf 14631485651) (lf 14631485651)) (node (lf 2097372) (lf 115454224449578) (lf 2097372) (lf 2097372))) (node (node (lf 31337759285257) (lf 100063074762776) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 16643981396) (lf 35738222026781) (lf 35738222026781)) (node (lf 16644776136) (lf 127550328487944) (lf 16644776136) (lf 16644776136)) (node (lf 3326221) (lf 118761349333060) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 85769423519772) (lf 1269911) (lf 1269911)) (node (lf 11953940561512800755778) (lf 109957605818412) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274535) (lf 127550328700940) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 12215238823) (lf 13825065004) (lf 12215238823) (lf 12215238823)) (node (lf 15638143177) (lf 122610311200776) (lf 15638143177) (lf 15638143177)) (node (lf 8121147479) (lf 101162854842388) (lf 8121147479) (lf 8121147479)) (lf 3457393))) (node (node (node (lf 5301985295) (lf 12885426200) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 12885688384) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 127558315868264) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658034785) (lf 127557845188650) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 109956800512024) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 16643981424) (lf 516151) (lf 516151)) (node (lf 14832853149) (lf 127550328635400) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 120960775323722) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 837755299040804892) (lf 4362346525) (lf 4362346525)) (node (lf 118211393167559) (lf 864791191529979958) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908936) (lf 120960775323660) (lf 1908936) (lf 1908936)) (lf 3424599)) (node (node (lf 11142328850567594852366) (lf 917548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458688581) (lf 122610311200780) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577650871) (lf 14496464916) (lf 16577650871) (lf 16577650871)) (lf 3277173)))) (node (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 1573008) (lf 136351119769646) (lf 1573008) (lf 1573008)) (node (lf 12322920488879339945998) (lf 105014500868134) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303956185305) (lf 4966547498) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422724115) (lf 14630469656) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 688204) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 14495612936) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105593) (lf 108856349327420) (lf 2105593) (lf 2105593))) (node (node (lf 14765236378) (lf 113260167282716) (lf 14765236378) (lf 14765236378)) (node (lf 1564847) (lf 102262098051116) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 101159096745996) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 6510092321) (lf 864776896805077020) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 7600923351756606799930) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 14495858708) (lf 7449731119) (lf 7449731119)) (lf 3473761))) (node (node (node (lf 5033271307) (lf 10469212184) (lf 5033271307) (lf 5033271307)) (node (lf 1515699) (lf 136351656640566) (lf 1515699) (lf 1515699)) (node (lf 1687752) (lf 127558314950724) (lf 1687752) (lf 1687752)) (node (lf 1121531562716496056) (lf 127550328700970) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1243039678521868309) (lf 109955994976280) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 104466155454618) (lf 13825343566) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564376776) (lf 108856349114376) (lf 14564376776) (lf 14564376776)) (node (lf 3178761) (lf 127557845188668) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 85767007600668) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 105559559241772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585337444088922144) (lf 101162854842380) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178821)) (node (node (lf 319523) (lf 11677319212) (lf 319523) (lf 319523)) (node (lf 14564270279) (lf 9150512907644345892928) (lf 14564270279) (lf 14564270279)) (node (lf 13724918087124272316500) (lf 945857082320945172) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 11677319192) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 1753299) (lf 1004423677276291154) (lf 1753299) (lf 1753299)) (node (lf 2105591) (lf 14496120874) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 927847081589604376) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 14630518874) (lf 33539064438813) (lf 33539064438813)) (node (lf 122060556427418) (lf 4563894280) (lf 122060556427418) (lf 122060556427418)) (node (lf 3277077) (lf 120960775323716) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 1116978477548273692) (lf 1564827) (lf 1564827)) (node (lf 11953940565910847266882) (lf 109958679560236) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6912794663) (lf 1044943972181000204) (lf 6912794663) (lf 6912794663)) (lf 3162443)) (node (node (lf 1491111) (lf 688172) (lf 1491111) (lf 1491111)) (node (lf 127557845983430) (lf 105014500835340) (lf 127557845983430) (lf 127557845983430)) (node (lf 8121147447) (lf 14496006164) (lf 8121147447) (lf 8121147447)) (lf 3482023))) (node (node (node (lf 13892722831) (lf 13422362648) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558553) (lf 12885819456) (lf 35737953558553) (lf 35737953558553)) (node (lf 46734814781461) (lf 122610311397468) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658034753) (lf 118759604322360) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 1117005965339246616) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 900815587817930796) (lf 516143) (lf 516143)) (node (lf 14832844956) (lf 127557845188616) (lf 14832844956) (lf 14832844956)) (node (lf 3522847) (lf 1044956066809086026) (lf 3522847) (lf 3522847))) (node (node (lf 6509830173) (lf 837755300114546716) (lf 6509830173) (lf 6509830173)) (node (lf 117661570236615) (lf 9150512902146787754038) (lf 117661570236615) (lf 117661570236615)) (node (lf 16644907208) (lf 127557845188620) (lf 16644907208) (lf 16644907208)) (lf 3318163)) (node (node (lf 104465350049934) (lf 16643981356) (lf 104465350049934) (lf 104465350049934)) (node (lf 42336231399437) (lf 127558314950668) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019486902) (lf 91264431505446) (lf 136356019486902) (lf 136356019486902)) (lf 3309941)))) (node (node (node (node (lf 1188963496839159814) (lf 702640712344371216) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339913230) (lf 105014501015590) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956054201) (lf 108856349327402) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570207763) (lf 786456) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 14630469708) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 127550328242184) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105537) (lf 14496071740) (lf 2105537) (lf 2105537))) (node (node (lf 14765260957) (lf 10469670940) (lf 14765260957) (lf 14765260957)) (node (lf 11806492703664705601592) (lf 1116994970222805036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827031) (lf 101159633616908) (lf 1827031) (lf 1827031)) (lf 3506497)) (node (node (lf 10805813393) (lf 864776897878818844) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 864793389479493690) (lf 40136939708425) (lf 40136939708425)) (node (lf 202318730371182) (lf 101159096746004) (lf 202318730371182) (lf 202318730371182)) (lf 3490145))) (node (node (node (lf 5033517067) (lf 864776894657298456) (lf 5033517067) (lf 5033517067)) (node (lf 1507506) (lf 12482936890) (lf 1507506) (lf 1507506)) (node (lf 1687696) (lf 1004423676470984774) (lf 1687696) (lf 1687696)) (node (lf 1153058409375531192) (lf 108856617779242) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3691192343) (lf 927841584031383576) (lf 3691192343) (lf 3691192343)) (node (lf 12752216218) (lf 786516) (lf 12752216218) (lf 12752216218)) (node (lf 16644776150) (lf 4966400008) (lf 16644776150) (lf 16644776150)) (node (lf 3260681) (lf 14496120900) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 927827290380140572) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 105560632983596) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 108856349327372) (lf 7047258181) (lf 7047258181)) (lf 3260741)) (node (node (lf 1368103) (lf 12885426220) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1116998268757999680) (lf 15638012103) (lf 15638012103)) (node (lf 13724918087124272316500) (lf 118759604289556) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3375473))) (node (node (node (lf 9887797121270329483274) (lf 12214255640) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 135801968418983) (lf 113262583201856) (lf 135801968418983) (lf 135801968418983)) (node (lf 1786067) (lf 1044957723190165586) (lf 1786067) (lf 1786067)) (node (lf 140753998954686) (lf 127550328750122) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 3959660571) (lf 105559559241752) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 917600) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555817045) (lf 108856349261832) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293461) (lf 14496464964) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 837755297698627612) (lf 1826971) (lf 1826971)) (node (lf 11953940565911115702338) (lf 7600923349557583544374) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 66528037642313) (lf 14496120844) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)) (node (node (lf 32438747504683) (lf 14362001452) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 14965833740) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130775) (lf 14496071700) (lf 16712130775) (lf 16712130775)) (lf 3506545))) (node (node (node (lf 13892968591) (lf 622616) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327135158293) (lf 127558315049064) (lf 64327135158293) (lf 64327135158293)) (node (lf 8657969249) (lf 945857082321043512) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 136347495694360) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 102259682132012) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 101158828015628) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 118761349611602) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 9150422815860589019164) (lf 4362346521) (lf 4362346521)) (node (lf 14362935495) (lf 1116992771199860790) (lf 14362935495) (lf 14362935495)) (node (lf 16644907208) (lf 1044956066809085964) (lf 16644907208) (lf 16644907208)) (lf 3375457)) (node (node (lf 12953444497) (lf 113261375242286) (lf 12953444497) (lf 12953444497)) (node (lf 51132458688525) (lf 105014500835348) (lf 51132458688525) (lf 51132458688525)) (node (lf 2039929) (lf 97861501337642) (lf 2039929) (lf 2039929)) (lf 3449251)))))
set_option maxRecDepth 524288 in
private def p8953 : Prog := (q (q (ReplayFast.packedGroup 6 0x3740604073826e01cc019807906c9007e00f807c8097030402580ae8197008c0d480d7019603740414081828201d2011c0850046020209ec15d007204f2011c02300f905560348084829301a41064123864a0ce403c8330819b033409181e8828b06940c9404f8082043a021c04f008502f60b180bc823f05ec01b4027823e009a050c29b0572028c113406d80da0282098c0b1016e095a093c39d069601e41c14045852a011415140e9824e04c2063c0e9018e03ac0e54141834a030a074c34f06a603a4190412d826605dc09640a185b20284177413783c20c92092c183030e0172050c0a1046d048e13380b505d1039609180e502820cb2072c0e501ce0cca05dc14901760e9208bc35d02ea0d42080c17d00b901ce019837480df01bc039809700b902ee1d580eb066d02760b2817301750226176809d05b9014e0ae811680a302240294025824200940dc80d4806f014401b40ff80a20602061c051018503ee02881c080bb065c028c0fb00a2017207dc0fb0552051407d82a5026e0a9a07dc10101f603fc17b41018612040417c4053814a049402940278066009a032c0a300c90536078815a8257068c0a64125832a04ac05640df824a037a0a4c149066a03a41d4414981ce039419d40d582a203520a3c1a503150506075839082130ee41a980ff0761040e081810e803b007408440a7814e056209cc1b702720ebc07f8350827303ec080835680070554001411d84aa0edc1bd811d077d025604a80748257012c065406980d2030208dc16103910376026807c8083007c08440378322065a016c037027202d400a80408053097c016400584e208240028212804f05a40138028817705941204049817600bc02440d7835201ac06540cf83b2046a02ec30b00ba0374179405d819e0c2c02e831101fa0bea067c14906150176185812b01ae053c067831d00ba073c0a0812b01ae0c2c0a7814702de05fc097831882570c441858149028e0bec18e815100ba063c0e7814102de05fc18c80f30255052618e81210601037607181470292039c06e830e80bb05a40f3831480830174020403d807a02b2061c0c302f2065a0bbc1770315048e1c3838d01d20caa022c1a3008900c6018812280c7067c03140d181a20a8205cc161017103461598157056101960ce804580ca011205cc1a101a202e20dbc3b506b603f41dd41b5859206dc126405b836a016a0f9c29b049202dc13c41ed80ba018410640c786460394193400f801e031a0f4c0cd059d076e03580c082370da41b9811b06d907660ec8121023a0e8a0ecc3a1023e0e7a04fc09f045d016e0ec826480b3016c02c41d985ce02d4166419b81420b5a05ec19f00c202f202cc19b00b106de05980b7057d046605a82e2819b06dc12980b104b901b608c806d014608c2022c0cd0089072e07383548393067c05e41b5836a096c0588250836f02dc05982c4836b02dc05982c280b7066c02f805b042101b608c82de8007000c036414d80ca0532029c08900a602b20d5c0fb02020d620b9c233013e08e20b2c17302c9066e032805d00c2083a04cc3ad074e03ac19c4059846e0164132405380a602620bac0eb064900ee01d811681f304ec07c417381460274170412382e6048a0b6c19f0299041e0cd80610299019e033804281ef006c07b4057829e015a049c1750125006600c8161020d046604f809d047d015e07580ce80a3014402b8043028a04f206bc0d7061a0c4c07e82fc81af0c3418f81ab01ae05fc100831a81af0c7c08c816902a2035c0e7814102d904660a3814502320c5a0d5c1210605063e07e80d6826b006c09a41898356073a0aec03d015d054e0c4815c828700fc0da410582a60412062c0c5017e0202003c0010066001a039c14301860314039416585e2028416d414385ea0c1c0a1804f00aa0bfc021803f0485050e03c8304805300a40db816e80c7018c0a64105800201b201cc039015d03de07b8165020904d60b28070817b02f40b340d181a2059a07cc03b026903260d080c881a701940d180c9019b071c023814c808301040c780cc81a307240fc40bd829a011c0fb407b842e080a038c0bd00f501b60368070818f034407c40b98172031a067c0cf01a5035e06780d6820b050c0824049839601220e4c1cb039107160f481d8836707140d941d783ea07ca0dec1ff03b5052e10281d6828307b40fd4049837a0122091c1410245041e0a18106819b04fc0a540c1817e0332022c1a3008901f6062807c8157030405540998186026209ac1450269097e0dc80d4838707fc0e141b7836e07f206ac0cf01a9095612a811f02360dda12ac37902420eca0a6c13f0299085e12a821b013e085a12ac0a301420a1a101c203045507760ee826904be02c412a41dd83ba0b4405982c6815b03040564203853e02741464201828e04ba0f3c145028e044a0eec0b5016e0baa066c1a7019906c60ee81b0815f030405741e1869600cc1a041d183ba07420dbc1dd036d06e60e981c5037107060d28196812702ec0494045817201120ddc2050381063e0f082030375032e05f80cc808f07a40f3404580ca032a015c0450096011a012c121004a00aa0c6c18f032a06320d5c1ab03f605c20dac11f004e00aa0c2c1ed036906060c08185032d04260a4810883ab08040ea41bf840206fa064c0b90191) (ReplayFast.packedGroup 5 0x3e4112402983ca075c110802782c2013a012c229055a018408381df03d606ec1148283003604d403b828b027e01240468293006a02b200fc0310391007600e801f0455007600f807f05760ae405e8284802b043400f815f004e069c00a807f017e017400e80290252009409b811d01a100a600f806b0182069c0374027803e04ca012c2d3045a0b5405e82bc803f02a406b401580fe027c0ad808900a201ac06080bf002a028c01b4015834e064a004c00301a6028403e40038006086a003c0950045000e14e801f05350006197836300060e04046839906fe00040fe816b071205440908170800300941be8001004206c40e88395000e0e5c00480eb0711001e02a838f0712039c09080d480070e641b1802506fa008400381af030a026c0478343002a0e540488002802b0e140a180150725000e012837d0042001c0d681bf020a000c1cb814d071d00961c283430712009c053839706c603ac01f8399004a02341bf402786860e241c0800506c600fc0138029072e00ce079815a80530d8c019814f005204841cc402781c603ac0138396814f029c03a4027813600140af836302fe0e640a880270726037c1c780e706c600cc090823a817305e40a340b581e6001202ac0f102a5010e02a8042816701fc04fc26d04f6084c05e8278813301cc088401380260262016c11b013d004e00980cd03ba055c01640af819a027c08d805a813f027c05782590162098a057c0b5016e0b92051c12501d100b601681ab0211027e165824f01660b02044c0bb01ca01e4063408182a2062203ec2ab01720ada039c04101520212037c0bf014a0402031c09f0469013604480a30335012e06e824a8027004c0da404182b2012c0208085017e069c052806e8023004413a404181da043c02080828097023c04281a700960304045804d00c6020a037c0f5021e036c080406380de01f2027c19902cd00c60b1816104fd00b61dc835f01fa0ef200fc29700c2046a00cc075003d0056029808a802704c408c82608023004400a8013040d0046135801104150016027818d005a0194027802d04f609f400c827102ae0cf40ed80048033076c016827b042609e4027820900c6078c0ef81bd029603d406c8031003209dc06d827280cb09e4109827d00ca09ba027c159009e0204011404f83b6020c0ad80ef009d00b60168081019600b60ac80af005a03140288073043a03d403a810b043e038408f813880a3045c04c8123026e01e4075838a805b02140578073045208ac113819900ea014410c821f005a0522039c12700e6048a09bc35d075a01e41cd40af815e076c01140dd82360912057c083010a)) (q (ReplayFast.packedGroup 4 0x8e01480cf0076019a008c011027601a40428113019e00a2010c01b032204b2008c115019e00a4008401b82b603cc007400d800a038c09980e30019005e03681c90139003e003800480030da4000803306dd000619f832906e20dac07e8057039a074c0ea81b306c20d9c03c800f0002040a005c00b0136005c05c80690035005e00b809b0169005e005809b001b056c0c681a50259002e005809b001a00ac0138097011d003604d80690045002e04d806900f500060108017001600340004029805209d401780b70162091c01c828e805f0abc111805f056203240e38047025500a600a8298804f031401b4025818a03fa00fc007011d007602680630479004e090801c800f0264009802b008600dc00a80068027004c039810b002a023405580c50046025407d8059015e0022009c08d0156007c04c815b018a00540118095006e03ec0998012803f026404d80150089007604080d4803701d40114015803e0adc00a80a503b5005600f822703b6026c00f801d01660054085807f00620aac14082a90512006c017804f03e207dc0f781c3038a06ec04980f700e2021c15a8077007a0a4200fc01d004e018403f8015021602cc0ed80a5003e0092013c07f002a042c059801d03b60294012802902da088401381f7038a087c10a81ed01ee) (ReplayFast.packedGroup 3 0x3000a0004005400580020212001c1110003001c0008005026600940d28007025a00060038001028a001c000810b03b600240018065016e00ac02c804b03e5002e02080830016069c0618018801700540874001801e03cc085813d000202e400f40018002002c0ed8059025e00340bd8026801b027400b816100390006002800d00460002006c15500030044006801b0026000200dc021003606440168029008100b60bb8114805300441a2802103b60164029805b019a042c0164013869a0d1c1a4816900250046008813d004e05ec00fc08b003d)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok8953 : (runProg 5 (evenMask 217) (s8953,get4 s8953 0) p8953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h102 h104 h106 h112 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u118 (R u88 (R u82 Z1115 82) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u117 := (R (R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118) u120 120)
  have u126 := (R (R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118) u120 120)
  have u125 := (R u127 (R u126 (R u117 Z3152 117) 126) 127)
  have u62 := (R u126 Z3177 126)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u115 := (R u117 (R u113 Z2530 113) 117)
  have u121 := (R u117 (R u113 Z2534 113) 117)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u118 (R u117 (R u113 Z2727 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2732 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2733 113) 117) 118)
  have good : Claims4 f s8953 := ⟨⟨⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R (R Z5218 u20 20) u84 84) u112 112),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨Z1942,(R Z6156 u74 74),Z1942,Z1942⟩,⟨Z3105,(R (R Z7426 u85 85) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z353,(R (R (R Z4929 u20 20) u76 76) u84 84),Z353,Z353⟩,⟨Z1404,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1404,Z1404⟩,⟨Z2156,(R (R (R Z6721 u68 68) u70 70) u98 98),Z2156,Z2156⟩,⟨(R u63 Z3273 63),(R (R Z7651 u98 98) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z695,(R (R Z5054 u76 76) u120 120),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5355 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6896 u44 44) u70 70) u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536⟩,⟨⟨(R u15 Z765 15),(R Z5139 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z5650 u120 120),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u63 Z2814 63),(R (R Z7070 u74 74) u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R (R (R Z4768 u20 20) u84 84) u86 86),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u90 Z1262 90),(R (R (R Z5243 u20 20) u84 84) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z6540 u98 98) u101 101),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3117,(R (R (R Z7445 u85 85) u98 98) u101 101),Z3117,Z3117⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),(R (R Z483 u2 2) u26 26),(R (R Z483 u2 2) u26 26)⟩,⟨(R u90 Z1433 90),(R (R (R (R Z5281 u20 20) u84 84) u102 102) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2229,(R (R Z6736 u68 68) u74 74),Z2229,Z2229⟩,⟨(R u127 Z3297 127),(R (R Z7694 u94 94) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1630 u24 24),(R (R Z5364 u86 86) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6976 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3619⟩,⟨⟨(R u79 Z787 79),Z5146,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1828,(R Z5660 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2920 49),(R (R Z7108 u74 74) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩⟩,⟨⟨⟨Z261,(R (R Z4917 u76 76) u112 112),Z261,Z261⟩,⟨Z1341,(R (R (R Z5254 u20 20) u84 84) u112 112),Z1341,Z1341⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R Z6616 u101 101),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,⟨(R u126 (R u118 Z3217 118) 126),(R Z7458 u85 85),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4987 u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),Z1502,Z1502⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R (R Z6788 u44 44) u68 68) u85 85),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3357,(R (R Z7745 u98 98) u101 101),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5084 u86 86) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3639⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5198 u20 20) u84 84) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1852,(R Z5750 u120 120),Z1852,Z1852⟩,⟨(R (R Z2990 u26 26) u62 62),(R Z7115 u74 74),(R (R Z2990 u26 26) u62 62),(R (R Z2990 u26 26) u62 62)⟩,Z3828⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1390,Z1390⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6676 u44 44),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u63 Z3269 63),(R (R (R Z7467 u85 85) u101 101) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5009 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5308 u20 20) u84 84) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2363,(R (R (R Z6834 u44 44) u68 68) u94 94),Z2363,Z2363⟩,⟨Z3420,(R Z7763 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z759 15),Z5130,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z5604 u112 112),Z1765,Z1765⟩,⟨(R (R (R (R Z2695 u84 84) u114 114) u115 115) u120 120),(R (R Z7013 u70 70) u101 101),(R (R (R (R Z2695 u84 84) u114 114) u115 115) u120 120),(R (R (R (R Z2695 u84 84) u114 114) u115 115) u120 120)⟩,Z3686⟩,⟨⟨Z1084,(R (R (R (R Z5204 u20 20) u84 84) u86 86) u112 112),Z1084,Z1084⟩,⟨(R Z1894 u53 53),(R (R Z6072 u70 70) u101 101),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u127 Z3051 127),(R (R Z7158 u44 44) u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R (R Z5219 u20 20) u84 84) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z1977,(R Z6160 u74 74),Z1977,Z1977⟩,⟨Z3107,(R (R Z7429 u44 44) u85 85),Z3107,Z3107⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1413,(R (R (R Z5273 u20 20) u84 84) u112 112),Z1413,Z1413⟩,⟨(R Z2214 u44 44),(R (R Z6722 u68 68) u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3274 63),(R Z7677 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z5057 u20 20) u84 84) u86 86),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5359 u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6938 u70 70) u85 85) u101 101),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3575⟩,⟨⟨(R u15 Z767 15),Z5140,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1818,(R Z5654 u102 102),Z1818,Z1818⟩,⟨(R u63 Z2815 63),(R (R (R Z7074 u74 74) u85 85) u101 101),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4869 u102 102) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R (R Z5244 u20 20) u84 84) u120 120),(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R (R Z1287 u73 73) u81 81) u121 121)⟩,⟨(R u104 Z2063 104),(R Z6556 u98 98),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3119 u122 122),(R (R (R Z7448 u44 44) u85 85) u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z5288 u20 20) u84 84) u112 112),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R Z6783 u68 68) u85 85) u98 98),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3324,(R Z7702 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),(R Z5365 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2477 u44 44),(R (R Z6977 u44 44) u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3620⟩,⟨⟨(R u79 Z792 79),(R (R Z5158 u102 102) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1834,Z5661,Z1834,Z1834⟩,⟨(R u49 Z2921 49),(R (R Z7110 u74 74) u101 101),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3764⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),Z263,Z263⟩,⟨Z1364,(R (R (R Z5255 u20 20) u84 84) u120 120),Z1364,Z1364⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),(R Z6620 u101 101),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩,⟨(R u126 (R (R (R Z3226 u94 94) u122 122) u125 125) 126),(R (R Z7462 u85 85) u101 101),(R u126 (R (R (R Z3226 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3226 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z579,(R (R Z4988 u76 76) u120 120),Z579,Z579⟩,⟨Z1503,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1503,Z1503⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6790 u68 68) u85 85),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3380,(R (R Z7754 u44 44) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5085 u86 86) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1735 u2 2),(R (R Z5378 u86 86) u112 112),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u49 Z2598 49),(R (R Z6998 u70 70) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3641⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z5200 u20 20) u84 84) u86 86),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨(R u104 Z1861 104),(R Z6016 u68 68),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z3024 63),(R (R Z7117 u74 74) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R (R (R Z5264 u20 20) u84 84) u112 112),Z1394,Z1394⟩,⟨Z2144,(R Z6680 u44 44),Z2144,Z2144⟩,⟨(R u63 Z3270 63),(R (R Z7480 u44 44) u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5014 u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5310 u20 20) u84 84) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u126 Z2384 126),(R (R Z6836 u68 68) u94 94),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,(R (R Z7808 u44 44) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),(R Z5134 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1796,(R Z5605 u120 120),Z1796,Z1796⟩,⟨(R (R (R (R Z2696 u84 84) u114 114) u115 115) u120 120),(R (R Z7027 u44 44) u70 70),(R (R (R (R Z2696 u84 84) u114 114) u115 115) u120 120),(R (R (R (R Z2696 u84 84) u114 114) u115 115) u120 120)⟩,Z3719⟩,⟨⟨(R Z1153 u24 24),(R (R (R (R Z5205 u20 20) u84 84) u86 86) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1929,(R Z6088 u70 70),Z1929,Z1929⟩,⟨(R u127 Z3063 127),(R (R (R Z7166 u44 44) u74 74) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R Z5220 u20 20) u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R Z2001 u40 40),(R Z6234 u85 85),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3114,(R (R (R Z7436 u85 85) u94 94) u101 101),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1421 90),(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2217,(R (R (R Z6726 u44 44) u68 68) u70 70),Z2217,Z2217⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7688 u94 94) u98 98),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R (R Z5065 u20 20) u84 84),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5360 u86 86) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6971 u70 70) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3613⟩,⟨⟨(R u15 Z768 15),(R Z5144 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,Z5655,Z1821,Z1821⟩,⟨(R u63 Z2826 63),(R (R (R Z7077 u44 44) u74 74) u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5245 u20 20) u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R Z6560 u98 98),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,⟨(R Z3121 u122 122),(R (R Z7450 u85 85) u98 98),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z485 u2 2) u26 26),(R (R Z4942 u76 76) u86 86),(R (R Z485 u2 2) u26 26),(R (R Z485 u2 2) u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5289 u20 20) u84 84) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6784 u68 68) u85 85),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3351,(R (R Z7724 u44 44) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5079 u86 86) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1655 u94 94),(R (R Z5369 u86 86) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6981 u70 70) u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1849 104),Z5730,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2986 u62 62),(R Z7112 u74 74),(R Z2986 u62 62),(R Z2986 u62 62)⟩,Z3823⟩⟩,⟨⟨⟨Z267,(R (R (R Z4922 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨Z1376,(R (R Z5258 u20 20) u84 84),Z1376,Z1376⟩,⟨(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),Z6660,(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121)⟩,⟨(R u127 Z3249 127),(R (R (R Z7463 u44 44) u85 85) u101 101),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z5004 u76 76),Z618,Z618⟩,⟨Z1508,(R (R (R Z5303 u20 20) u84 84) u112 112),Z1508,Z1508⟩,⟨(R (R Z2345 u101 101) u125 125),(R (R (R Z6829 u68 68) u94 94) u98 98),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3417,(R (R Z7759 u44 44) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R Z5086 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u2 2),(R (R Z5379 u86 86) u120 120),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u49 Z2610 49),(R Z7006 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3661⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z6038 u70 70),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u63 Z3025 63),(R (R (R Z7123 u44 44) u74 74) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1400,(R (R (R Z5265 u20 20) u84 84) u120 120),Z1400,Z1400⟩,⟨Z2145,(R Z6700 u122 122),Z2145,Z2145⟩,⟨(R u63 Z3271 63),(R (R Z7638 u44 44) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5034 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5317 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6875 u44 44) u68 68),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3467,(R Z7812 u101 101),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z762 15),(R Z5135 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5630,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R Z2697 u84 84) u114 114) u115 115),(R (R Z7028 u44 44) u70 70),(R (R (R Z2697 u84 84) u114 114) u115 115),(R (R (R Z2697 u84 84) u114 114) u115 115)⟩,Z3756⟩,⟨⟨(R (R Z1181 u85 85) u119 119),(R (R (R Z5206 u20 20) u84 84) u86 86),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z1931,(R Z6092 u70 70),Z1931,Z1931⟩,⟨(R (R Z3068 u115 115) u121 121),(R (R Z7299 u85 85) u101 101),(R (R Z3068 u115 115) u121 121),(R (R Z3068 u115 115) u121 121)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u20 20),(R Z4761 u106 106),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,⟨Z1235,(R (R Z5236 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2002 u40 40),(R Z6250 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3116,(R (R Z7444 u85 85) u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1424 90),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2223,(R (R Z6728 u68 68) u70 70),Z2223,Z2223⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R (R Z7692 u44 44) u94 94) u98 98),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z5066 u20 20) u84 84) u106 106),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R Z1628 u24 24),(R Z5361 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6972 u70 70) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3618⟩,⟨⟨(R u79 Z786 79),(R Z5145 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,(R Z5659 u112 112),Z1822,Z1822⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R Z7107 u74 74) u94 94),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4910 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R Z5251 u20 20) u84 84) u106 106),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z6588,(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,⟨(R Z3123 u122 122),(R (R Z7453 u85 85) u101 101),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4983 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z6785 u68 68) u85 85) u101 101),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3355,(R (R (R Z7743 u44 44) u98 98) u101 101),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R Z5080 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5370 u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6992 u70 70) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3637⟩,⟨⟨Z917,(R (R (R Z5197 u20 20) u84 84) u86 86),Z917,Z917⟩,⟨(R u104 Z1850 104),(R Z5748 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2989 u26 26),(R (R Z7113 u44 44) u74 74),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3826⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1382,(R (R Z5260 u20 20) u84 84),Z1382,Z1382⟩,⟨(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),Z6664,(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R (R Z7465 u85 85) u101 101),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5008 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),Z1514,Z1514⟩,⟨Z2349,(R (R Z6830 u68 68) u94 94),Z2349,Z2349⟩,⟨Z3418,(R (R (R Z7762 u44 44) u98 98) u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R Z5129 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u2 2),Z5600,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2664,(R (R (R Z7011 u44 44) u70 70) u101 101),Z2664,Z2664⟩,Z3680⟩,⟨⟨Z1025,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1025,Z1025⟩,⟨Z1873,(R (R Z6064 u70 70) u98 98),Z1873,Z1873⟩,⟨(R u127 Z3050 127),(R (R (R Z7132 u44 44) u74 74) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R (R Z5266 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2146,(R Z6708 u122 122),Z2146,Z2146⟩,⟨(R u63 Z3272 63),(R Z7646 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,(R (R Z5052 u76 76) u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5354 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6889 u70 70) u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3498,(R (R Z7836 u44 44) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),Z5136,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z5648 u112 112),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2698 u84 84) u115 115) u120 120),(R Z7031 u70 70),(R (R (R Z2698 u84 84) u115 115) u120 120),(R (R (R Z2698 u84 84) u115 115) u120 120)⟩,Z3758⟩,⟨⟨(R u88 Z1216 88),(R (R Z5214 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1933,(R Z6106 u74 74),Z1933,Z1933⟩,⟨Z3071,(R (R Z7415 u85 85) u101 101),Z3071,Z3071⟩,Z3861⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p8953 ok8953)
