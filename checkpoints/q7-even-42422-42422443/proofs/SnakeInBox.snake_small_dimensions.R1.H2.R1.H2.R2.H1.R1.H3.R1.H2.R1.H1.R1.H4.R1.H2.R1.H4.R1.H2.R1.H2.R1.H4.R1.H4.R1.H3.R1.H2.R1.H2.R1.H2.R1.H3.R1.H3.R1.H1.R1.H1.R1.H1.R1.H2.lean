import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s21462 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008919577772163150) (lf 90117) (lf 90117)) (node (lf 96218878664843) (lf 134155385634932) (lf 96218878664843) (lf 96218878664843)) (node (lf 1925315) (lf 8560181056392919564330) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 1206980094371930122) (lf 8855419056655101018196) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653868811560468630) (lf 74772965261320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072749) (lf 1044953873154637880) (lf 2072749) (lf 2072749)) (lf 3277173)) (node (node (lf 963870385950048390) (lf 81370236354580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16040714439) (lf 945837291111481364) (lf 16040714439) (lf 16040714439)) (lf 7986667575) (lf 92368640737296)) (node (node (lf 303139) (lf 134153237332016) (lf 303139) (lf 303139)) (node (lf 9076798001593970114710) (lf 4026925092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785) (lf 116558702215196))) (node (node (node (lf 7158066364012550996100) (lf 102266258800686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 7305577260705321746440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7047274535) (lf 4966547504) (lf 7047274535) (lf 7047274535)) (lf 3342663)) (node (node (lf 13892706439) (lf 860268901815189512) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998078634) (lf 9003056017858387312648) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911023) (lf 127550328750140) (lf 16040911023) (lf 16040911023)) (lf 3506559)) (node (node (lf 12550627475) (lf 12818186276) (lf 12550627475) (lf 12550627475)) (node (lf 63228026216531) (lf 1044916484390125588) (lf 63228026216531) (lf 63228026216531)) (lf 2056315) (lf 123154966773776)) (node (node (lf 100617059377319) (lf 127556167467068) (lf 100617059377319) (lf 100617059377319)) (node (lf 122060489244826) (lf 4563894308) (lf 122060489244826) (lf 122060489244826)) (lf 3326221) (lf 9298239962830412316700))) (node (node (node (lf 4765048839) (lf 7896134305132256542774) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 8560036922513145774088) (lf 1466419) (lf 1466419)) (node (lf 66528037642281) (lf 1044943972181000240) (lf 66528037642281) (lf 66528037642281)) (lf 3227987)) (node (node (lf 12013707411) (lf 1098953083654496264) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 91264028819468) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 14496268356) (lf 1990771) (lf 1990771)) (lf 1409091)) (node (node (lf 10738704538) (lf 6376095780) (lf 10738704538) (lf 10738704538)) (node (lf 51132995625029) (lf 1098959680723976212) (lf 51132995625029) (lf 51132995625029)) (lf 2072701) (lf 11543707672)) (node (node (lf 22542605918217) (lf 134148203995204) (lf 22542605918217) (lf 22542605918217)) (node (lf 794719) (lf 115454895603748) (lf 794719) (lf 794719)) (lf 3359007) (lf 113260972589096))) (node (node (node (lf 92918464454791) (lf 14228062292) (lf 92918464454791) (lf 92918464454791)) (node (lf 134152768077972) (lf 828737102790721544) (lf 134152768077972) (lf 134152768077972)) (node (lf 16040943787) (lf 1044936275599523896) (lf 16040943787) (lf 16040943787)) (lf 3440993)) (node (node (lf 10537312389) (lf 6375948300) (lf 10537312389) (lf 10537312389)) (node (lf 8486466157489704943750) (lf 14496006156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727597867109) (lf 1098997070428012626) (lf 68727597867109) (lf 68727597867109)) (lf 14631329882)) (node (node (lf 1826971) (lf 1098969576328912934) (lf 1826971) (lf 1826971)) (node (lf 1098997070630109332) (lf 9002956945263654748180) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2105591) (lf 8043537106642709839900)) (node (node (lf 57727649128457) (lf 14966030410) (lf 57727649128457) (lf 57727649128457)) (node (lf 843877) (lf 891803990382641190) (lf 843877) (lf 843877)) (lf 3195179) (lf 1134999473396580392)))) (node (node (node (node (lf 1106053) (lf 1008922876307046484) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 1099005860212703327) (lf 102816082649227) (lf 102816082649227)) (node (lf 1876069) (lf 97861098684464) (lf 1876069) (lf 1876069)) (lf 3178813)) (node (node (lf 3154255887) (lf 9298167936022699835476) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 972886380290555912) (lf 66524279136281) (lf 66524279136281)) (node (lf 7584211047) (lf 108856349327420) (lf 7584211047) (lf 7584211047)) (lf 3449251)) (node (node (lf 10330428896601853558792) (lf 1004411578487455764) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1974479) (lf 747678906030800916) (lf 1974479) (lf 1974479)) (lf 16577781943) (lf 954857688666898448)) (node (node (lf 1368227) (lf 101161445589048) (lf 1368227) (lf 1368227)) (node (lf 123159866687700) (lf 115454224236580) (lf 123159866687700) (lf 123159866687700)) (lf 17248952545) (lf 131951865233436))) (node (node (node (lf 2483101701) (lf 119858445107246) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 747672307484622856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15638257863) (lf 127550328635440) (lf 15638257863) (lf 15638257863)) (lf 3539273)) (node (node (lf 26939175854093) (lf 105012487651336) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570860061) (lf 81367887151116) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129856913457) (lf 127550328897596) (lf 62129856913457) (lf 62129856913457)) (lf 13087408144)) (node (node (lf 14698373275) (lf 12818284580) (lf 14698373275) (lf 14698373275)) (node (lf 102158438020455122562727954) (lf 7305739396888977145876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615675) (lf 9298086833846011674640)) (node (node (lf 127005875314855) (lf 6375948356) (lf 127005875314855) (lf 127005875314855)) (node (lf 53332555816989) (lf 127550328635428) (lf 53332555816989) (lf 53332555816989)) (lf 3490065) (lf 11544100904))) (node (node (node (lf 13355786375) (lf 123157785346106) (lf 13355786375) (lf 13355786375)) (node (lf 12282388627) (lf 828737101985349640) (lf 12282388627) (lf 12282388627)) (node (lf 1080992019110461608) (lf 118761349333040) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424599)) (node (node (lf 12013756563) (lf 105014500835340) (lf 12013756563) (lf 12013756563)) (node (lf 5704818693) (lf 4563795980) (lf 5704818693) (lf 5704818693)) (node (lf 7718199347) (lf 134148203970628) (lf 7718199347) (lf 7718199347)) (lf 131954482970736)) (node (node (lf 778273) (lf 860280998456541222) (lf 778273) (lf 778273)) (node (lf 46734814781461) (lf 118757188468756) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227422780) (lf 13825064984)) (node (node (lf 57727649128487) (lf 945864786217418822) (lf 57727649128487) (lf 57727649128487)) (node (lf 1843423) (lf 127550328897572) (lf 1843423) (lf 1843423)) (lf 3178789) (lf 131952670539816))) (node (node (node (lf 92368641532038) (lf 123159932829786) (lf 92368641532038) (lf 92368641532038)) (node (lf 65424633258023) (lf 828737104401334280) (lf 65424633258023) (lf 65424633258023)) (node (lf 16175161517) (lf 945857082321043512) (lf 16175161517) (lf 16175161517)) (lf 3539297)) (node (node (lf 954848892909928580) (lf 6376095756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7046995977) (lf 14496071692) (lf 7046995977) (lf 7046995977)) (node (lf 13724936101522781798484) (lf 127557845188700) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 16107724912)) (node (node (lf 8191210140627507527822) (lf 1044940128319766570) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12618104422856248672278) (lf 1044916484390486036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056431) (lf 9297915703657241051164)) (node (node (lf 128104447402121) (lf 118761349439570) (lf 128104447402121) (lf 128104447402121)) (node (lf 942187) (lf 1098969576328691750) (lf 942187) (lf 942187)) (lf 3506479) (lf 95669055324206)))) (node (node (node (node (lf 1597573) (lf 117659287879766) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 74771354189832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852564549) (lf 891813885987192880) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 5301985295) (lf 1008926171352268890) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 945830694713180168) (lf 1531963) (lf 1531963)) (node (lf 7449731119) (lf 6174572604) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 1946378259) (lf 1004418175557320724) (lf 1946378259) (lf 1946378259)) (node (lf 16174932113) (lf 765693304540315668) (lf 16174932113) (lf 16174932113)) (lf 70926621122665) (lf 1135001673762045968)) (node (node (lf 1315106069458231330) (lf 122610043519032) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1794139) (lf 134148203610148) (lf 1794139) (lf 1794139)) (lf 3219847) (lf 9298113862040845713436))) (node (node (node (lf 4630618117) (lf 138550143057966) (lf 4630618117) (lf 4630618117)) (node (lf 26941189333009) (lf 74771354386440) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577781959) (lf 115454224400432) (lf 16577781959) (lf 16577781959)) (lf 3260747)) (node (node (lf 9731956873) (lf 891817738707189768) (lf 9731956873) (lf 9731956873)) (node (lf 516151) (lf 1098959680723648524) (lf 516151) (lf 516151)) (node (lf 13577380161132323209264) (lf 108857825738820) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 1597464)) (node (node (lf 33537050976269) (lf 14965833764) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211795902611) (lf 9002839851673342902292) (lf 118211795902611) (lf 118211795902611)) (lf 16980599003) (lf 1008892084880637976)) (node (node (lf 6715398561535624495238) (lf 14496292932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68725987057749) (lf 14496071716) (lf 68725987057749) (lf 68725987057749)) (lf 3293461) (lf 1080958479844114472))) (node (node (node (lf 13355901063) (lf 119860592590926) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 945830694041813000) (lf 133603213598867) (lf 133603213598867)) (node (lf 131957033566376) (lf 127550328897584) (lf 131957033566376) (lf 131957033566376)) (lf 3391835)) (node (node (lf 46731190509587) (lf 12818186252) (lf 46731190509587) (lf 46731190509587)) (node (lf 5302181895) (lf 6174408716) (lf 5302181895) (lf 5302181895)) (node (lf 16443662515) (lf 118760544108614) (lf 16443662515) (lf 16443662515)) (lf 927841589735833654)) (node (node (lf 1319067) (lf 105014501015590) (lf 1319067) (lf 1319067)) (node (lf 64327672045589) (lf 972886381095862292) (lf 64327672045589) (lf 64327672045589)) (lf 1056891) (lf 983064)) (node (node (lf 31339370061861) (lf 1044943978019749958) (lf 31339370061861) (lf 31339370061861)) (node (lf 1843297) (lf 118758396264486) (lf 1843297) (lf 1843297)) (lf 3309861) (lf 8855392010868080934952))) (node (node (node (lf 5033271307) (lf 138553498501216) (lf 5033271307) (lf 5033271307)) (node (lf 101717107859607) (lf 891787497708158984) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980517093) (lf 1098979471933341752) (lf 16980517093) (lf 16980517093)) (lf 3506539)) (node (node (lf 3691192343) (lf 105013292859412) (lf 3691192343) (lf 3691192343)) (node (lf 12175328519692063694914) (lf 1044943972181000204) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16443662549) (lf 981897979403911246)) (node (node (lf 6509830173) (lf 6375899184) (lf 6509830173) (lf 6509830173)) (node (lf 119311441748119) (lf 828753594659684388) (lf 119311441748119) (lf 119311441748119)) (lf 1958111) (lf 1008900885000749084)) (node (node (lf 127554691580040) (lf 1098993770618060882) (lf 127554691580040) (lf 127554691580040)) (node (lf 1990885) (lf 1044953871946678310) (lf 1990885) (lf 1990885)) (lf 3162419) (lf 13825835086)))) (node (node (node (node (lf 1597575) (lf 123156846018656) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 666607514057605128) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443580645) (lf 101161244229680) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 13892722831) (lf 9298240000213807661152) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 1044953869933412360) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175194287) (lf 108857825738812) (lf 16175194287) (lf 16175194287)) (lf 3473789)) (node (node (lf 10537361555) (lf 1044916484390510612) (lf 10537361555) (lf 10537361555)) (node (lf 16175079569) (lf 81368424251412) (lf 16175079569) (lf 16175079569)) (lf 13872528070710259515448) (lf 113259361976336)) (node (node (lf 1368103) (lf 6375948348) (lf 1368103) (lf 1368103)) (node (lf 104576584825608357357961242) (lf 891813885987192868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935) (lf 9298140883638609985564))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (node (lf 1369121227842846736) (lf 747672308155727880) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1908841) (lf 134148203774000) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 5570207763) (lf 105012488011784) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 108856349065228) (lf 1564847) (lf 1564847)) (node (lf 16175194345) (lf 118761349333060) (lf 16175194345) (lf 16175194345)) (lf 819747502097350696)) (node (node (lf 85837127663781805736280084) (lf 115455096930340) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8929188018558074372242) (lf 945837291111677972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846250203) (lf 1080956277062172696)) (node (node (lf 8486322024707295297670) (lf 14966030404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12839492374438441861204) (lf 118760543928356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3490073) (lf 100066832859176))) (node (node (node (lf 22541666230281) (lf 138552290541646) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443138197) (lf 1098953083654111240) (lf 16443138197) (lf 16443138197)) (node (lf 13355992209000575352874) (lf 945853783786160178) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3293533)) (node (node (lf 10182981046450943836164) (lf 6375833612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1035945575865442498) (lf 118759604289548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846315699) (lf 9003056051943247773766) (lf 16846315699) (lf 16846315699)) (lf 927843788759089210)) (node (node (lf 1826977) (lf 122610043371558) (lf 1826977) (lf 1826977)) (node (lf 134704470319253) (lf 118757188517908) (lf 134704470319253) (lf 134704470319253)) (lf 974959) (lf 1135030259721961496)) (node (node (lf 57728185999397) (lf 122609640030282) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248821465) (lf 8560118003799113007142) (lf 17248821465) (lf 17248821465)) (lf 3227943) (lf 8855446054063609479208))) (node (node (node (lf 93468824289419) (lf 8265096221399022469198) (lf 93468824289419) (lf 93468824289419)) (node (lf 7010591510958326464662) (lf 1098953083654209544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1974445) (lf 118759604437048) (lf 1974445) (lf 1974445)) (lf 3457393)) (node (node (lf 14429642899) (lf 105013292957716) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233317385788735498) (lf 828743699055018004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1135041812513980628) (lf 774704907478597648)) (node (node (lf 10805813393) (lf 12818546736) (lf 10805813393) (lf 10805813393)) (node (lf 118211661586583) (lf 118758396182564) (lf 118211661586583) (lf 118211661586583)) (lf 8658067577) (lf 95667980976156)) (node (node (lf 1400875) (lf 14496292956) (lf 1400875) (lf 1400875)) (node (lf 1990887) (lf 93463454810154) (lf 1990887) (lf 1990887)) (lf 3359031) (lf 15033794656))))) (node (node (node (node (node (lf 90119) (lf 1080977171810222158) (lf 90119) (lf 90119)) (node (lf 129204361732267) (lf 127556167467100) (lf 129204361732267) (lf 129204361732267)) (node (lf 1925283) (lf 1044928579018391594) (lf 1925283) (lf 1925283)) (lf 3440955)) (node (node (lf 1206980094170578948) (lf 981901275053113428) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515577) (lf 1044909887320522760) (lf 1515577) (lf 1515577)) (node (lf 1135039063198040236) (lf 1098997068683182136) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3252619)) (node (node (lf 84626873552489231146975240) (lf 122605479165972) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 13893165199) (lf 81370034765844) (lf 13893165199) (lf 13893165199)) (lf 16577880279) (lf 783720902826508304)) (node (node (lf 319523) (lf 105015306387506) (lf 319523) (lf 319523)) (node (lf 123709622509781) (lf 4563796004) (lf 123709622509781) (lf 123709622509781)) (lf 8657969249) (lf 117658213859356))) (node (node (node (lf 1089541) (lf 113261375242286) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 7748299118475156291592) (lf 96218744414351) (lf 96218744414351)) (node (lf 6912794663) (lf 115454224334896) (lf 6912794663) (lf 6912794663)) (lf 3375433)) (node (node (lf 13892968591) (lf 666607518017028104) (lf 13892968591) (lf 13892968591)) (node (lf 1126004372998078618) (lf 81366276538380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040714415) (lf 1044950569250865212) (lf 16040714415) (lf 16040714415)) (lf 3539327)) (node (node (lf 14698111123) (lf 6375735332) (lf 14698111123) (lf 14698111123)) (node (lf 50033618214931) (lf 1098959680723877908) (lf 50033618214931) (lf 50033618214931)) (lf 8389615731) (lf 131951059927056)) (node (node (lf 96218610196615) (lf 108864469516356) (lf 96218610196615) (lf 96218610196615)) (node (lf 1126021967331868826) (lf 108856349261860) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3375377) (lf 1134992876326813724))) (node (node (node (lf 9597689991) (lf 8265123229802647207990) (lf 9597689991) (lf 9597689991)) (node (lf 11289920813158002606098) (lf 765686708007419912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7584161833) (lf 1098987168514752560) (lf 7584161833) (lf 7584161833)) (lf 3277139)) (node (node (lf 14161191059) (lf 81370235961356) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 93463052107788) (lf 680003) (lf 680003)) (node (lf 7852679251) (lf 127557845188676) (lf 7852679251) (lf 7852679251)) (lf 1597612)) (node (node (lf 10537353364) (lf 14966030372) (lf 10537353364) (lf 10537353364)) (node (lf 64327672045651) (lf 891794094777991188) (lf 64327672045651) (lf 64327672045651)) (lf 68727732084829) (lf 11677319192)) (node (node (lf 57727112241189) (lf 134155384815684) (lf 57727112241189) (lf 57727112241189)) (node (lf 778331) (lf 1098993765584617508) (lf 778331) (lf 778331)) (lf 3440927) (lf 116559507521576))) (node (node (node (lf 92918464454789) (lf 138552693194836) (lf 92918464454789) (lf 92918464454789)) (node (lf 16376021140) (lf 7305739390291907379208) (lf 16376021140) (lf 16376021140)) (node (lf 16846250155) (lf 1098979471933276216) (lf 16846250155) (lf 16846250155)) (lf 3473761)) (node (node (lf 117108525670533) (lf 115455096930316) (lf 117108525670533) (lf 117108525670533)) (node (lf 7047012421) (lf 127550328635404) (lf 7047012421) (lf 7047012421)) (node (lf 68727597867093) (lf 1044950569250947154) (lf 68727597867093) (lf 68727597867093)) (lf 15033983072)) (node (node (lf 1237135) (lf 105014769352746) (lf 1237135) (lf 1237135)) (node (lf 134154714497172) (lf 118757188665364) (lf 134154714497172) (lf 134154714497172)) (lf 2105583) (lf 8264898035527627112476)) (node (node (lf 57728185999369) (lf 127556167467082) (lf 57728185999369) (lf 57728185999369)) (node (lf 876645) (lf 91264431718438) (lf 876645) (lf 876645)) (lf 3244331) (lf 11678351406)))) (node (node (node (node (lf 1138821) (lf 1080980470345105492) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 666607512983797768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7852597349) (lf 118759201587248) (lf 7852597349) (lf 7852597349)) (lf 3277117)) (node (node (lf 5301739535) (lf 9298239993616737894484) (lf 5301739535) (lf 5301739535)) (node (lf 66524279021593) (lf 9002902895471056437256) (lf 66524279021593) (lf 66524279021593)) (node (lf 7584211023) (lf 4966613052) (lf 7584211023) (lf 7584211023)) (lf 3506553)) (node (node (lf 10330428900450345598984) (lf 81370236403732) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1695889) (lf 747678906567671828) (lf 1695889) (lf 1695889)) (lf 16577650871) (lf 1008900884195442704)) (node (node (lf 1400995) (lf 101161445654584) (lf 1400995) (lf 1400995)) (node (lf 14564376788) (lf 14495907876) (lf 14564376788) (lf 14564376788)) (lf 141304157569248) (lf 10469965852))) (node (node (node (lf 4630585349) (lf 123156980039726) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 74770012209160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15638257831) (lf 134148203708464) (lf 15638257831) (lf 15638257831)) (lf 3162443)) (node (node (lf 26939175837705) (lf 74773166522376) (lf 26939175837705) (lf 26939175837705)) (node (lf 1423205656064114716) (lf 81368424022028) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1657395039200723048) (lf 108856617779268) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 927831143100301328)) (node (node (lf 8043618171440365453450) (lf 6375833636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102158438020456222074355730) (lf 828743700263141396) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8255135803) (lf 8265123208911926280208)) (node (node (lf 100617059360903) (lf 14965882948) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725718605909) (lf 108856349327396) (lf 68725718605909) (lf 68725718605909)) (lf 3522833) (lf 927836092513239080))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 74770817613832) (lf 16308953267) (lf 16308953267)) (node (lf 1080992019110461608) (lf 14496268336) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473751)) (node (node (lf 14161240211) (lf 91265840758796) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 108856349163532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577896691) (lf 1099005860212703300) (lf 16577896691) (lf 16577896691)) (lf 11678277678)) (node (node (lf 188431) (lf 105014500917286) (lf 188431) (lf 188431)) (node (lf 64327135158293) (lf 81370035027988) (lf 64327135158293) (lf 64327135158293)) (lf 16980599029) (lf 14227767320)) (node (node (lf 31338833174537) (lf 122610043633734) (lf 31338833174537) (lf 31338833174537)) (node (lf 1827035) (lf 134148203970596) (lf 1827035) (lf 1827035)) (lf 3195173) (lf 11275272232))) (node (node (node (lf 92368641532036) (lf 131956025983066) (lf 92368641532036) (lf 92368641532036)) (node (lf 93696104730989123407855638) (lf 8560117987306438590472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072811) (lf 118759604387896) (lf 2072811) (lf 2072811)) (lf 3162467)) (node (node (lf 1237015) (lf 127556167467020) (lf 1237015) (lf 1237015)) (node (lf 180326886850568) (lf 6174572556) (lf 180326886850568) (lf 180326886850568)) (node (lf 13724936103172250566740) (lf 134154915053660) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 1597560)) (node (node (lf 1318945) (lf 105015708942384) (lf 1318945) (lf 1318945)) (node (lf 12618104422856248573974) (lf 1098959680724238356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056383) (lf 11544002588)) (node (node (lf 128105521160329) (lf 122610043732050) (lf 128105521160329) (lf 128105521160329)) (node (lf 106994141370981130044981282) (lf 891803991859052582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801) (lf 12215222326)))) (node (node (node (node (lf 1138823) (lf 1008926174841929818) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 891787497707765768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852564517) (lf 101160036270128) (lf 7852564517) (lf 7852564517)) (lf 3227973)) (node (node (lf 9731956875) (lf 9298167939321234718810) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 8560235080896750436360) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175194347) (lf 127550328700988) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 3959660571) (lf 118757188689940) (lf 3959660571) (lf 3959660571)) (node (lf 1974497) (lf 765693305077186580) (lf 1974497) (lf 1974497)) (lf 70926621122617) (lf 95667175669776)) (node (node (lf 10773348921001831055364) (lf 12818350140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51133398278219) (lf 1044932977064558628) (lf 51133398278219) (lf 51133398278219)) (lf 3260675) (lf 8265123215508996046876))) (node (node (node (lf 2483200005) (lf 8855364992568851546158) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688745) (lf 891787497707962376) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577781927) (lf 14496071728) (lf 16577781927) (lf 16577781927)) (lf 3293515)) (node (node (lf 10805715081) (lf 74773166637064) (lf 10805715081) (lf 10805715081)) (node (lf 516143) (lf 3221520396) (lf 516143) (lf 516143)) (node (lf 1657395039200673840) (lf 1044943972181000260) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 819744752848519196)) (node (node (lf 51129237020685) (lf 108864469516324) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410819158163) (lf 81368424349716) (lf 120410819158163) (lf 120410819158163)) (lf 16980598971) (lf 1134992876326060056)) (node (node (lf 8486322024707362447522) (lf 14967046212) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53332555767837) (lf 6174572580) (lf 53332555767837) (lf 53332555767837)) (lf 3375385) (lf 94569275260968))) (node (node (node (lf 13356032135) (lf 123159127523406) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 118756382998536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7449960523) (lf 134148203970608) (lf 7449960523) (lf 7449960523)) (lf 3178845)) (node (node (lf 15944596496389) (lf 97862910623756) (lf 15944596496389) (lf 15944596496389)) (node (lf 47834057990151) (lf 127550328537100) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880275) (lf 1044953874094161990) (lf 16577880275) (lf 16577880275)) (lf 954863187500105782)) (node (node (lf 1319063) (lf 105014501081126) (lf 1319063) (lf 1319063)) (node (lf 64327135043605) (lf 891794096254402580) (lf 64327135043605) (lf 64327135043605)) (lf 1056887) (lf 16912449560)) (node (node (lf 26940786647049) (lf 1098987173548294214) (lf 26940786647049) (lf 26940786647049)) (node (lf 1585337444088922204) (lf 1044926379994775590) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3326245) (lf 9298113868637915480104))) (node (node (node (lf 5033517067) (lf 16107110512) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669479) (lf 118756383096840) (lf 135802102669479) (lf 135802102669479)) (node (lf 1974501) (lf 972886383511781432) (lf 1974501) (lf 1974501)) (lf 3285391)) (node (node (lf 5838675991) (lf 81370236092436) (lf 5838675991) (lf 5838675991)) (node (lf 12175256455500754599946) (lf 14496268300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16980549861) (lf 1008922871206674467)) (node (node (lf 2214797329) (lf 14965833776) (lf 2214797329) (lf 2214797329)) (node (lf 135804250415303) (lf 91263491948580) (lf 135804250415303) (lf 135804250415303)) (lf 1958079) (lf 1080958479038808092)) (node (node (lf 1044936279962468488) (lf 1098993765584724050) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1876163) (lf 1044926379995136038) (lf 1876163) (lf 1876163)) (lf 3227955) (lf 14228488276)))) (node (node (node (node (lf 1204363) (lf 1135030262943416416) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 6789068426640514777096) (lf 26941189349391) (lf 26941189349391)) (node (lf 2007269) (lf 1044936275599491120) (lf 2007269) (lf 2007269)) (lf 3162439)) (node (node (lf 11745222795) (lf 1135030259722158176) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109995) (lf 1098997065461956616) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943823) (lf 1044943972181000252) (lf 16040943823) (lf 16040943823)) (lf 3506557)) (node (node (lf 10537361547) (lf 1099000914557960212) (lf 10537361547) (lf 10537361547)) (node (lf 131956429406352) (lf 891794094777827348) (lf 131956429406352) (lf 131956429406352)) (lf 13872496543863466164280) (lf 116557896908816)) (node (node (lf 56628540203047) (lf 122609640030268) (lf 56628540203047) (lf 56628540203047)) (node (lf 104576584825608357357895706) (lf 118759604289572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178765) (lf 8855446047466539712540))) (node (node (node (lf 9933226117) (lf 131953610063926) (lf 9933226117) (lf 9933226117)) (node (lf 1369155862660497448) (lf 6789149491433807593480) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 7584161895) (lf 108856617779248) (lf 7584161895) (lf 7584161895)) (lf 3457359)) (node (node (lf 5570453523) (lf 74773166784520) (lf 5570453523) (lf 5570453523)) (node (lf 1597507) (lf 14495809548) (lf 1597507) (lf 1597507)) (node (lf 1974505) (lf 115454895603780) (lf 1974505) (lf 1974505)) (lf 927833893154439208)) (node (node (lf 87971467575444) (lf 122609640030244) (lf 87971467575444) (lf 87971467575444)) (node (lf 8929206032956583854226) (lf 118757188403220) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846250171) (lf 1409048)) (node (node (lf 1384489) (lf 127556167467076) (lf 1384489) (lf 1384489)) (node (lf 12839366271999406669852) (lf 108857825738788) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3522841) (lf 102265856147496))) (node (node (node (lf 1677860873) (lf 119860995244116) (lf 1677860873) (lf 1677860873)) (node (lf 16443187349) (lf 801715506637062152) (lf 16443187349) (lf 16443187349)) (node (lf 1958123) (lf 101159633649720) (lf 1958123) (lf 1958123)) (lf 3318163)) (node (node (lf 10537312403) (lf 12818350092) (lf 10537312403) (lf 10537312403)) (node (lf 963883583311200390) (lf 101161244229644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16309182643) (lf 14496268362) (lf 16309182643) (lf 16309182643)) (lf 13826023502)) (node (node (lf 1269911) (lf 105014501277734) (lf 1269911) (lf 1269911)) (node (lf 134704738771093) (lf 972892978165727252) (lf 134704738771093) (lf 134704738771093)) (lf 909407) (lf 774711505353768988)) (node (node (lf 57727112224777) (lf 14497079370) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101272225) (lf 91264028999718) (lf 15101272225) (lf 15101272225)) (lf 3309863) (lf 1008898683561574440))) (node (node (node (lf 15944059559947) (lf 8265123242996786741326) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 74771757301768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072805) (lf 945857082992246840) (lf 2072805) (lf 2072805)) (lf 3482023)) (node (node (lf 12282159239) (lf 81370236289044) (lf 12282159239) (lf 12282159239)) (node (lf 1695823) (lf 81367887282196) (lf 1695823) (lf 1695823)) (lf 8121147507) (lf 85771570872336)) (node (node (lf 15100813469) (lf 6376095792) (lf 15100813469) (lf 15100813469)) (node (lf 9076798002144061571270) (lf 1044926379994693668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067569) (lf 100066027552796)) (node (node (lf 10994736874783047434250) (lf 14967046236) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1892547) (lf 118758664699946) (lf 1892547) (lf 1892547)) (lf 3424567) (lf 16107536496))))) (node (node (node (node (node (lf 155659) (lf 113261241368654) (lf 155659) (lf 155659)) (node (lf 102815948431499) (lf 127550328922204) (lf 102815948431499) (lf 102815948431499)) (node (lf 1990819) (lf 828760191729549360) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 1206980094371930116) (lf 9298140914424935563348) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339772715033) (lf 1098953083654275080) (lf 31339772715033) (lf 31339772715033)) (node (lf 1957999) (lf 1044936275599786040) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 10330320810210796666888) (lf 891817739512496148) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1071978770998018190) (lf 1044916484390027284) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577880247) (lf 819749699845537808)) (node (node (lf 352291) (lf 122607492481074) (lf 352291) (lf 352291)) (node (lf 123159866687700) (lf 108856349163556) (lf 123159866687700) (lf 123159866687700)) (lf 17249050865) (lf 119857237147676))) (node (node (node (lf 872488965) (lf 116559910174766) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 8559955857719852957704) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040927463) (lf 14496006192) (lf 16040927463) (lf 16040927463)) (lf 3424585)) (node (node (lf 7600842263877932630150) (lf 1004384089891045384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998013082) (lf 81367081844748) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8855513644349823500462) (lf 14496268348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1597475)) (node (node (lf 12550627467) (lf 122607492284452) (lf 12550627467) (lf 12550627467)) (node (lf 102158438020456222141603906) (lf 828743699323617300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8389615723) (lf 9664659472)) (node (node (lf 127005338443943) (lf 108858027065412) (lf 127005338443943) (lf 127005338443943)) (node (lf 137453853434010) (lf 14496006180) (lf 137453853434010) (lf 137453853434010)) (lf 3440913) (lf 783720904437121064))) (node (node (node (lf 10134560903) (lf 113262180548666) (lf 10134560903) (lf 10134560903)) (node (lf 11289920815357025861650) (lf 7305676339897124077576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8121032745) (lf 14496120880) (lf 8121032745) (lf 8121032745)) (lf 3359063)) (node (node (lf 12013723795) (lf 122605478772748) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 101158828245004) (lf 1630403) (lf 1630403)) (node (lf 7852679219) (lf 134154915053636) (lf 7852679219) (lf 7852679219)) (lf 117659288232022)) (node (node (lf 10738704532) (lf 127556167467044) (lf 10738704532) (lf 10738704532)) (node (lf 51132995624981) (lf 81368827068436) (lf 51132995624981) (lf 51132995624981)) (lf 68727329235005) (lf 12214255640)) (node (node (lf 31339370061863) (lf 108858027098182) (lf 31339370061863) (lf 31339370061863)) (node (lf 778327) (lf 14496268324) (lf 778327) (lf 778327)) (lf 3490079) (lf 117659019165736))) (node (node (node (lf 79174032212100) (lf 123159664394326) (lf 79174032212100) (lf 79174032212100)) (node (lf 16376070292) (lf 7748461248061741924360) (lf 16376070292) (lf 16376070292)) (node (lf 16980517099) (lf 891813885987291192) (lf 16980517099) (lf 16980517099)) (lf 3490145)) (node (node (lf 14295474325) (lf 14497079308) (lf 14295474325) (lf 14295474325)) (node (lf 4765294601) (lf 108856349327372) (lf 4765294601) (lf 4765294601)) (node (lf 68727329300565) (lf 1098993765584699474) (lf 68727329300565) (lf 68727329300565)) (lf 16107044899)) (node (node (lf 1564823) (lf 860288695306485802) (lf 1564823) (lf 1564823)) (node (lf 134154915848340) (lf 1044953870738718740) (lf 134154915848340) (lf 134154915848340)) (lf 2105535) (lf 8855193845887406506012)) (node (node (lf 101716168335497) (lf 127550328922186) (lf 101716168335497) (lf 101716168335497)) (node (lf 942181) (lf 945847186716393510) (lf 942181) (lf 942181)) (lf 3309867) (lf 1008901985586118702)))) (node (node (node (node (lf 1204357) (lf 116559776251988) (lf 1204357) (lf 1204357)) (node (lf 8633913991695816810658) (lf 74769206706184) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7047258181) (lf 101159096746032) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 5301723147) (lf 8265123247394833252438) (lf 5301723147) (lf 5301723147)) (node (lf 12416639145) (lf 118756383211528) (lf 12416639145) (lf 12416639145)) (node (lf 7584210991) (lf 115454224400444) (lf 7584210991) (lf 7584210991)) (lf 3539321)) (node (node (lf 10330428900450345582600) (lf 122605479215124) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16175079631) (lf 7748380189865518874644) (lf 16175079631) (lf 16175079631)) (lf 1112522164304265398) (lf 1080958478233501712)) (node (node (lf 1466531) (lf 891817741928415288) (lf 1466531) (lf 1466531)) (node (lf 15034163414) (lf 6174408740) (lf 15034163414) (lf 15034163414)) (lf 3162371) (lf 8043735265026314502172))) (node (node (node (lf 1409392645) (lf 131953073193006) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 828737101985251336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040911047) (lf 108856349327408) (lf 16040911047) (lf 16040911047)) (lf 3195211)) (node (node (lf 10035172900632860393480) (lf 105012487815176) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 173731159187484) (lf 118757188075532) (lf 173731159187484) (lf 173731159187484)) (node (lf 1657386792662138928) (lf 945864778902454340) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 963859940119330832)) (node (node (lf 1286173) (lf 12818350116) (lf 1286173) (lf 1286173)) (node (lf 120410953392339) (lf 828743701471100948) (lf 120410953392339) (lf 120410953392339)) (lf 16980599027) (lf 10469212184)) (node (node (lf 127005875364007) (lf 115455096930372) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133398294557) (lf 4966613028) (lf 51133398294557) (lf 51133398294557)) (lf 3178773) (lf 981879288041783336))) (node (node (node (lf 13355835527) (lf 12483231802) (lf 13355835527) (lf 13355835527)) (node (lf 12550824083) (lf 74771354484744) (lf 12550824083) (lf 12550824083)) (node (lf 128108541542568) (lf 127557845188656) (lf 128108541542568) (lf 128108541542568)) (lf 3490135)) (node (node (lf 14161436819) (lf 105014769303564) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 115454224236556) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 108857825771590) (lf 16846332147) (lf 16846332147)) (lf 13087653934)) (node (node (lf 778255) (lf 860285396503117862) (lf 778255) (lf 778255)) (node (lf 64327672045637) (lf 1044916484390289428) (lf 64327672045637) (lf 64327672045637)) (lf 17249050869) (lf 15033171992)) (node (node (lf 57728185999399) (lf 108864469696582) (lf 57728185999399) (lf 57728185999399)) (node (lf 1827031) (lf 1099005860212703268) (lf 1827031) (lf 1827031)) (lf 3227941) (lf 138549740404776))) (node (node (node (lf 1138699) (lf 131956428636256) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 9002839845076273135624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980467885) (lf 101161244327992) (lf 16980467885) (lf 16980467885)) (lf 3195235)) (node (node (lf 1677910035) (lf 127550328922124) (lf 1677910035) (lf 1677910035)) (node (lf 180326886834184) (lf 127550328700940) (lf 180326886834184) (lf 180326886834184)) (node (lf 139104664576213) (lf 1099005860212703324) (lf 139104664576213) (lf 139104664576213)) (lf 16913031292)) (node (node (lf 2214830105) (lf 12818284592) (lf 2214830105) (lf 2214830105)) (node (lf 119311441748167) (lf 9003056024455457079316) (lf 119311441748167) (lf 119311441748167)) (lf 2023663) (lf 954857689472204828)) (node (node (lf 101166412513416) (lf 115455097012306) (lf 101166412513416) (lf 101166412513416)) (node (lf 1892581) (lf 9002902911963730853926) (lf 1892581) (lf 1892581)) (lf 3211569) (lf 1080963977670688822)))) (node (node (node (node (lf 1204359) (lf 1135026964408533082) (lf 1204359) (lf 1204359)) (node (lf 1417386) (lf 118756382703624) (lf 1417386) (lf 1417386)) (node (lf 6778560549) (lf 945857082320945200) (lf 6778560549) (lf 6778560549)) (lf 3260741)) (node (node (lf 9731956871) (lf 9298239996915272777818) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550665754) (lf 9002956938666584981512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16175194343) (lf 134148203774012) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 6107144219) (lf 81370236551188) (lf 6107144219) (lf 6107144219)) (node (lf 1843345) (lf 828743699055116308) (lf 1843345) (lf 1843345)) (lf 66528306077753) (lf 100065222246416)) (node (node (lf 10773348921001831055364) (lf 6375899196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 67626206978131) (lf 101159096746020) (lf 67626206978131) (lf 67626206978131)) (lf 3285391) (lf 8855419025868775440412))) (node (node (node (lf 4630683653) (lf 113261912113206) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688721) (lf 118756382900232) (lf 62125695688721) (lf 62125695688721)) (node (lf 15503777959) (lf 6174572592) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 87970662170760) (lf 122604673908744) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564859) (lf 101158828146700) (lf 1564859) (lf 1564859)) (node (lf 16175194345) (lf 1098987168514752580) (lf 16175194345) (lf 16175194345)) (lf 13087506460)) (node (node (lf 51131384569877) (lf 6375948324) (lf 51131384569877) (lf 51131384569877)) (node (lf 8929206034056162730178) (lf 891794094777925652) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315739) (lf 94569274605592)) (node (node (lf 8486285992611741450374) (lf 12818546756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 68725987057693) (lf 127550328700964) (lf 68725987057693) (lf 68725987057693)) (lf 3424537) (lf 1135001675372658728))) (node (node (node (lf 7305658333200028598407) (lf 131955220676686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416606357) (lf 74772965097480) (lf 12416606357) (lf 12416606357)) (node (lf 8255266891) (lf 1099005860212703280) (lf 8255266891) (lf 8255266891)) (lf 3244381)) (node (node (lf 46731190542357) (lf 105015708942348) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821735768159698950) (lf 101159096745996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 1044943972181180486) (lf 16577880243) (lf 16577880243)) (lf 981884785264377910)) (node (node (lf 1319055) (lf 91265841004582) (lf 1319055) (lf 1319055)) (node (lf 134704738771155) (lf 8560181044298291658772) (lf 134704738771155) (lf 134704738771155)) (lf 1056879) (lf 1008926169741606936)) (node (node (lf 57727649128485) (lf 1098987168514957382) (lf 57727649128485) (lf 57727649128485)) (node (lf 12987084341976450695200) (lf 828753595465138214) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162407) (lf 8265123222106065813544))) (node (node (node (lf 11476787339) (lf 138554572243056) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 74772965195784) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175112365) (lf 891813887463702584) (lf 16175112365) (lf 16175112365)) (lf 3375473)) (node (node (lf 5838921751) (lf 122605478903828) (lf 5838921751) (lf 5838921751)) (node (lf 12175328513094792527882) (lf 127557845188620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980549845) (lf 94567663861776)) (node (node (lf 6509830169) (lf 12818399280) (lf 6509830169) (lf 6509830169)) (node (lf 119311441649815) (lf 91264028819492) (lf 119311441649815) (lf 119311441649815)) (lf 9445859000902036996286) (lf 94568469954588)) (node (node (lf 1044936279962468488) (lf 1099000918718709842) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1876131) (lf 9003056034351061729318) (lf 1876131) (lf 1876131)) (lf 3277107) (lf 14362706006)))) (node (node (node (node (lf 1597579) (lf 131952939040880) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 666607515668217864) (lf 61026184060971) (lf 61026184060971)) (node (lf 1892455) (lf 4563894320) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 13892706443) (lf 1135039055815180400) (lf 13892706443) (lf 13892706443)) (node (lf 138001260044443) (lf 1044909887320719368) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040943791) (lf 1098987168514752572) (lf 16040943791) (lf 16040943791)) (lf 3359103)) (node (node (lf 12550643867) (lf 105014500835364) (lf 12550643867) (lf 12550643867)) (node (lf 1728595) (lf 118757188304916) (lf 1728595) (lf 1728595)) (lf 13872528070710259417144) (lf 117657408552976)) (node (node (lf 88859811084653856798556166) (lf 14497079356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138003407855771) (lf 101161244229668) (lf 138003407855771) (lf 138003407855771)) (lf 3244301) (lf 1008892086491807772))) (node (node (node (lf 1105927) (lf 12214796342) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795094032) (lf 747672308961034248) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8121032805) (lf 118760543928368) (lf 8121032805) (lf 8121032805)) (lf 3490127)) (node (node (lf 10134659219) (lf 1044940126038065160) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 6174310412) (lf 565315) (lf 565315)) (node (lf 2105585) (lf 1044950569250865220) (lf 2105585) (lf 2105585)) (lf 963862690173468712)) (node (node (lf 87971467575444) (lf 14497079332) (lf 87971467575444) (lf 87971467575444)) (node (lf 8929206034056095482002) (lf 81370034962452) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846119099) (lf 117659287601176)) (node (node (lf 26940786663461) (lf 127550328922180) (lf 26940786663461) (lf 26940786663461)) (node (lf 12839492374438441861148) (lf 1044943972181000228) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3375389) (lf 8855274917277769089064))) (node (node (node (lf 2751602697) (lf 123159530176596) (lf 2751602697) (lf 2751602697)) (node (lf 12349489300) (lf 8560090965708674318344) (lf 12349489300) (lf 12349489300)) (node (lf 2056427) (lf 118759604322360) (lf 2056427) (lf 2056427)) (lf 3375457)) (node (node (lf 117108525670547) (lf 6375899148) (lf 117108525670547) (lf 117108525670547)) (node (lf 1035941177349128326) (lf 1098979471933243404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224480056519836713138) (lf 127550328897610) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 14228676692)) (node (node (lf 1269903) (lf 1044940128051331110) (lf 1269903) (lf 1269903)) (node (lf 134154915848402) (lf 945837291782946836) (lf 134154915848402) (lf 134154915848402)) (lf 115457138689183988937637950) (lf 92369446043676)) (node (node (lf 31339370061833) (lf 14496292938) (lf 31339370061833) (lf 31339370061833)) (node (lf 141302345441441) (lf 891803990382575654) (lf 141302345441441) (lf 141302345441441)) (lf 3326247) (lf 9298167911833444024360))) (node (node (node (lf 9887580933094851559428) (lf 8265105231896812109908) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 945830694041976840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980418733) (lf 9002956965054864048184) (lf 16980418733) (lf 16980418733)) (lf 3506545)) (node (node (lf 14429642887) (lf 122605479100436) (lf 14429642887) (lf 14429642887)) (node (lf 12322920488879339945998) (lf 81368424153108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121147479) (lf 8264843985735028801552)) (node (node (lf 15100813457) (lf 127550328660016) (lf 15100813457) (lf 15100813457)) (node (lf 9076798002144061571222) (lf 97859890708516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658067553) (lf 102265050841116)) (node (node (lf 10994736881380117200906) (lf 127558315868264) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1892515) (lf 891806189405896746) (lf 1892515) (lf 1892515)) (lf 3506487) (lf 1409144))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981901278542774356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 134148203995228) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929278100447367282850) (lf 97860561813552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875)) (node (node (lf 1171471) (lf 1008922872817385556) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 891787497976676360) (lf 66524279136297) (lf 66524279136297)) (node (lf 7584211051) (lf 1098979471933538360) (lf 7584211051) (lf 7584211051)) (lf 3424633)) (node (node (lf 10330428900450345598996) (lf 891794096455729172) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1843407) (lf 1098959680723779604) (lf 1843407) (lf 1843407)) (lf 16577781975) (lf 11543904272)) (node (node (lf 417827) (lf 118759201955890) (lf 417827) (lf 417827)) (node (lf 123159866687700) (lf 4966449188) (lf 123159866687700) (lf 123159866687700)) (lf 17249050849) (lf 123155772080156))) (node (node (node (lf 1409359877) (lf 117659421818926) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 9002677715489687502856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577798375) (lf 6174507056) (lf 16577798375) (lf 16577798375)) (lf 3457353)) (node (node (lf 1187857) (lf 105012487553032) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 828743699054886924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1974385) (lf 127557845188668) (lf 1974385) (lf 1974385)) (lf 819744752043212816)) (node (node (lf 14698111115) (lf 105015708942372) (lf 14698111115) (lf 14698111115)) (node (lf 102157552558725185994768402) (lf 828743699860488212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8389615707) (lf 138548129792016)) (node (node (lf 100616656707719) (lf 12818399300) (lf 100616656707719) (lf 100616656707719)) (node (lf 68725987057755) (lf 6174507044) (lf 68725987057755) (lf 68725987057755)) (lf 3457297) (lf 819749701456150568))) (node (node (node (lf 11208302727) (lf 116560715481146) (lf 11208302727) (lf 11208302727)) (node (lf 12550856883) (lf 8560054936911655288840) (lf 12550856883) (lf 12550856883)) (node (lf 131957033582820) (lf 127550328750128) (lf 131957033582820) (lf 131957033582820)) (lf 3408215)) (node (node (lf 14161207443) (lf 6375637004) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 4026925068) (lf 1728707) (lf 1728707)) (node (lf 7986896979) (lf 127550328897604) (lf 7986896979) (lf 7986896979)) (lf 131952939393136)) (node (node (lf 270359) (lf 134148203995172) (lf 270359) (lf 270359)) (node (lf 64327135158341) (lf 945837291111743508) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025499227619420) (lf 12482723864)) (node (node (lf 26940786663433) (lf 122608834658374) (lf 26940786663433) (lf 26940786663433)) (node (lf 778319) (lf 127557845188644) (lf 778319) (lf 778319)) (lf 3522847) (lf 123156577386536))) (node (node (node (lf 92368171745412) (lf 131955757547606) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 972878683709046792) (lf 1499191) (lf 1499191)) (node (lf 1974507) (lf 101160036368440) (lf 1974507) (lf 1974507)) (lf 3514795)) (node (node (lf 14295408773) (lf 14496292876) (lf 14295408773) (lf 14295408773)) (node (lf 7047012361) (lf 4966613004) (lf 7047012361) (lf 7047012361)) (node (lf 13724918087124272316500) (lf 9003056058540317540434) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 16107044931)) (node (node (lf 1564815) (lf 105014769516586) (lf 1564815) (lf 1564815)) (node (lf 1761367) (lf 1098997066267262996) (lf 1761367) (lf 1761367)) (lf 2056439) (lf 756690507358601244)) (node (node (lf 128105521160359) (lf 134148203995210) (lf 128105521160359) (lf 128105521160359)) (node (lf 876647) (lf 91265639677990) (lf 876647) (lf 876647)) (lf 3359023) (lf 1080959579624177710)))) (node (node (node (node (lf 1335429) (lf 1080981569856733270) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 74770012012552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047258149) (lf 101159633616944) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 5301723143) (lf 8855446081551400173658) (lf 5301723143) (lf 5301723143)) (node (lf 12416630952) (lf 1044909887320571912) (lf 12416630952) (lf 12416630952)) (node (lf 7449960527) (lf 14496071740) (lf 7449960527) (lf 7449960527)) (lf 3187075)) (node (node (lf 1269787) (lf 945837291984273428) (lf 1269787) (lf 1269787)) (node (lf 15101190289) (lf 9002758786880050085908) (lf 15101190289) (lf 15101190289)) (lf 66528440393785) (lf 94567664648208)) (node (node (lf 1315073083908046852) (lf 101161445703736) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15034163412) (lf 127550328537124) (lf 15034163412) (lf 15034163412)) (lf 3187075) (lf 8265096193911231774748))) (node (node (node (lf 2483134469) (lf 11677925422) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 74770817515528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040911015) (lf 4966613040) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 10035244966473436872712) (lf 74773166587912) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 516155) (lf 1044916484389896204) (lf 516155) (lf 516155)) (node (lf 1657395039200722992) (lf 118760543928388) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 1080953530431176720)) (node (node (lf 51129505521677) (lf 6375899172) (lf 51129505521677) (lf 51129505521677)) (node (lf 133605092925651) (lf 8560117993903508357140) (lf 133605092925651) (lf 133605092925651)) (lf 16980599019) (lf 981870486713761816)) (node (node (lf 127005875298439) (lf 122609640030276) (lf 127005875298439) (lf 127005875298439)) (node (lf 68725718605853) (lf 115454224400420) (lf 68725718605853) (lf 68725718605853)) (lf 3277077) (lf 1008900885806055464))) (node (node (node (lf 11208417415) (lf 117661569302606) (lf 11208417415) (lf 11208417415)) (node (lf 16308986035) (lf 891787497708060680) (lf 16308986035) (lf 16308986035)) (node (lf 131957033582760) (lf 134154915053616) (lf 131957033582760) (lf 131957033582760)) (lf 3359067)) (node (node (lf 1220629) (lf 93464864047116) (lf 1220629) (lf 1220629)) (node (lf 5839118407) (lf 14495907852) (lf 5839118407) (lf 5839118407)) (node (lf 16443662547) (lf 945864779573641286) (lf 16443662547) (lf 16443662547)) (lf 13087719478)) (node (node (lf 86441664369572614215221262) (lf 860288695038050342) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132995510293) (lf 1098959680724041748) (lf 51132995510293) (lf 51132995510293)) (lf 140754468946164) (lf 16107044888)) (node (node (lf 57727112241161) (lf 108858027245638) (lf 57727112241161) (lf 57727112241161)) (node (lf 1827023) (lf 828753594659766310) (lf 1827023) (lf 1827023)) (lf 3260709) (lf 8265096200508301541416))) (node (node (node (lf 2885787659) (lf 15033368672) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 74771354583048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925293) (lf 1044936275599589432) (lf 1925293) (lf 1925293)) (lf 3342691)) (node (node (lf 1677910023) (lf 134148203995148) (lf 1677910023) (lf 1677910023)) (node (lf 58829979639883) (lf 118760543928332) (lf 58829979639883) (lf 58829979639883)) (lf 16980549875) (lf 954876381639639118)) (node (node (lf 2214830097) (lf 12818350128) (lf 2214830097) (lf 2214830097)) (node (lf 135804250415315) (lf 91262686642212) (lf 135804250415315) (lf 135804250415315)) (lf 2023615) (lf 981879287236476956)) (node (node (lf 127555698237606) (lf 122609640112210) (lf 127555698237606) (lf 127555698237606)) (node (lf 1925349) (lf 9002956955159259398182) (lf 1925349) (lf 1925349)) (lf 3244337) (lf 12483657786)))) (node (node (node (node (lf 1335431) (lf 1080987067414872160) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1044909887320064008) (lf 1433647) (lf 1433647)) (node (lf 1908965) (lf 118759604289584) (lf 1908965) (lf 1908965)) (lf 3293509)) (node (node (lf 11745239183) (lf 1135026961187274842) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 118756383358984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16175194319) (lf 118760543928380) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 6107389979) (lf 122605479362580) (lf 6107389979) (lf 6107389979)) (node (lf 1974417) (lf 81367887380500) (lf 1974417) (lf 1974417)) (lf 13872528070710259515496) (lf 102264245534736)) (node (node (lf 1315106069256880132) (lf 14965833788) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033349713947) (lf 101159633616932) (lf 50033349713947) (lf 50033349713947)) (lf 3318163) (lf 981870488727535644))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (node (lf 62125695639569) (lf 1044909887320260616) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076870068535266164902) (lf 127550328700976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 3422724115) (lf 122610043125768) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 4563697676) (lf 1564855) (lf 1564855)) (node (lf 1974511) (lf 6174621764) (lf 1974511) (lf 1974511)) (lf 927831143905607708)) (node (node (lf 51131384569869) (lf 14965882916) (lf 51131384569869) (lf 51131384569869)) (node (lf 8043744303020015894674) (lf 81368827002900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846315707) (lf 11274616856)) (node (node (lf 8486322021408760414342) (lf 6376095812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68725718556701) (lf 134148203773988) (lf 68725718556701) (lf 68725718556701)) (lf 3473689) (lf 95668786282536))) (node (node (node (lf 1122313) (lf 13825409102) (lf 1122313) (lf 1122313)) (node (lf 16443187379) (lf 1044909887320358920) (lf 16443187379) (lf 16443187379)) (node (lf 7181262891) (lf 1044932977064640562) (lf 7181262891) (lf 7181262891)) (lf 3277149)) (node (node (lf 10182728842672787832836) (lf 101161445556236) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127008023109831) (lf 101159633616908) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 1098987168514932806) (lf 16846315731) (lf 16846315731)) (lf 13087752250)) (node (node (lf 1564833) (lf 945860936248999974) (lf 1564833) (lf 1564833)) (node (lf 119311307530389) (lf 9002902902068126203924) (lf 119311307530389) (lf 119311307530389)) (lf 1056863) (lf 1135026961187029016)) (node (node (lf 31338833158153) (lf 115455096930378) (lf 31338833158153) (lf 31338833158153)) (node (lf 1585337444088922144) (lf 972878685722312742) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3211559) (lf 9298140890235679752232))) (node (node (node (lf 11476885643) (lf 16912449656) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 1044909887320457224) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072817) (lf 8560181064089500958776) (lf 2072817) (lf 2072817)) (lf 3441009)) (node (node (lf 12282159251) (lf 860278798225293332) (lf 12282159251) (lf 12282159251)) (node (lf 12175328519691862294538) (lf 127550328897548) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16443547861) (lf 9663873040)) (node (node (lf 6509830161) (lf 14497079344) (lf 6509830161) (lf 6509830161)) (node (lf 135804116164807) (lf 891803990382395428) (lf 135804116164807) (lf 135804116164807)) (lf 2105473) (lf 1135001674567352348)) (node (node (lf 127555698237576) (lf 14497079388) (lf 127555698237576) (lf 127555698237576)) (node (lf 1925351) (lf 828755793683021866) (lf 1925351) (lf 1925351)) (lf 3326259) (lf 14631141466)))) (node (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 666607516205088776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047274567) (lf 108856349261872) (lf 7047274567) (lf 7047274567)) (lf 3293511)) (node (node (lf 11745222791) (lf 74773166129160) (lf 11745222791) (lf 11745222791)) (node (lf 855786745484361882) (lf 1098953083654471688) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911055) (lf 14496120892) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 14698127515) (lf 105014769303588) (lf 14698127515) (lf 14698127515)) (node (lf 50033618231379) (lf 81370034864148) (lf 50033618231379) (lf 50033618231379)) (lf 13872528070710125199416) (lf 119856431841296)) (node (node (lf 88859811120682653817520134) (lf 6376095804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 137453853434066) (lf 1044936275599491108) (lf 137453853434066) (lf 137453853434066)) (lf 3293453) (lf 1080949680529866780))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (node (lf 1369155862660448272) (lf 972868788104249352) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8121098345) (lf 108857825738800) (lf 8121098345) (lf 8121098345)) (lf 3162451)) (node (node (lf 10403094675) (lf 1098983321566609416) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 127550328438796) (lf 581699) (lf 581699)) (node (lf 17248952553) (lf 1098993765584617540) (lf 17248952553) (lf 17248952553)) (lf 1409187)) (node (node (lf 87971467575444) (lf 14967046180) (lf 87971467575444) (lf 87971467575444)) (node (lf 1744981) (lf 1044916484390223892) (lf 1744981) (lf 1744981)) (lf 9298289549712696230074) (lf 131952938975256)) (node (node (lf 31338833174565) (lf 134153237332036) (lf 31338833174565) (lf 31338833174565)) (node (lf 12839492374438441811996) (lf 1098987168514752548) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3490077) (lf 837761897721184296))) (node (node (node (lf 2751668233) (lf 131955623329876) (lf 2751668233) (lf 2751668233)) (node (lf 16376070322) (lf 828737102253850632) (lf 16376070322) (lf 16376070322)) (node (lf 1925291) (lf 101161244262456) (lf 1925291) (lf 1925291)) (lf 3408225)) (node (node (lf 14295408787) (lf 108858027065356) (lf 14295408787) (lf 14295408787)) (node (lf 1035945575395639430) (lf 4563894284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007157) (lf 118761349414994) (lf 2007157) (lf 2007157)) (lf 14362894422)) (node (node (lf 1564827) (lf 1098983323579875366) (lf 1564827) (lf 1564827)) (node (lf 118761551708308) (lf 8560235087493820203028) (lf 118761551708308) (lf 118761551708308)) (lf 2105595) (lf 7822176177757792567324)) (node (node (lf 57728186064937) (lf 6376095818) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153045214564909216) (lf 1044926379994873894) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162411) (lf 9298239969427482083368))) (node (node (node (lf 1206973497100812292) (lf 8265123246295321624660) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651826838) (lf 118756383162376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876141) (lf 118759604584504) (lf 1876141) (lf 1876141)) (lf 3539313)) (node (node (lf 14429905047) (lf 105013293121556) (lf 14429905047) (lf 14429905047)) (node (lf 12322920488879339913230) (lf 891794094777729044) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8121147447) (lf 774711504548462608)) (node (node (lf 123156108116112) (lf 127556167467056) (lf 123156108116112) (lf 123156108116112)) (node (lf 9076798002144061472918) (lf 101158828245028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034801) (lf 113260167282716)) (node (node (lf 102816082665643) (lf 134154915053663) (lf 102816082665643) (lf 102816082665643)) (node (lf 1990891) (lf 1044928579018194986) (lf 1990891) (lf 1990891)) (lf 3522871) (lf 16912842876))))))
set_option maxRecDepth 524288 in
private def p21462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ee11b8d268cf30624696466788ae34a232dc15719fd18f62098196832b06040ca460f881e34720c7c181031d087e159821e83fb06140fe41fb830a07ea17cc2c105f109b6158826c833f060c0cf419d83060672110c2b304410bd616082f4848b061c12242cb857a0b2a16ac2bf05a90c96161832486570b0c195432785860c9a1cdc3c307350bf61e382fc8b87183c2e146078c1e181a2ffc60f0bfd16ee30785ba8b57183c2d5414f8cce053a2dfc6670b7d1836333863c8b53199c2d445b98cce16e22e9c60d0ba5168630685a08bef18342fb46598cb619622cfc65b0b3d19ce33d86788c7719ec31d46278cf6189a324c6890c91189634486248ce31a5c34a46518d2e1942335c69f0cd5164e34f85928c9f1a7c32746458d3e191231bc69f0c6d180634f86008bf31a7c2fc466f8ce61a0232bc6730cad182e339860a8cab1a0c32a462f8d0618ba2f7c6830bdd1676341859c8bdb1a442f645c78d1e171a2c6c68f0b1918fe347863e8abb1a8c2ae466d8d421572335c69d0ab91166338845887d719b41f545c78cd60faa2e2c66f07d5053e2e2814e8b87171c0a745c18b86053a2c9c5c1029d001e2c980068b1b16340034295855e0a5214bc2af052d0e661e1839886d30f141b4436b878a0daa17fc3c705fd0bce16082f285ef0b0417b42f185820bc2194c2c3065135861e083d487a70f041e942a1856a0a826a7c1891a9d350e15a8d429aa70b1c6a94d23886a348a54fc457153d349626d8d249a230af46884d5f82f6051268dc0491a3533f615c8cfc84530ae4114422f857208ba182c3cf0609082e0c5820a841f062c107420d831608321cfc3cb073d09ee15b827a84ff0adc13f4281856e0a0219ac2c706690a9e15a82a6853f0ad414f41b7831206da0d9c189036506e60c481b88423062c1084cf580ea33d219ec2c706790cde1638336836306240d842df858a0b7a1c0c3cd07010dfe1e6837e86fb0f341be4279856e09e213ec2b704f9094e0c682528427062c10942dd858a0b7216cc2c505b10b6e16282da86770b1c19d437b879a0dea1d1c3cb07450e861e583a0874b0f2c1d242e1858a0b826a6c2c71a9934361e68d0c9a2f0adc68b40bf831202fa6aec107161f19842dac6890b6908ae0d881b7085e08aa326c6670c9917ee34485fa96172c2c58742e180a610d41704d5b831a14cc29682529ab3027c04d802097cb2c7c613813115a12d6e5ad834b068e2d225adcb5b06a632e2586c5310a9d0ce6163833896172c2c586835317c92c2e1a58347161532ee1a58cba9aaf0d4c1a58cbc9aab049c672c09302d10a8629982a096072c0c5d78afd068a2eca1ebc3c107ad1136215844c892b330c5b2834f19d1124e24a8493080d332633086878d121a1a3a2c3c102e20ecc1ea4287850e1cdc14487b8850f0a2c143874497df10ac2244be996d633241a48ce48673136c19c4285850a1d42587cb0f17de0d245f44339819a0ce2151c2b505450a163e582851079354e061833a87130f341e483889aa3094c0108209024a0a926a7c047036d35361e583cd0669352e219842f0ae935260ff82a08487061c1214d47846a20ba6a2c2c701860ce26a1c53305452c0e6a18b0106822c0a6a1c34f06922f026a0c2c7067134fe22d84069a7b00e40334d3b858a10a416e461b831210ac0d945e78c36179a69cc089044134de0bc8d34854b0ad41524d35823a0502116c2b9045934ce1148cd3894212742034caf99a6330c1738cae99a70ba41728cd2953f061403981fc8c2f196c30b45b18cb616c2548ca91153e0d1c5404d3187ee0fe429f4d2f87de0fc429f4665886a1992696c417085614ba695c5df0b9134a603981fa8be31a3c2f84d2784661c4a692c0cd067909ae158826a9a4709bc3324cf98d3e179a297c52f0a5a101a0dac189036919960c48cf887bf199c332414587920f7a0a1c14302a205120cac40f0329348603b83fd07f60fdc10981210041347e322869f0b6534760ea81929a370fcc1f682dc832306040c84d158302345268cc2e318d5165e2cb8c6a9a2f142c07f827c8b2f346c2048d170c2e165c2e88d189a3700c456c4d179a2e106c6414d17857a102468b82ca9a332e6c0cbc181032d345e1a68c7e8c5718ac34786109a2b00bc0cb4d138026002c0324d11882200d41a982ca9a1f0d2c05c80d89a1b142c07f837c9a17173c2d7c6730b5d3426315868f0b35341e07984fd1a0b042c681c51d1a0316e4333868a99ff05540a9822d0ada09fa67ec4990459190e15880f109fe09b428e806b8bf21a7c342406980d6002403440bf8856079c138804f036d02f605f80bd02d118ce15c822a8bbb0f3c25183048b3316642ee461f8cb6187a30ec55d09621a7430dc69f0ce917d6347862a8b1f163c30d45df8d1e177a2cac5950c8517ce2ca85f48b23164430e45e58c5e1a0c32045e38bc617922ebc6910bad089e15c82268bc7165c31945e18bae1a442f045d58d1e17522d3c5f30d06178a07ec6630cf6169a07cc0f901fa008267dc0fb01ee008267cc053036d33de0308063004133d60c48223041533ce0a9815b028133c60aa815d028131f61a6834118f92a2617182e91511064e0c0819299df1ba435482350d992866025804f02d128365068a19004a00a45514a19941a28640178a0a941b009c01680331419) (ReplayFast.packedGroup 6 0x260c4c98e37056a082c3f7829312cd22fe15b82ad0572186c0f48e1b1c82274c45f4e4188320ab42158e32805700dc01588a693a70b944e94e3f87fe084a704c4191c6527c615a82b71c12094c26889f09c7b0b944534e3b80e2269a71cc417088d38de10a845f042538d612f8e0905ca2722719c4bb088d256e3fe82890fd522c617182e91161082e15a82b7057208344ad820a8c97192c207840d1259192e4dd8415128918ee31d864a9c63099412f82b5056e38be06082529c5b34040834e2b846a37042f386829c5308d44124e278372011c0fb4e25899e030c1ac8d409c4701bc03f4e1f8b920642478c45705e9009e014802711e1386e15b82b912bb10d402981b892b70fdc00981b892af00dc20a8951859618642e98196929b01c44a9494986da247602482de91ef01cc22b82f6919301c4041477d8c2e0b2a156c951123a0ab44ae840f11ee00cc0cb85d10b3e033c15a815702be0ae44ab894d119204ec098877d0526252422f821300da020a4abce0912b6255a4afc2890f15256e48e82ad12ba103c47b8033032e17442d88e1b12be03641a2895a92bf257c47b4e1d8bfa16e408349538ba2167c041494b903e0a243a142ad855a247420a8952855b247447b8033032e173c305894b1c3a0ab44a8495f826a256a4a5c5411c3e23dc4a5895f12a60cfc20c834912ae388626784f89c3f247447b8033032e17442d88e1b01b223dc70ec95b026623224a5c91d11ee00cc0cb85cf0cde252c4ad835109d215144a8494b898a252c4a64e1b817202dc4ab894d1c130ad415b894f819a136c129494b856a0adc26084c304a603344ab48f791ee24744a8894b129a09644af84131c36065c2e7866f1c12253a70dc91d005e2322704c54512b5253e15a82b70182094c26d89570982247412c895f082613a41a389529297254448e82b50572382422f88c91296084c017806d129e17442cf8e1a929f24740cb818f082607444af825b129d386e48e802f010604dc4ad4e19831e385e2ce807e9c13254410a82b50fde38447044e1590e60a2441d4e138ffa1fac144873a9c230ad415c8d869c1f01bc041459d8b3a1732706c36d1a89382e33785ce9c130a4c4a44e07899e354a702c2b70572380e02381b09b8312346e04e01855e14a43354dff831606241144d9189b236426fec5290a9136a60108d591b5137ee019818e9bf318cc1168203034a101a6fbc4fd0a2d36f60bb808b1b7a0f5a6fac179028135d60948d749be705d402d8b0e8127024c04a8020852b044c29482949be314241404def82ee0f5a6f6c0f309fa0da2620cc4105ca30da6f5c24109be098a3e9c3b50fa537a60eb8b8e9bcf379c6f48b9f03a6306a6f4c1e103b62dfa6f3ca4914d607545164de582ea17fa334c6610cc61a1c339851d0ab212aa2ffc3d719d217fc3344de399f60084124827c9bab0a246ea4de18fda33a614480f109fe09b2668ccd119820b8c6744aad826a04dc5564ddf992e323c1718ca6902b377c40a83a90eed377e1d383b50edd346621f87e098e7320468c8c729bbb03fc1c04733874e1cca6edc5271a5137660ba810a9baf13f428c4dd581e237326e9c1190275032e06580c702d137460a08d35023608426e7c00b0026019a6e6c5811aff05d46bf4d9980b636626d7c0f51b5d372e22f820e9adf05ec69a44519b5a04a46b782a4889f113c1f684509b93027c0d5822c8b830cb41be41038b8216d4081419f807e067a6d8c4a31b61371e11381630501371602d810a9b87149c2a44dc1846a12ba6d5cdab027136fe01c80649b7b0bf431d86629b7703fc1bf4db9867a0d8a694c57d1a5136de6ac822c9b6b0b1c1d04db38ad208b26d8c0a3045936be280826a9b5b049c1d24d839b0618e26d5c5bf0c0936a610086329b4b068411482270ada36926d3c1a1045a36960b1827e9b4710d402982de9a93028c6a44da189460c6a6cfc057033210e40fa4d93856a364a6cec0391722008268ecd1d1ac135be6b7820a8be7191432e83d686f70e3c1bd42438232046c67b40ef81de03b412185f3000d0a5e08982969b37046408d8020852f0aa414b4d9981e2042a6cbc11f028134ce221805d1a652c3e1eb8b0f0219365628185749b2714dc1518d9189aa15d26c5c11d1b1514ee29d82a49b1f19846c6c62505d5349e0b7869d0552349a6c5c1ff1ae236262b482a4852f14a414b4d8788be0832313c6270cc536160d0827f02c633f26c1c64906d502be02d80ae9acb35942574d8182ee016c6bfc3d7161e042a6bec057033207c26bdc227045a12741084d7999f609fa6bbc09105fd35d629e83a288eb11d42034d278a520ed42be8d269ae7025c6b8c1ff0c6535be09483a48737045c1cd4d6d808e06d26b5c11f07491556094853d074912ce06a8138895b12cc2aa84ac9ad3025c3194d678a620e926b2cd5107ad358e16782ea9aab35846a8c3df0cf91a8e35180ae9a93128c3194d3989220882699c0af0d4612c2696c5950c2934a66b08d278a923476338865e99ff073c5c74b91808601140b44449882e11220a7c14f0cd91a8e2d5867e8d43022c057469f970610445c8469d8afa1a5e1da8d608d2b126411446078c0e19a2348c18d1aa108ae0c4822a8d1f0ae469943d58b020f52321c2890c851a261e58d548d070acc69c468185723522142c2870509)) (q (ReplayFast.packedGroup 6 0x10b416e4799809a05a23c9c1a704fd078e0ee81e31bd11e461a6835316d11e36210819c879f009c0e081bd115102661e7809902d119be6ee80ff06aa0dfa2f9c6550c81126e1d98b6287d3126c20343898116122c17f432389a213e2190c533048e0a8c0ad827885c316040ba85f31bd90236046866f05c102363c68931081e0c8c04683210066064c2e885b100661dbc4d780b9132e036409a89b8811b10e41c4808c86471e341918930855b0e4c1f482ac86430b84171833f06411e3617182e08edf0d546a642e19c820b82379ce0b03250e261ad8388811b0234462466f85c626ca275c4eb0f41183e09b808289d722541d48898891f00bc307403f884200fc0e7819c88b3117c108408d93fa023448184591212222417488a488b30b8c481408d9c820232191c1d512e5001e16089370176001a046c9b3011a0c8c4fe840d0062123c16586190ba6280422c8515132213ac49f81c3032913ae4fe82e112b2139c17388b685c30f341e7895905c2272a273c03903ca38d2247c34d140111665008031081a0f241e5834d05961854337845906ba220c44383a709d511661a6840d079a0f2c06184e706790c8e19189ef1c8e27ea1cac0491a790c8e0468323063a39041ae408d93fa23d43b7808d06470e244fd408d811a0b4e169834106430e244d942d39a9a0f241e6838713d5023604680711a9a0b4c1c989af081a00c416586190b42020c09b899a85fb117c24142d3879605640b0879302821e32161cd51095d02366a689d913c226ac206803106820b2c308863f011a22f4492408d93c235344ec834100621034165861105860f241e683cf072a1e4443e88790de60c84191808d0f32271c20f82d30b8e1634247806f05fa183422c4799879a0f3c16d804905d222d23c8c9e102b205841d383a90f3205043c8479982b2058424081410ed91e4e1e483cb0f2621fc40383b5090222123c9c3c907960ecc1db88130902224a3b7cd4d02b2058448b890d027a24441c983c907961e4c403876f0766204a3c9c39311fa0f241e5878d0f260ec4240879891eb27f447f8917121a01c447a802f127617442cf808311fb04dc47e493b881e345249bc3931179249612c898491ff0d6419f89fd11fe24c44a1893b126e103401882cb0726184431f88bd04b2249247fc9fd067e0d6c4d9802f081e0b2c20786190ba623fa4fece4113f9001e2ca80069c93332428e4e4786ae386a722c4c509d1390e1458d069c830f241e6838c91130f341e78a02811f0f241e58791110a0ea4444408d811a023c2c6475984fa09fc12587578352101a397c72f0eb21d541da87568eb30ea41d787589c7b34941b14e3b9aa212c271ac04700cd386e1e683cb1a5935362678d4c9a5b030c19b4d25858e3492501c04905b5274e2c38d5e8e8f0e9c3c6473385521d1a398c18903dd0f561e083b109c60f5466485188e5f1cbc399873093a30f6c059831a939b032c1aa8d40939301040ce43e987d20ca24dfc531073d26ee038807e9347108401f819c833f10840cf49838a163772014c02f0052284214fc205024a0a7a2f8c0bb048a17c40cb49699a5a0b2a2e5c5d70b95254601b8415059517c62f885c8917b02ec45e4905882a23fe01b8196917b132419445f7806e25422e2c2450bee17122d7c0d90b5e185416548b9818603a2458c3ff09f116662cc8618915b17540ce477d804e0ae43be42f7806e0bda450c4171c651df610c87e285ef0bdc0c944e78982139a17bc77d0ba10ab6038839305ed00ae1fc81b8804f009c1568e1b1142015c01588b8914322f44508027081e065c45e88a1004e103c1568e1b056e0ae42e88617115a0b2c45882e3008e06e41fc833f055a386c2b5815f074a27341a0834f1392354c48248ad8ba2167c15688db115a38ec023807f0106029c4da81331b7e23fa45ec8a1005e00dc46d4027917a22840138037137522f615688bd1c0a06ec01388a1031e23ac013898312d201bc450802f0b9217442fa859f0c2e020c32589bb13c6280c1658457075a0bda4c1c2ad056e0ae445e804703720fdc0138e050376228415a8213134201b4475802f031e17442cf8083126704dc50148bd804e22f401589ba917f011c6df48a1914224b245cc8ad05ce268a450c027055a386c4a282e31265186e11a87428057009c1568e1b05d20b944e84027855a260c15680270826105445f4027856e0ab415c861b03d200ac01381bb1172064a013c033004e228245cc8b900560ab415b82b9085606e400a861b03ce07a42e88617137e228401989d293e3133c6a049d3915a2284165834913e209724dfc5d10c2e00ac1568e1b004e26fc16582e5120a0d3c4e649bf855a22e445fc42b1c1226fa45cc02b056e0ab415c861b037622e40138193005622e42e88617117e0ab470d8d1105ca241245fce3d117300ac15682b70572186c0dd81e9114200cc0c985d10c2e3444456402b856e0ab415c861b037607a445f89d3082638d4456802b0326174430b82cb069a22e271ac8bf13a6104c15b82ad0572186c0dd80290326274c01488bf0826137c15682b70572186c0f38e1b0ba2185c71e82cb068e38d271ec5d10b3e00a44b788db015638ec03f49d3855a260e15b82b90c3607a470d89331c7a24b24b3c2b5057238da45fc8bf055a0adc15c842b0372004c15a89bf04b2) (q (ReplayFast.packedGroup 6 0xa340fa4eed849609ea763c3a30fed397e35f86c3080d268e2c182390fd6397c2f58dd5010a17544d14e57831a0b1c26d84069b3f37946ea8d9f0109392e125827c9c5738ac24c87fa9c5712645d183150e76128c3d4844300be1fe40ba8eb10cc2189434382eb05da0b3472587fd09322e8c5f880991c56146c6ea8ec70fd60d4c72b87f29127140407a85690ada19242fd88929dd732040ea8b9a9dd32ef41728bb49caf260c163832f19a5368624c8da09bd310fc6f44daf83a62f1a5f8c18b0312273228fce5703aa147a449c3691b5e0c7412084dc8a3f06f45f8451b8a3e154c28d41dd912607746f34ee19dc220c2706c5811c193b9e03a820e9dcb056c1c04ee38122360e07a8d829dc320bc27188249dbf06640f74d1d9a3a37f26c1c2cf0a02360a76bc38d1dae0e3a76ec20f00ea02d2520c1d5037a290276dc5250336171276cc44505d93b5e19689829dab07840e381d316f53b4e0798104813311cc04c4ecb851a3b2a716ce2d0a313b466ea82e701093b3e2c083d69d9b1c1c3d482310fc53b2e1238d169d9303fc1404ec78b0224326becd7d1ba93b1602b81f09d8706840f749eb887e27aa4ecc4ab13b2147a75ec5b90d160212741c24704c539260a883a29b07360c17f409981321fea68fcd1f021503f618a8816813303f475484a301321fc43d483ed132e015c24287fd0e76110c2bf84ab0cee1a1c32486250b6a0a2c75a8e490a3e042417687f506a622243f983830ff23a060ba89ca96cb03c41448e9f010903f61f6809916ca376c25189971d7a11ec25184850e0e1ff43ff857f087e12ac33b867d0d0e183474080fd1c923a0c44483830fe503f620b828301fa07ba5b2c3151d7927862bf89e096a32d245a882e316c93b060d08ebf851a07ba75ec4850ff21cec0ba8e8513953ad60798eb49d77091c6a1409981321fea75cc2471a86056c1404e5b81e209aa04cc09917460c5404c8ba3090a396c3d487f90ed6110c0b889ca9d6f16046f24eb5859e3ace27e836a9d63160c1eb4e9781e2041a73ec58307a5378621f89ca81333a5c04c8e7d082e07c40fb881d0e1a0a0c39f81a10fda37842fe85b911e939f620b8e7c9d5f033c756c24104c5397e3fc873b02ea397a745c14b05fd397e39d87f90fd61ff42c185fe81333a5c18a8098995f32bc72f48ff887e3a2a04cc41703e208942b48e5b08f602644d583a502d61fe43b587f70ffe23fc15482a50fdd3a5e74b8eab9bb61fea754cdf90ff53a9e17482e717553a9605e81009d4721bc4f588389d4313fc144851c9397160c4e583d69a0b13fc0788d049d3f34040854e9d8b0635fa74dcb67069a2d8a74cc38f065a0e3274bc3ef07da264274ac42305a93a4e2c08e918216340428c4e8f81fe09fa746ce8d0325387e70f89c89d1b173411dc5ef04753a2e2bf86429d1300dc0c948ad915a1722743c01500c93a1621f87fc9d07138c28f4e7d9cfa07da740c7f10fea0b3c1c4471f874a1c7a07ecddb0342384a056c17707ae03f405649c98846272273ece7d03e139fe3f584ff0a3a1a2c2dc88f50e0d39f63fe8199087e15fc146873b0c861faa70fc5d51c3d39e60178e791c4539ee01780811cf316740c94e77861e1eba0a3c3831abd043628f868b0b7204260868147021139d61a989568bc317843d8870d04621f9a5d1cba30ff539ce16e809f044d39c60908cf69cdf077c0e28b7a9cdb0a2c3a74a2983ba07145144e6b862a0e32734c0450701399e1c7866f0719399602981b49cc728a40e48a369cc328d40e38b789a0713fc68188f487ab13fc1ea4e5f95322a2453f4a8b95162a841718a849cbb2d343c88b6c9cb705e404c4e599b9e083a72bcbc703922de272ac0671ca7011c02282809ca31604381c17507ad17867288233046e1c0a0cec5e10339394637f82350f49393e180805305b9363637f805f0de918e66c686389c9b28d45d882e51771358e1678d6306d619143114e4b8fe20b3c3fa46278c4e0f5a724c7fd0fd627ae2bf89ea9c8f18941764e2b85161ea2706c1711b5135766ae83d69c0f0b3c1b54df98f5208cc3f14de1833206846f04de9888a1ec204cc0991bbb058c05a4ddb8fc608d43834dbb81960cf26d4ce4907ad02661f783ed0ae626ac05a8099012e12926ccc33f071d365e1ef83d2810b13fc28e4081810a00040404d4d84aa04ea68ac0491a752e8e38382370f512c3e08e82a2940301b403f49ef85161cea4f5c4ff13c312ac28e89d98d0e19da4e6c097044d272e33186730955271e11284a4800f01c400349ab82a2057405a499b82f204ea4cbc04905b9264618584a4930b0c043d0497385c62e8a002c0d9000a020a4acc179016924c63fd84430f512496009820e800f061c00345f1899217c23b7c76f1399245e6ff8da89223334c6fc490d82ea2c3a484c06f0c1d0f562bc83d491ff0e9c6ed48fd891a38aa47ac1731b31114629e845090f3109443c48c5805e064a45bc033032522d601882ca8f2703ec3c9466f8a1619ba0cfc1cf033d00a601b8028852b0aa414a48a586ae383234ec17b1b2d199e0b8869c830b0614333489586b2381a2fbc415069e17da449cde703a2077c51b48898a1636ea443c425084e15d22c6c1810b1a17240c7426b89fe09aa442c11f07450fce1fd83f3088d220e02882da90f3116c20b84068f43) (ReplayFast.packedGroup 6 0x7bc023895a9afb16046be8de49a8f033419d483b9a8e20ea6f1c7891b9b08d43bc4da18ad215b4442c247110a0a8a664c875046a20c24c8cda1199226426d0c2891a8e38526c0c0411d29353639286f705121c526a3c235103d34762bf872299cb15e443a4cc9846a21d4664883a815b160402d8d81029602b2664c8f50af23af24c8c82d0afe340c40f46858d161a142dc85f9020e3abc72d4731896a367a38ec7310e39150e2a187208e63209c11a88668a87150c436466b8e4a351c439461b8e9e186c37b4543846a20aa24fc0c306b905ae06d813a803b0c5c22d8d9f003a0c2c24f401d807e05ac00e449f894a10bc75f401d862a0074242874d0ea238b46f0874e803b0c5422d801d051a3a2a00ec03f003a05ae10a81791b42367c030856912b607bc41e8cf319c9007668e816b1b42367c22d806300c200fc2b685430e6233240f7849f12b619ac23e8893042a38ac00e8ed1080d19ae04a803f0ada1e24374887510da37e46f18991109636f468245439a3a36840b58057007e1214141828d0902025441d886d01e213fc15883c102ea376474985b30b6a19ac3308d610a8621d268ec16b10e534161da8d1c9323091c14f416b88b63a2c01f816b042a05e46d080570ad21214141828d107a339407589911b9a35724c8ce9d10dd20f608e8d4d054505ae0b5845b1d1505ae6d0883d0afe018c0308057090a0a0c1468ea3087e26440b58d051071264602b80b113213a8e7168de093230a0c751803f0ae615c40b4845b042a34844c84ed189de092c12f483d9b4221bc22d80571d160a0c1468e9d01e220f2767c20500f133962b985711c563b1c6724e71824a39c2763c0771c553a8e2bf80eb1b9a1e1c21f816d1a0e042c43285b901fe1a2c04288389d170c2c664ccc9094a10bc0f746278c4e0baa73fc18d019233da727c3fd08061292424c78710920aa443849d9887e15fc4ec4da1896e116c6d040958b0221b202ac09500a938b60b881750e59066e1e2819a994f329c64782e914e538ae23082129bf321b40ba874e9bbb10b416c4dc782a637721fdc3ed07f536f643a87890552212a6d5c0530f4136861858da09b531d340b687869b431294664842f03e1367e20b849c9abb21b421f8ea2999315cc2b485710ac6221c24e83fb87de1292082c3fb0209256e2b985690ae2158c4ad4b0f887e2a7466a82e5198d28fe004800b0149013602682dc86d713f41678e8b06d5268e22287c892b7352c0dc4893848e350c442c15b04f9203e1748a149007006c07445ff851217fa3fbc013013e35ea2ffc57902da03541cbc4e3072d1766277823c8b8b093c5874593831606240c68dc68a4b10b47274523802e0b72249c06b010902de0e98a3e807f00fc18980b70ff509ae1fc83ff0949044627f80f1056615e40b685f90b2619ac674826b02223b6a200c7a107010e5e07884ff1c5900fe05b87fb062e00fa18ec125041d0b862b4832d073d00fe01f8706847713bc2a7403f807e1ff439d84010ff205d47668ecf0cc21a1c170895b04761faa170c03f0e761fe40ba80b70ff6125c3f88ecf0cba16042428dbd01160f0404c85690ada1c343f186c30566124c72580eb02b603fc2c987f505c20c741cb8ec688031c1c3fc858102ea0a0c05b84850ff6125c3f8808b1d9e198432e86870c6e0bfc2008ed10fd5100601f828d1d9908ee2c08d9e816f02dc39d419b89fa3802082c401094902de11d803f016e0fe425383ff132102de3fe810512b61fac2ec84ff0afe15a42b18175016e1ffc76786610d0e146426f854e816f05d41e084ff01e20ac42bf803f090a3b3c6ae85ff0cc219740c185fb0d0e3804335826b0fc614642918525016e066c27086c10b891cfe22d8482820b1cfc3a281048fdb047412382a28e8b03940a1473f84760c543b5816d0ffa1b243fc470d8312063413d46c9890a37821f4ccc90a3508f62b485630a9d041611e810504760fa43fa87f30ffa15a4170831d063e22143fb4105847604141f4c3150ff104163f9876b01aa05b43fe823d0fea03cc2bf87450cc216d40828057007e129c754828d07d207b22ecc5d90ff11b1e1db85eb852a0aa40898daa8bb30c5411d449d884a111a1f4c5630ae615c42b48d4b031202641f4423d8ac602642b985690ae215b411e8e8f0312352c1f4c6c31a7d08f601f828d1bf108ee01f8dda81fb127c1f4403f8132085c71581bb134608ec053823d0bd6175424c80fd09321cfc24c881d0b021b1c3648cd302ea00fc4078da10fda0a242ec403f82ea126440e85810946127425082170ada1c343f680f1051213fc6bf803f1bc91c362238eee807f00fc6d445d987ae224c330423b8932268c11d870c84db093c151423b8932268c39f84991346207425184991346200c04580991c5606ec10b84851b421fb414484ff01e223d42d985f90c6e09b417f89c9047617626d0c4990d8e1b24669856d1b41397e2b98571017a03a24d1c9a3062a1cec3fe857f087e0264250849d1cbe38ac2b68da112b639fa776c11d1a8536861468da091271a1c44984df1bad268e4d187f89d8b066434585b91d8a042a6d0c1a11dd9268e39d80991b421ff425187f10932128422380a7042e38ac0dd849d0ada05d476786610c921a1c75a87f51dde256c4d14eef83423bbc07f89970502395c4c14eef8342)))) (q (q (ReplayFast.packedGroup 6 0xebc4344dfd911e22641d7879a8dcf1b9c3e349c7888612b2230c461138d378e0b98e8a812b15fc04a4dd78a0a392a6d5c2891cb535de2488d769b5314c46b54da18a163a3a6cfc4351cc903be07880ee9823306c6088c0e9afb01247344bd397a606fc5c74c1185c630426b2c1c3179d357621684069a7f003400a8066803b0c5c240801c9987003c00b8066803b0c2c00e471f892a08ee4ab8cc2803b34fc00e871f047635746b1c0490f41357601f84b29aab080410a4d51971631340e18bd09a8f21743c083a910b534fe11e831515e1215601c8e5e8cab011c42a43a382b60e8a309c3b90caa184a580cce706922db241acb01106a2c1a580c34706a62c0267fccff16460d3458c4cff86a20d3c61c4c4198a230fc1718c34847712dc11d42c38b060b0c73e4c3d812e02d2616ceb9042506ce21781b29483305c64081e114cd12be2c18d55095d076e52081da8477120411d49c7885e271a5efc7a70f5e1cd46ea87b28477007438f803f0d26116c2b48563058a10b418087a1002e11ec11d840696e710b418084a496bb306c60782e91491284e50982e3142d2c7617482e519b12bc627a838e91e301cc4784a95869a0d0454a4a4f869a255a520ced51482398a51cc1ab051d21b6436828e944710445e6499183ae28e24adc957149916f613285bd04bd2206132886d84de098a42ac42f0369212e1ab88b88d3f1a7c2098415187120f641e8a1f14460d1c513483d907a0d4c1a48a94907b2a141a58a7c906b0d245e147ed989e0d4c58e41db83b6295c3f68a2a83b7076c67f8b6e83b7076c0e08bd29053295c0ec8a2a8fdb076c0e18a3889d3130c27441cf839e29dc51781c31479073e3f68ba9039e2dca3f6c1c103b62f7a3accbaf15fa0d2c5db475794a62f440e08b8a8e3f1094224471784661d0a373c86d046620aa372c98307191b2661b8957171d1a5e140828e8d271a4c52b8a4f05c62932349cc4105ce0ba4616466794a62e2c0ed8c4c8c0f294c61982e51879136e26d8d468c0b01bc70c459d8b3a063a301c289106918067168da8820b10fc258401d862a11dc240801d0942128c08289970ad2158c01f8d9f0a9e13d41c784b28bb32d741a38b4a820b00745f88477062a371c6cf81048ae308940f64105894611ec2b681f11b56176466982c707020e34657401d803a11dc6fa830b023604644d581051c9e33da259cc4d187a0b8c619401d890211dc18a856308b615cc2b48571061609ac0828e4f094a21e46a581ef003a12ca2fccacf189a2e2c5fd840f1cf117ae73e85c59aa212b22dec0c101d112ce24285bd05060a342598e2d0b0235943fd45bf85ca2bc22dec75110e621bc0ba84c58b06359224dc0d5093512ce2428d5c87ab0a343868758863b0a3438680ff1d1e392c3ab42a185420c746a14331871e0cc41c642e184a6098a14bc6670c0e0a5a157c43d0e4d0a561728ae88437062c10a4111822211e401f4111807e1204088413981e63a7c6eb4111822204e40bd801d007e33bc157821503160a5209cc03f04360074335861b0a860b8466481730ad2121410a84b31d8e04e442583d5074e0e9443543d58a5216041e08d610cba197c70086710a1e151a09cc03f0222116c10a801d0a8619ac30d821b05c212cc763818b199205cc677856d07aa1c541468cf304fe392c09c43d58b0215a424283d5098a35841d38143074a039444044c589fe16041e0865d1c02212a259c03f022208540c5801d0c3619ac67785690b8a1fb443c8d7c85c305cc364421b8222007430d866b0436150c75f82af82f600fc10a85690fda0aba14ac295055f3b1c0a042958ad220f42e2887912b5086e39181750d9104e60d4847f080d0446088801d007e33bc157801d0c360a540888173003a19ac1468da1027233242bc8dbd1bc620b442581130436180c30286010c920f7c2df8693098a150c259885f0b7a0ebc43582e1060e1c7475a88548b7b00742de866a89670edc25945bd8af237f2262c5790d2d04e61468da102e6007433584850afe08d46648de31042131471483b701aa04e2262c01d0cd615fc0b9828d1b4208d441082a90bf212142628139075e20a417083070e3a208c0cdc05b087e13f40798d628273044c15485eb027209042de8d1703361c72262c28d1b42208400e8cef0cd6033c37286030c02192434984c5075e20a417083070e3a3ad441144c5855237f214ac01d19de044401f8295055f15b414682150e1a368422d847d0426002c00d8e951d2621e214ac01d02221314393421b822614a415784850ada0a5414b82410436345c13e871d01d60f1427e814e898b00fc00e866b051a368468e84c48dcb15b4146870d052a090413d8261035213dc2788d3e8bf334142a144c5887a15a410a81f91d8e1c5c37d82970c021a4c6fe83af0e3d10f637d82a90e2d04a60a98144822300fc240801d0cd6186c38a803f1d7e3af410a81f9105a378c37286e7011233242bc84ff051215a4242899111ea10f42d985b90bf218043458e5b052e146412084c51096044415183c3025221aa75fcebf003a1c8a75fc01d0cd61c5430d8ebd851212144f54d7d9afa1c5241dc4ef04c51c5641d87149d5f03c43218ec501093a8e714885e9d2b0a3475f81a9080e3a4e1258df89d1705b437d4df984ba097c27880e89bcb11f4203495b83ee) (q (ReplayFast.packedGroup 6 0x36d43708117062a1b8c1d383d30586197432f86630c9e3804338867307360e642a384ab05de131c205843b08860fac2f682388a4f0c5c0084521846e022c2458d32898b271c02e86a287e7122c2624389858a0b1c27f84fd0d9e260c36f4011802211e43614019848e097a008ce6f0db61aa437486c31cee120437683f30dd215ec73786db0d52006400882c70a421ad46da80650d621b8402d852707562a441c484df0a8d1486374857b1cde1b6c1638ef9076e0e242a48dc30a410e2624586a90032004434d86990c1a19cc1c484ab05c60b9c0328a8087e71b7477d801900220b141f98065195d3bee1c186eb0d62066c36f4e779cde0c6a290c5211ced3be636182a91d621b5a737c4a31cdd3b8e36b85271aea1b8273bc39f0dc139be16280a30609337e66f8cc1068e33aa6dac11f1b6928fe6638a8105ce32c24d1cc9905ca29d22eec0a30bb90e4e59b8b3d07262ce240cc30914651f966d887a1045908ee11d8bc68f63106c3e847ab861628ca187c30f14660c2c034430f861e01246d887a1045a025c034430f861e01a231cc4d30675189e1818a3e861f18e423c830f0c7239bc02b82cd0e6e189c3e547a5848e0a02313c58102ea268c31346399b3e0c4218cc36d06c50c4618b8ebc861f015c166830f06220c2c18a87e510322004222863886230c3c73b830f0f5e015c16683190f621ecc3d28ef90f550c3e02b82cd1dc639bc18787c706321f2c3e08ef90f910c3e18783110dcd3be621f86398c7235da771c7b71cdf373c7378d9f0bce3b8c501830f071a147a771c28f154a091c71b4ecf824a3b3a764c583087e189a737c44f06223452694c3b502e234a26c7c30b1405179e2f38e6f1b1d125e24b8d6288bb116c22e85749d7b3aa45d1803f18093ace23f846f080d3ac60ff82148fa3334c203845f0c651ce63ec87d10e72126c3b24ea588b6117c6b44e3b8f9621cc11b87249c5308dc3e14d0b8262020267ec8250466217a04cc22d19fa026439f467b88be342a118c67b105a08c43914d95864609726c7c5e716e207245cf45e783aa179a685c459041a01d41164b059a1637ea55fcabf02662c126c6c1df03a22f1a68fc0f31a3e3aca602c09704592f3e6c78eb0934710fc4d14ac79b1a017402d8734954b142c76449f78b0e05124edc3f9133b0fc42234977834208b249ec7cd046e1c9a472c93d12ee00bc472497793b6267401388e512ee06f40c785d10b3e27dc307c0710c1d29261a688b4811b023476d4a23879a36524fdc32d1ae90cce6c882528247048c19983a093732fdc6028293181926d60f487310459269e20a88b493273af428e48a7804e229c0e389209323056c15145378a0a092c140426d8a6e09b24b7ca331111250e7278448838306fc0e08a48925b26445e748db846a1234456c5831c763afa379c48b1b05194675281688be300bc2f843fd87fa0fd42234647882a103c6374553881a288a2a8c3f707de111a117c18b045d13a612482788277366c09d407f815601fa261c99312de236c496802f004e06f40c785d10b3e130c09b89b4898724b401788c9134d0f862488ee2870f38a45528135158d0d2e1b183868653250c4dc895707920cfc1c789fa83f7104c37984e8833b02e41a584c3065101be037855107c60f840ce81fa8aa3064c1b485c907ce177c0fd4369915a064a18fc5530aa20c7c1b483990ca2191a4cac2b9094215d247dc99f132a0d3c47d4ef7883213e2681c2891a053bd60b183809de710a41c0406b9d4201ac6d545358a6a14e420348038016200a281c4270a06101a753cea7125d252645283f912913bc61a689f888af04cc31882f98cae0eea039c3c7078601cc22b82f89dd300540744ea7891e25c26a8c3c707863542721c3c3078a130c1924d5180e20bca2f9c133064e17cc1dd4bff82660eea193c3c3078a02e4193465385e617d432944758682255a234c46908e92ff60b980591c8528ce0298a32943328640dc4a4397fa2ffc1738a429a572ba457782e315e928c65188ea71dd128ce21a82dc942f28dc5478a17148e104c01781851a56065a518ca3714620b8c519451f8a3e3542777c50706fd135e777822889a7135c2698574975f0d0c5d74bc1868e2f02777c09b04213b6e26684cb0ae93b560f280689d8f079c2264ec581b603846ac4d39812234e26f2c46d1bc93ace0798eb29b8b05cc6e24ebf8b0637ba75ec55909613a8e1bc805105bd3a7e07081429cfb294c62682e91865359673e87c897a73a8c38d41cd9aca2f4c0ec81cd16dd3a5621885749d27221c2234e8f9cc6113a745c42b03d939f63db82350e0139a66d1822d09463772673c341069a339a5eccdff00423564023822c8bcf06f40e88bd8845f06241174221891a08842f381058afe0412667c31f059e333a1b5c48b0afe10fc25886770cfa1924306836a9163106c45884829ccb133c19a4e6383da397e21584469cb70fe42234b019602332a3f6c7ed1865148e1fe852299ff0fe40264c5386ca0d7c278833c963f33fc61a8c5306a62c7a727c3ed07ee120a6b2cc1b1aca2dfa725cc3505d229520b5c15502ba266c0b580e1012527f622e8482811b02344fe4e2d8852112a714c133026e2c5a6aec2c51ab921163bf88450552216270cc75d0f9a0aa43dd4655844a1952438c5830afa21d2434c78710e2) (ReplayFast.packedGroup 6 0x1bce27886b88de301dc0b446ef844a38aa2a9c4170aa627f225fcad315920ba41718a0f1ac62b2a25cc4f9011e132c26684b9097e078a047ce5b09f101460478050885b023c216413d811e04f234dc08f0d351176047845c8c73023c31c4651811e1942199c08f06651bb604789948dd7023c74944d3811e134a374c08f1db51b8e0478a188dc3023c44346df811e3642065c08f019518de04786368dbb023c6c946db811e2e422bac08f1a9502f604780bc83c7023c2ba4169811e05a20eec28303c6077441446d9811e134c6dd46d7811e06242a5854d08d6352c203444b9c2e24ea194c3f907e2112a047c08f06510ab62fa863f05591b5618b806887931064763408f87923904047833f12ae26ca369c3a70ec10f362098e4487930f241e6838d127d0f2e2e982c285a710fc221876682b3103401a82ca811f0f2c1e4808f02b2351a0b0c0091dd1023e169808f0daa1b4c70d86d706a2058236bc91b069e270a36ac3430682270a369c9f5069a26ba047c1590da6023c240876d02b21b4c047848107961b541d488068dab0564369808f0792120440446d382b20f241e586d30e8e1e3a369c3c907960ed41d7887e8da317d447b416192360d34481415982b205840a046cf8676133c296854e8d9b1ccc39646cb8c7a1aca233c46708e6101a362c1ef00d11b0e20b848280a301443cc413d8c6e04f235ec0a1004104ae29a829d02550f863bc877b0efe0f843c146bb870605140a985c08d4705cc02d86a3020917b621585ec885b10b474a401180221f4235cc0110f611ade0088eb28d6b00446f246b3802236da29ac0110a69140e00885028277004409d46b180222f62357c0111b3505ae008816a8d5b004476246ab802235e2234c01108d10f5600883d4863b004418e46a7802239c2121c01104851a560088e7e81fb004407e4691802221e2347c011122d024e00880928cf30044488463d8022334a31bc0111b39181600886908b2700443474553802219e2297c0110a5d14ae0088cfa81f3004407c4519802233da010c0110041101e0088406858b10fc6fb418782be0b120b8c171030d07161a081c4811b009c04641c1837a07021e7c3cf114d1406017863c89d310445244403882a154a07bc0f709d110060088217002e356218fc2891d5d061e2be8d0481df061c07742a7805e1812117c48b1d01086e267876e8397169c5b78b7f039628aa0a7cc2306823072089ce5105121464330401f84361afa00bc6cb0312062c4e686cb003e005c18d818903161a5207acaa50715021e19d8114803f028c251822e802f1b2c0c4818b044e33c43658bf11bfe06246d8818b0d2a089c04381550ada164c31b816302ba15a4202801f002e0e9419d840101ea1aac35786a70de61ab207ac6cb1bfe062c0c4822702aa005c5f88db10d2a15a40ae8985074a021c2b685930c6e0634153848508060f14358816f0d661b4437786d90de20ac428080f502260eb4295831f029d1ace202801f0676360c36a86d3075a333a358c6b71b061aca201c6cb17e237fc0c48db103161a54113808702aa15b42c986370ad2057400b8163080a007c1d2833b0802100c24086c488070fd4201818b042a120a200c56d080118de2b18145090a005c1fa8189001e0e0c24e806503b607c435e86bb1b061ae22fdc17b02790bfe16786370c8a0bfc2ac8e068a3313fc07885b50bf61a1c0838dab0a32033c6f546a9885607a46a746a586da368a34dc4b7097a3b6a34cc415081a2e3a1c3c38717c908c61188d648ce3217c714871a8cc728f45ee82e517b5197e32f8a6f05ce324a32fc2e505c629da32ec2e718c9193e53182e314d5183617282e918ed17b60f4844a8bcf12ec34945c3860a0c6a2d3c1c1125915760d081ec8a930ba4600454789163782293c5670a9d131e1728a78865715fc195443b803a3012211c17918790f4e1718b188737025c4bb4399848e09721c4c2371a650cae21f8d02848b132412242c7859e35da162c1610ae9071601b841512d224da0dfc1bf03a207145bc41bf971606fc5e842c3882a3a22149c2c31761091605d8293048a169c54f42c397720b8c5e342bb878a0f0c1954239882a0bda037c02f00dd07362118368822f091c13d82790ace264205bce61037a02da08acb5b198a2d9c1a48ce08123179c0e64011802208e4376401181221b8c08a86b507a6004436682b3058636d437083a7022e0e2437541178afa0f046cb866c81230044366811701220c4c35886e90af60c543548cef1b8219f42d480ae822f1ac40b98116822b0e6c371811502de045a08ac1150dd615e41e982c300221b34159838907361b8c162855d02260aea162c3c7060e1b6a08ac39907a60b1c36b8d750dc2045437585790712004436682b305860f0c2ae82bb8122170c16282bb0dbd0b1616282c713061b3c07886b087a70b1c2948ee287370b0c37585790712004436682b3058e0f040b883b51ac219741ef866d1c023b8a161c0110d9a123424886e906121b6a15dc0f30d61024600886cd01120244354830b0db5045e18a86a8802308e400881170dda0aec36b85290d6a0b0c18a8d290dc50e660b686b08587045c11c86ed1df21ad215dceb10d85045e08b823989021b0a08bc0110d86025c6c586d71cde1b6c1e386a5014e085c15d86ed0a52149c374848b0af6))) (q (ReplayFast.packedGroup 6 0x1aaa033c6d5089e019c139c31500d1019e13986d5051e007c6ac82150836117c282825b04ae394c240858b00d2029c49d830f00ce008c14e851f052634ac38f844b081e01c473d8cdb193e04d45ac429d803e106c147821508be141412d82b704e2195437981e31a0a0a7451146f38836007c15b86550de62f626acc069014e09cc237828f08fe24ec1878c4d803e14146e78d3f189a00e412a8e530041313600f85051102098c123824b1c6e101c2508436927731345678c25171624ec2e8859f010204dc6254d21989e312c619834d146909ce14782b70daa348413984ef0dae3562139c41b051e0adc2c5848304e61172690c28f1a4209ce1398d598a3e1ea2690c28f0daa348401c82551ca934864408ebd1a410ce619f83388bc706142f188f697f3383c041807117f113ae1e884ea8daf11ec36b43978af20e5a262c2370989004600f80108d73007c35c4d4b803e04ea105c223041527f618b89fc858b15fc16246b39bfe1aca18ec50b063919e600f86788b27007c2c947958afe1e52093c1270741049604d812488cf007c2334575833215d21cbc289072d19a62bf86689a8f0d5471046f39102088c0d686f29a67092c12e49ef9a2e06b472b425193de1ea2090c12104a134a66608cc506a22d22690c7ed146921be43787c6997f36bc54c4b999732062413c4345868a2a0465f4d059b9e38da437c74d051621ba386c27904fe063428246ab8e1a1aaa63acc6d18ea0b945344a3b98da0a9651d8c7484a3007c12882a4819303240b44cfb842a38dc14d825c82d705ac4ac4cf79a9e0fe469f8e35007224fa677c6a7197504ae05e812a95072a4c0e28a8284a3081c12882a296872d0c1314cd381f20df2667c0630a3203e40658380997701dc1094cad86aa098a5f4cbe914f232ec2ec4c8586be032c6294b71819618e251dc2e31909288e05980b102d1169e51181e282e30aa40b841c783822dfc51681c716e107062d381c103a6074451d4757899e098a05bc0b70ead2e965d28957191d326e5c08957183928d66198957171507860f081d5146906fe1ab8982837b06fc0de4c979b421fd263bc0db01c20082614c02f089527be4f787fc8aeb009c2ba4c019106367c6f882d88fa7007c0a0814300721aba05cc34501711d7e3e9875e8a57056c03c852a86730ce408a4bf1883613e249fc28f04a6097236dc6db127d2f961d983b10ed107760ee8de697bb142c07f870d1bae101a5ecc6e909f12a8e01a8aa28a0f141c21b4361817a032c1b04bd787da0fe427c4bd1856e03fc2858bc782d20a740f1496f92de2a92525cc2914960ba460e4bb981fe142c3d24b8f898622a4174897e970b2b4c56482e315952c865c78b8505c62e0a26cc4d904bd2c6e126851887a72c841e98b1a97630d8c1c74b9f812625625ccc50504f92e4668981ec96f303c470e8ce896df00546df40bf82c602fc1164aef9b620c6a538c6e914e128561aa84b8913301dc108451d8afe14723cac5810af2226214aca15052a2bba275c4eb076a0e9c3ca4b6188523bba5adc0df00412d562b782b502ca0e041ab894f06aa09825a3c45d09052d0e4a783628203004c0804b19874214fa57acd171b45284e2698d408dc7055c0b380b48417082c0aa8ee707ee1b8a508c50503c5005600980148b7f284450982e90b7d2bb602387f6836f0c542c54017842e005c15c81e3045a141421981b685ef105417b4a1195ca2bb41738a10953f05fc147827102d118de05e863695030d3c2ec4a798bb20d4c5f4401580120052511ca230a0e101a507c2e905ce32b465a8343196120e641c8a0f10dd29de1bc816894e705d437b4a2f87b60e0c5174a7189a60d8a505caaf14160ba45554a6394c60d3c1a88c7094c731b41a98c8694930d345964a2186a60d446604a1f943e2d3451282e516a9287e50f82e905c6288250fca1f05ce2d0a282c5090a0a101a523cb97173e0b8c5cc4a45946a2f1c1748bb0948719ec1144a3d88be101a080c01b020128be0b4838b0ca2040406583629433345c1c64a0f85121d324fec01d0e7d029603a80a493eb0b6c4cb83751a4205a24e6c51519290c661c68319071d22de652834f1675152652188b70a92291245bc2e305ca291a32fc65f116e3222407caf5101e2ba24e1c54f0ace10dc29749bb8332009c36f8277136711742034015802a1ac24d7c04914661f924cac6e90dbe098a4c8c2b908361ae4496848292d3105c72f4953897617b249fc10102d122de64d82e914e111c623885850d36152c45b493789e20992128c251080d24b62a686e8923710a4450491786120b62488ca2f05d22ea217bc34f05ed240e6898dca916f15d420348a7849a0082443c0c10041169672385a490f303e41c0482980f2008229ac535073d01fe03f894e800b00b42d8859f0009201e6d0838c8d2b01dc34a47d1818a04023c7c78f008a01923d8c953031d1e6670a874e8f1f09fc21384468f0707ac06c476f8da217223b6c413116d0e7601789ba837b305c5cd81bd17ad061e1ce81868b5b0a7410840d981b201a2156c5350749036618b844e817302e4099802d055a16b406c407f8aaa3492012c02500fd1d8653982e5192d049610481251b1218ca3a3c4171c59013e027804b02d11cce14c81688bb317643998b61069a2d1a399c34106862d3a2ecc5d916d5) (q (ReplayFast.packedGroup 6 0xdb441e875916161b740cf8a950b96065a07ac25501ea0a3a5acc0fd086d29de210836894271b842244187830e15b41bb8a12830f11745b98a13030e29da5a5c52f0a9d2cc60988af6952b100c209840f199529f66de843f0551126e77283a0836b126c0da4a6f94fa29bc54a4aa384aa0a3c55187c2941704d409b8a0a963b328462b8c93038a2ea2580ca7519220ba465447df9a321f7a542cce715091d963b28cde952b2ebc5db4a85997a0d0c6654a7d97962f045d9485b99da331c1a38ce28f9f2a5453e834315091d963b2834d10b51d963b28cc48ebf1d7c3e74af3961a1b3a551ce831102211c0e74a8b8ace15b42d34a6f869a0d045e14a6385ae3212431c5670ada15bc2d3485b868632e23abc4db0eae0cea36ecb011aae2d7c1a38b4c85cf2a2c58e8cb505ce332a2d6c0770b5914ee1db8762840f1b74103853a8de329bc0558ade80a301440b480750041197603a86f08a771b7429d464f8f02216c1d788628c1b1974306864e82eb0c4c0ba44638536118a52fc2e914bd1f4602d873689b313644c8417588f205d20e5ca55187e0b9461a417583da07040e5411382ea044a0e5c3170396201c3e84a4994c62c9c5248b3092bf1dec4af872c9483141c233465d98de197453047d1958e2f7a295c1630a551cce3e8873294770d5c1aa826494530ebc44846d3876a1b4a508c819195d27ee3e1874b05162182363c2410d8d081e10384069323097c71782648ec31d8464746cd8d9a1d4a426c84d0396113a231c4630a7d10c65198430924b0b7c7348924909b09445338a411099072e18b8251158e299a0e3c18702d107060e581c7038228a24c2c6e1080d220e282827e8863368416c8883086209fa29dc53b080d25ae0728364916f039c5ad484d958e1ecc18b8de9089e32023c5c0971dcd0aa63c5884d055221da364c8b7191d0ffe1ff86c89287331c4ab8bc8927f10fc11d48478f02218c1548846906b356c2a74759906a1d62101c2030a0924ee76780208fc31f84575813515551f8609b813116951c5e2a6854b0fb1176639b87170e9d032601080c5818a03221a2cbe90bb20d441a247db8fc21f6a453c41b08ba152c2414187830e2dc23c8c6691ca112a672e8791095121be13586e8907700fc6b48ea89053105c5f74773806e1dca3f0c4450d5621ca3edc6ab0f911e4672e8791069e33b23ecc2b714211f5e35788288f7f0e1c3c047bb95e604c45b1423384661e2214bc2970f990a6614c8e3f04a50a5e14b87ba8f7b080c49d4273806e09ca3d2c7c91cda21ca3cfccfd0f851dd60188aa28ee700bc0198aaa8ecf01244c245378a6e0e52002c13100091d961a08ce08de7313c619834d18951b560c580cd129e081401046c987e2120a35fc13719b50b4e169879f088a1d92225cd8d1dd505c63b287df0fb205c43de44418ece1f6c3f082970f7d0e5631e822c853b01041b4427380622aca07bc5670ad210da048c1371831019e13980f70902019c034826f01ee0a74142844b061e085436a844f1b9e0e341c787450882380c3738e37012227ec1ca875c888334fc00f81ff19ee3014220856d1a7a1aa61ab8d7c88972dfc1c7833f12ae303a1caca3b076a0ea43eb429d81ee1204033826f01ee085436a86f3100d03de034831504de01a403386d50d920a141ca80f71d7a3aa470280471a9e0fe436b825f04ca03046ad80390c0903de235801d014e2b145bf80f7180a113c72c80910d7d03de5628b7f005e25ac00f80a7008e1aa407b8d4f18360fe414e844b0dae00e4036825f114e11621cac2850daa393c6a78ebd072a2b12364c26f00ce1dcc403826f1da20adc02386d70d911dce1378067100e1b54727826f00d2011c6b68ea50906106c364cd3d04c91afe1538bf6872b2dfc01789431c9e306c6a7840f012206542e88617181e3664165426f80d2019c1378395062a11fc10a845f061e0a3c36a844f1cce3132355c443087e1f2a119c75d04661de2254cccb06a2331a1cac26f051e01a436a8ebd1d5200fc35f80471d4a025c0d689910d5509be1478069003e09bc254821508be373c1ca801d08fa30142828c2c872b0a3c25486d5089e085422f86c904b60e5423f8c4c8d930a3c13784a90daa113c10a845f003e01a4033847f0a0a0c541c68143071e03fc19f87a519361b243adcdbd0886386239cc2470546159c3d245278ac2149a254c26f051e01a4033871f04aa12a238fc38702861daa137c26f090209bc10a8067051e01a436a83150de7011c69e88810b160e341c786f31b3e19ba137c28f04de011c15b871f1a7a220441d86d68e3f0a3c02380690daa393c6b68ea50906106c355cd3d110112a65528e6a893734c42ba444188fe099412e84d10d6e24fc31e8509086d0a760a183870ee61dd4220875a84f713bc36b40678daa113c033422b824e14fa07bce05008e380c04b822a80cf019c07b82850d5503de03480670daa1aac25480f70122368438f830f1d7a11fc2378cc31b9e0a74282803904fe09ec0ad824b062a101c0a18437093615a41d28c528e3f363c25944a980ce1aac03486d50e3e36341288e35090200e41cc81431c3212a418a849a89530cfc5d2449b8c0221bc3e18739092a12a46f082d309361d4249dc1ad080d1c7e3d584b28d57305c1878c728cab30545628c13183202e458a429d8a0a) (ReplayFast.packedGroup 6 0x8cc0b686e703ce15f41eb81cf0fb61f2c33487c8866b26ac6e38ca70eb61ce46cf8cae833f120416d833503760014053819f0cbe16fc18a8a31071e00a419f818f0ba2167c4ab8081073a04dc65b433589020b6c0cf8cae85b70cd414780050846025c00f82831b8e26ac5ef82db03ce197c23f830b146614da19ac00508460a0c4d58bdf05b6079c32f87ab03e10b6e6b981ff1b11079e1548dbd0d9a212421f879082cf0e3474c849a820f0d3411c409f83ce2fba00bca87151e0b8c53d4005802e0014227402386ba127c19e40058902005c0dd8167082e10e4141828d0aa2111c39883f908520c1c6278023013e137c12d8ef7067e00141c18107055f0e1c1f041078cd6186c38a871d0a361a2c32685b91d6a23d438c4005941a39340c78957000a174204fc283013e0f6c05f829d020e0b6a14ecb1f070e1e040e5c3830e2d041e141809f017e072c10a801f04aa041c19f838306ae0a7410288b7007a001c61c83cd1705001e4ab8273170e2acc5be800717110a7610a8e3719761b340098075055e194402d88a8820f033c0e5829d0aaa354c32781cb13361f3c1a682e5188502fe335861b0e2a13fc6f180f10d0a147204fce4d0052063c2e8859f0c0e19ac30d871509fe378c078851d0ec20a5434585b911ea342c0834023842a111c2138429051a079c21c8283057202fc11681ff02ba055404f80230c0e0f643768d310742253c50a81ff003e28e413180cf053a0b6e64d8c2b08da307214ec335108d008e10a81ff0572111c2138429083a0a340f381bb0872007c14182db07b21bb469883a1142a08540ff894f042e007c51c82631172033c011829d0e9620dc42f886106561c6a14ec1bb066a198c1d2843d10ee13942368ba1053a3222236c34d134510f662984e30de21d4c1a6805b14e90e9664a84c719390cd63668dbd0552378c2bf843d0afe340c4f5839709161ca216dc2b908520fe40a28e4d16c2157c01483a5031e174416d825b09720cfc4ab80058ec20a540028b4885b707fc51c83350ec21d944234167802e113c00b8215063611bc24081e71b62105c00f828d0a86111c398858b0852109c182816302ce01d405081e30426181c14d838f071a22dc6568380833f2d6c0f840f588de305200bc6ef002e067c16d82310d26367c00f8745051e39f423680f5163e076c3e146ef802e067c16d82311cfa007c3498d9f09021bbc1c1828f1496367c0ed8e19048e0c1c60046ef851e39f4236838b01ea2a9458f8aa285b7067c16d45fd99921c9a16dc283051a07c40cc8b5b0d261c54335861b11fe33a42fe85b911ea1c8a046cd4901190a06734809f01460b6a0cfc017003e067c0bd86ef08fe11bc67981431d3e050412a86af051e08542828281044a3722377c1f103461d8c10a419f802e0c1c3778481042a07fc3bd865f14661da400f828f101e0e0c236819e901f37746e482da833f03d45e58a0d033d1dee5d78e190d2628cc0ed47699cfa2ebc65346ef802e0a340f8848103320c1c10a8a3303fe197c2df8dbd05521b3447f8b0f026e1dea21ec83f087a138c02d810c802f005c0a1812d0e8a096c1c78e7d101e29140148a95032e17442cf8083010201c4546412b9c96314200bc017042902365cf8a3307da39ca00bc0170902117c2c5808d04621a4c5258e7d16e62d6c18d81db060638640bf828f17a20e32046c1f1051a2d6c2a18692802f0234240801f0b1604ac240858b04020ae423f845f003e220418d83031b62128c73484351a46169c00b86b7099a1da2095c1ff04020ae40f8838f03460694377812a811b07fc15c8481003e329c440831b1b62128c0cc84350d6e162c04684d30eca2272629c4e30e4d313e0bd821519e219e46094c4b856a0f3c70c451d810a1474672493b870636e2198cb611c71024e1c683811d320cc41ab853f0076024c49d45438a8621c46254c4d8a961534375449f893e0d92625c5430cd6186c089871497cb04cc09b8b3e94532f943af489b9452226a61fc1a3004130b61278e368e2f2d0c2aa871690f313e4710838b099621e260ac17b042a304e0a08d3519752f7e0be8c3c953f13c435b4763844a1d8a51cc1ff040222dc5a1499b986230e41a18c3481bb26ac06e899a9103177418d476984c628e445b412b916e265435b40178572162c5ec82010316014c21a82230cca1d8c00b888102fe04ac54f476397be050a369ce190ec61da42aa86d297d302840dc4bdf81b603843474a8d81562a32064c199004e062c11181a3040203225e5c8470ce2326a2e5c54b0a9a13bc2e54b5b96b6367a5e1cda31a1a25725e0cd451a5a0fe41564baf9b7a386449e823708792e7e6a48a330b2633fc1134b63869a2cca5afc6b50a5e13725adc28d12b92c7619786b681c7066401340dd81ba038c5cf4b0b880218ca44ec2a9127e36f23adc6cd0eb6386402f8a988f2b2c7465141b39b3e06c40d9804b06090f362a283cc8afb1e542be85831139099e13381e28d7b027435e491188ba2dcc0f141bf9b3e06fc44043cd805207ec62c80290826065c70583cc907b255c4884333818a0cca3acc35704aa137238bce3d04c51b76183886e88db095c1c58aa508da0c1c51945cb8aea1ad2236c41b154a260c2678e210d6a11b42178716894b218c1be42678aea129203cc07901f1067e147838b04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x53c0c387730305061e43b83b707561e120c1c40f037627647464165855227646de411582d61b2453e8494821f0d5c3724103803e085422f8cee81f30f642c540f586a22d8a04fcc9919520b8c648403d8472040c5d44007800e1d14096809f0ad20a3400281e500aa120414181431d3e35ac12a80db007a044407a838f1a4100f610a847f003e15a4242856d012606ec10b863d0402130426e851900420cdc440803d06ce0f4407c810f02ca045441b4165812605940c38bb716ea2e844e485450bb619641df4115847204541718ba9179a2e4c5bd854504d221dc4f0888a822b2ef45bb8ab90f1a166445a410f928604540878aea822b08e41718bba81f3024c07c811502ca0afc0c38b7517422eb45da8183084227242ed85d70c3e19641f582d505de2edc2a283bc830f06442e485d10baa167c4e48bdb17c62b04017860e82cb2b945f08bab196600bc53b411585920d3408a82e3179a07345fa411599b22efc53b8bec81f3067c07c8aeb198e043e5d98cb117ce00bc20f836881f30b2407c85db0baa167c2e4819111922af207cc0f905c627245f940f997d61e3466a400d801a3a1a049ca9508062edc2058bb4800f001410a809f08b615cc2b6828d00aa120423f800704c6024c0318061016602c418a86950daa031436d836306f5024e1318215003e0a340dd8d1301f204447158c2d049a03f4049829d063503e6131801f094207fc72b8b43068a14d4423864f017d001e00f8573050609540038061016602c418a80bd10aa146419f8187053e04440f38c9a800f095401c8215003e15a42b681bb1a26019401e8161067e03e43ac83570c7a0444715869f06f20a4400340f981f2044425940f98ad21a040b5409f813e050c237847f013e0a3400281e500aa120400f826301f2043c28386b71cae13541b1838f07020f640b28994821f1c5c1c540f9842a098c00f828d00ae0d9408a810f00c6018405980b1062a33bc2c588e50666288c76780f90e65043e141810e822b07fc4a78115040f211c5d241c786e20dbc0e3410f827612ca04fc28d000a0154240828304aa0b5c04f800508de007c0f28c05042a33bc03080a708fe095401c81bb00aa120414180b3062a304c1c6838f0b16212c283833f116e081c03681e7017e1e540818adf18522e82081c23912e502fe6488239174d027e01c80650086011400a803d1a2611bc23f801f019e015c71b8967060a0a4418d89d107b203d40b4809f109605840878863067e02fc620869f000f001c21140bf8e2a186c33580bf052a1c7415880f11bc610fc16783c502061c64044883285af11bc00f8005051a079402a83a5180a018410a8cef042a11bc00f8039016602c460988e505ae19441ae850716390e96002803900ca010c00a828d00aa120402b8283060a0c6c07a8161067e12cc2fe82e1174a151466842d781d2200c4b380bc82731b346de82a91bc615fc09c413b8cd617f45e984e30af20e9202ac0050ece015424082d707c20c54002838f06b60cfc735837506e6019c0f28c0500c606ec0248283016602c418585230276162c10a809f13ea08141e643e180aa0b5c240831507c1108e5c18c09186217c456443e1800a019c0f28c05000a019c1c7833f1cd60db403181bb00920a0c05980b106160d8c291825501ca22dc10a829f13ea0f36261823903ce24a21d2c66b0c361c546f184ff01e23a4214ac71d0cd60a5430d4379971a08e461a42d7800a015400f8481074a0de41e6830705ae2a7c1c743cd8636265c1c18bd6874b11bc002804900aa019401c8d1300ce0794240837906e60db41ba8363071e0f6418383db132e0e94313809e874b0fe404687e50dda07fc0ae8b1886f30e341838a0280ab01543b38004830f355445b4055830e001403381e500aa301400280670902096c00f821508be33bc185899714062f5c1af837911ca288a0c3c00500ce079402a8c05090202cc058847f08de0c54185858b0a46280c43183a506ca23940c3811510c224fc42f43a58166019c03181bb00920a0c10a87d319de0e9419f88b706ba08141bc81e71446130c11c8928874b200c45c8cd2830f032c0c342959bc6347a04fc21512ce2f1c71b405180ee014202ac055000a0c1c4cb83f908fe0124032803900ce120402b8283051a050c04f84df09f20cfc14a82e1946a0b6e30d866b0e2a378c27f80f11d2234742bc8cc8852b08540ff816b847629f45d2409f800a0124032803900ce0a344cb83f9001a344c049808d03fe0b82049c365028638dc2aa8757022a2f4c3df40558902001418d830300ce0794116804900ca00e40068d1308fe007c0a1817f0b1601544b38e37132a2f642aa8a630d6d015618d830306ca23940c3811517a628d2002c055000902062148e38800b001418a80810d2600141418e7d071a0dd41b98481061628cc525801f071e0374371858b05b6079c4888215053607c434b408182d601562408417013e00142278551088e1cc40dd83f90852109c18a86e31b8e015400f80a701020e3c1c680930b16169a040ce4d052a1d84014859d073a1afc04043358ba204dc2cf839d033d073e046895c833f32dc66e82e3199905ae24082db003e0014141819f051e05ac1198335039e197c2df8131143e096c18a838d071e079c0df8bb8839f007c0b589ab1b8e367c39c83150bb2) (ReplayFast.packedGroup 6 0x22c419f835502fd0146028802103e209ec0288021080602ac0f8841b14220c6c17e809280a30084028840304ae0c240df40ab8806008412d801f0156082c146827109de1b5c0f8427187b20c4c20d88b10e7e393c1c1845a8417100c189843c8157100c01080ab051a07c413d831308360bf40e78cae81570c4c028c40301550086201831900421224146805080430c641058403004212241468307039628cc13887f289130c64010886c8633082c0108489097a12dc189838f071a0c645388a408953050c58f87be891307c4201843d97460252138c2e7143e0d4c1a88a3e8417100c10541e183c21ea2105c02106ca1fcc69484a905d21222027ca6f0586266a010c4030042013c10580cf05062b1c0f08a9915361ebc39a87b30dfe14446f941138b02044a105c021041628440f8420b851a100c0e3c7fd0e761fac3fd832b0e0d013e189804e837f0a3c4b78ac714fe294c54c8ecd05022a22027c403009e0084055cba31cf90256563893114ad024e6a48eab1cf9013e010804e80eb161c23d8b4a809f0c1c0f88a33195d008603a8021009e100c12a838f067e0d5c0bf40758042013c201828d0129013e0278021080601d45d18ac714aa29645158a4f149901d60dd828d03e2073c04986930ffa3aac10b85490b7e28c417387fb1cf202ac21f8a16809f0f641ed840304aa117c6e8804f047a153c0e6853311320844009880300ea28bc0b482710545013e201845f0042393c1ff8307009d05fe4988ac712862a3c51b8a8314b9053e0a78a0f07f5013e1ed8dd1009e2e8c34982dd009a24941c18160809f0f6c6e883d9051a07c4230820b146605fc1c1804e82ff0e2c21e81c70b8e1fca010c313096e100c010852304aa0e3c1c680df01ce2c2c14781bf154900861898255003e0e3c1c680e501be039c2d6828f021e2a940bf80208b5b0c4c2018523851a07c4028c1990a450086010837500a1013e28681e30b5a0f6c0278a2e8b8f16fc34980ab029d0a5e14b875c8b331e9c3d9873502261eba29bc317062a001429b45398b0214e21f9c7fb0ff20fcc3f8457d9d0a1fea2b9c80b087e20322a1c3150a6d14ee29d8aad0f7514ee59d8ae10266329229cc583103914ae29587fc8a6f0a3429a44db8706136a29ac317012b1fac39d87fd012a044c3fc452b8ff61fc41b587f48a471cec3fe87f91d6e1faa231c813075e206a156cd671c9e0ab21b8c3710db10ce636f846303c509ae6a9826b0c71098619c82608a3b081410a451b885a0b7a1d9c31710750ec651986928313146c1d983b10eed00860c480530041146e40d83b70ee1141671b824d04b913fe102825289cb073417e44dd8ace157c45341e18cce078465f42999aea084429c839e818b05a4062829885a70a5422287df09ba0b4a170c81505c1131e26381730e41137e3da83b50f5d13761d783b50fa9131e238874c874f1eb43d783a70f6912e634c8b83081e30da1c3c3870ed5126e01f89771d5512560d08db089132a6c1a68a96890f00fc75582b903c511c60bb8a7288db0d7c12d835c88b7265428689b2887b1c2437c87050e221c3c2ff86f48847106c5ec42bf857a0afc655442197a617f4271866a84cf1174133441f945214ec3ee440388f20012111c5750371048600d8121042500ae0158990814b088c05243fb950a216a1f5cd9504c90f860a18cf101b61f5a1b3c46506cd0f563018856879b06242e5429980ee0a621dfc5870a9d0e5600f8394877b2a0453c420b82ba082a1d2c28d00cd06360c6888686f7062c51e4369856e2d521b3c18908e10cde0c689ba8667106425c431f93de3682177c4870912171a170c81b10260ebc3b842db80e20a8216bc5550a6236b422c40b981720fc46a24295852a1e743d183a70f2d0b3e1fd82ae856314ac441407982b6058c03c42698a0a09a2157c23d0e7d0aa61488137026a2a9a151c22d148605746a142a1805e1ec214fce4f07fe004214ec6af02810a5644d83b50752225a148cb2518be04cc56a427d98fa31c2134c52b04f909164e68c92845300fc5218eaa83cf0dfc19e41cd88be0a846c341b3807e08a475541878b0e2c320c1c1a11b4105ae2b0886282cb138c71d414f8f9e2a4209dc5f505e504e628283d4824b080461f411584a604940dc41038cca17740d940f7927a21d205ccd2d023e2f0202aca5914aa0d0c528403d83461a3a003cbfb184a31146058245189100160028783000a019c002803d00c2018c003825b00aa05e46a5405585060014240805503ca001c01e825b04ae106c10a845f003e0c5407b8201040a079c05c8e6b071e0cfc2788c9b080e044428340f78836085422f83150b160c2c058801f00c6259c08a8e37020621bc07b4115803e07fc33c84f110f2045207bc2a301ee101a05cc09f174a2cec1a78c8e807b0014240805503ca001c12d841b09be015c141828d04ae344c10a89670286117c01e80b9063604e419f82e107060b6c1574139883613e409d86dd07b212ca05cc28d003e079418385430b1612cc1c7838d09e22a2c5ac8406807b106c10a845f09be06ec6d881ff1102053c19f816b06aa0e0c09c809f007a2ccc6458adf0172323209cc2a90d9a04e46de81651bc610fc2bf848b063e21020a7c217003e137c5eb8e2109f214d4266811501f20e2c2d3848502ca027c3ca864f1606)) (q (ReplayFast.packedGroup 6 0xc2c05383ff062228cc1d9837b08123aa404b89590ed616fc5188029032e17442cf839d033e005c0e984de8417117c76e415f80ce2d720a0c3e91ca1046e27a838a80ab01540a1411983de019a02ac4811b52274c1ed8141023201542c389d306ae2254579405593a635bc1ed81410236116423d846b02be015418a801f0b0e038407280070fe629bc12c822904d200fc7098b7e805f00bc4a688c480ab274c1ed805502be050202ac01f1b52274c2c3805506b62254235847b19e608a42b6820b07020e2a02ac23d062a0c4c6b78da913a60f6c2c3846b00aa05020aec1bb00ce077202ac12d02ba22643198eab04860cfc5b8899b006e01540dd82c30ba2167c5fc8ad106822b3202ac067158e0152121c2430376019c563895a848708e456482db185d08a61ad854b0b4e0e2a105c4ef1ab904560118007022a008c20b841b03de072c02381e79b7e09920f0c99104be093414d8604827b178418785dc822b2134011806881630cfc08a4023882e008c05881ca822b35043b240b18046105c29b81e080fb384c639402380ce018403180b10166008c239841b082e0fc41f783ed027a16f40f7807d04be38c41b081151d82091c13a82770d1211ec29f830b062a162c133413d8a86019a011c02302f20fd4049c1411356090c0334023800e105c0e5806708360fd41f8809302f6357c2b0855f0aca0c1c6b58d1b001a344c09e815b06fe008c6a087650fe5024e23d80570836105c23983ed0636165c38387f91c2625ac4388def0cc2189404982cd009224741758065030615cc0708eab0fd9024e2ee8092839707dc42641c78b0a10642a58465096a24b44c241c583d236c20dfc1990d65059e033884c82a318ec163412381161a8417f85a281e3015c141828d0c020c5c39d87f910e2358433085b51bb203c43f5411d8ee61dd205bc413082a31c203ec01f04ca097c060851880f30ff42a884171c72140c779406d81620c5c2a8831500ce07a40f58e39136a109c03686c300f2083469b8533016e01f44428e12816f0e346d0853480f3019c0f583170aa201b471c8427082e0c2c68a80b307fa0c540f4806100c60ac4709829d00fa0e3c1c6807914760e0203ecc7f18ba05fc56c406d862e019c05889b50166276c2a8806303d612040368bf1042a304c2de406d862e38e4213830b1a2a0ff418a80670376029c19f80b70472047409181670a3201b45748cc100fa323a08ec33f00ce06ec05b82390986120418b8e39084e02c44da8731082e02cc1fe89db0aa20c540f5821519de162c08e86ea816f085419f8481062e38e42138067016226d43988417061602cc1fe89db0aa20c540f5843919de304c2c580b711ca1bac08e853d15762e945e286cd026e36f4424822f0efd047619c853f04ba147431b40b789020c5418b858b1c72109c20b830b1a2a02cc05883fd13b6154403381eb071a059c1b486eb199e3b3c29f407d826e00bc2ce807c811f106404740ab98fe320c2a28c5c8133107c3af4087971630cc01b88e5010e39f401c84e700ce147c16185d10966167c0248065014e02cc05885f9017a2b3c0c58a010a31021e3c18c331716021c11c825b0de5021e05b83c91a41013e1a0895080430cb435d81450ace3922003c021000e100c15c804f1d9a019c5c7404f800e100c013819903e2015c15b804f000e100c15c83131d5615f44bf4007800e008625d8403089e0a340e340078806008400383a500ae013e39d87eb0ffa37543fc40078042007c00383d907b600346898099027a047c027874502861f4c367838b04b6149c6be404f8042001c20183a5003e021c1838099003e0084003800d1a260f6c09e811f1daa100c08e804f062608a41ff8b1f12761fca027c099003e0084003800d1a260f6c09e811f02ba3b540348403023a35ec0dd83d91b7e03940248313045209ac3f9804f07f6266c2e882e30592167c6208c1f1876183c5654099860e0264189800707b2100c00f847b08d602ac12d84f50a960e2c0b58487070d02ae0108099000e00341ec83a50156054441a826282a336fc11e8014815702640108313000e0f6420183a51d5602ac0e584a8815711ec76a801f1b7e012416789c281330c4c010800708060e9400f8087060e003476a83a5015602640a883ff0452155449d833b068a1fca04cce4f132e3b546df82550072212c0218015013206fc6108c07183a309c5c081c5184506fe62084bf02ff04dc3b540ab860e0e9475580ab02a32c7c0e587f281573aac6df8161070614aa043c25b04e1001e18383130806008400f8069001a344c0f2800707fe393c043899702f6357c09e856102b6047408f837f04520cf423688b11a41001e010806903ca0c4c201847b13ee05540038395045a13bc157400788f6100c189801f13ee054415680211a2600347558dcb0156095c12d84f50eae001a055c02108060c4c755847b003e27dc0a882ad02a611ac2c3800d060e12cc0248a031b7e12941b28756810f01a40f283ff1c9e265c049808708360dec2c940879c9e265c1ff806903ca003405584b306ca08a43f98555010d02ae689800d007236fc35880e9008a2bb42b6835d0aaa079a049ceab096501461b685068043100c055852300a200840558af10042100c05580510836095c049869b09f20c241c6828f154a28cc337409384ae) (q (ReplayFast.packedGroup 6 0x1dac116847b0616397c519865f0b7e28c417383350a01005e22f80bd018e005c00280ca802f1b0c15b8016819701dc05f801d03fe038c065899107f211240ae8e19050a041a065c01d04ca038c0638077187a08040ff80bf0316196c0d581ad116e11240ae8e1901322c02063c06d017a01dc0638225079e00fa063c077012e08b413880bf018e0326185837e818f038c03340bd80ee025c15c801d08be062c05e810b00ce018c03080b3018e08940d2810f08fa1a3c064812101962d7a087c0bf0c020c2c1f9410b818e25a407540f186e60a02075c30b0761031e05e843b00ed02f605f80bd000a180400e807703fe025c06380e300ce03ac70c81c108920572075cc1d1702293c61540e380ee080400e818b04ca097c060851903ee07b420b81a5088d031e34f8c27183230d45c688491b7a241415e8181095e17ac2e4848505de076411684c11c3206844c840bd80ee117c36180bd061604ac04b89af188102f6727845f0d8601dc04b830b017a0a044d78a3305ba0db415b81db0fee35d41d340bd88be1b0c03b8097057200740c580e304121a4c03380b30d4e14640b480c7017a2ec2071c0e305060ffc22f86c300ee007422c800b00261a4c0338ec303c1038e22f80e30aaa226474c83a081c7117c3618077057202fc00e83690e5e1a4c608805700ce02cc0f28c050ada038c16380eb02163a743c340e38166025c15c818b04121a9c28c8ccf1446031c05e834a80ef02fc22f807701c6393c1078d870026155418a830b05ba043c0af80f11cb1042e0b6810b0b6e19cc256843f052903c63b5836101e1057e22f86c302bd043e05f845f01c6083c00e807704ca200c0098e4f06160b7418a86c3021e057e15b8ea90d25043e16e8119021e06e2071c0e3089e05f40718005017e007400c8285062a0574083815f04ee08cc1c78137067e0e02083cc5f18b6318c0838b9482fb01dc22f80e300ce371c3718005017e00740fc82130cba05f4227815d1c32110412281b1050a297c63041b180ee038c22f82130026019c6e386e30cba05f400280f90362062c23f88828363367c0d88ed70369038e002801d04be038c0db80dd81ba07da071c45f0316084c65d801301c6371c0fb81ed082e04e401540e384be01b408c80e304ea00aa0dbc18b040a2c6a03bc48100ed054e73181f680ef01dc23d845f041e373c18a838d063a14d203cc2a905222b6c0988b2c80ef007405f8d8700ee06dc105815300f214cc0e6854f0aee07cc12a815d056e16620f9c01d047a02fc22f8077036e082c0a98079071a0e3c107801303160d8c709836d065e11ec2038051036214dc3064079871a0e3c71c844f00f210a429b83571c261dac1548c74836f05f410540779b0e117c10780771d7504860b5838c817f02fc0bc845f1ba2025c15c81790316256410080670a3202f46e940bf82f2117c609401d803a019c0318061017e106c17e81b703ca04840cc8027099a0dec0d481a503e6106c26684f9099a0d6c67d825d003613fa0f9c5690abe117c21184cd031607cc45b8359040a08aa0f9c1f306bd06de20d80bf05fa007403683ce8243106c05f812106f606dc2ba41f38daa0972090c199004e02fc0908315044a162c374412189a20fe400e806703ca106c05f845f05fa018c0c5812119de37d46fc40bf8836117c0c580bf09de101a05fc48108360fe42a6854b0aea0fa400e806d09ca095c08c401d817e00740b8c44f01bb3a2c71c40bf883602fc20182fc817f00742a5854d0dc61b84450401d81ba02fc20d82fd1c2213bc12b801d0dae0a8c0e640dd883602fc17e831513fa15342a58e110836117c0c5892d0b4e1b5c1c681f2817f120405f840303ee26ac18a8df502ba02645808e1904da2fc205fc40303ee07e40c580dd09020c5419f815d02e2155419f80bf0fb60cfc4a1823b0da60d6c50540bf817e20f41698c9282e305c470c8441107a10fc64943e9812e0e521e7c00502310f2623d852f0b4d0ef60bb8ec8861b1b140fa417f969e0c345918b07079e05fc00283c916da0ba41718a2716ae2d9c18783bd03dd0f261e48a27061a05fc00283cf160e2d3c5b382e516ae1d1c0f683bd8d4a0ef411c43cf960e2c8c0e981d507d105fe5b58ab11682050c0bf43a58376019a186c30d144e12ec1d28b6c861b0c3402483ce861b0c341e7c3f116ad0c365a78b67079e2c1c11c8819067e125c1e4838f07160c3416e805106890f3e1e48b6d079e2c1a1f8cb4f07920b8c5b643e9944e0f245b643cf83aa2c8a1e4c0d903d707ac13243a585d22d3a1cecabf17910e1e68b83371b410e061c0840317390e064ab840318d90dfe30087fd0fe21fe42a387fa86d313ac6fe4361902a118a07dc0fb04f109f61b0827d190d0d861b08c7b068e31b21b0cc7d068631a20a7c14f0fe50cf6423865e86770a1430643198f12373437d43118376019c1e742eb84b607ba071c06d1446038c08c42db806a16ba167c41b038e3132164c4171c9e111a0f9c1f310990b1e22f865d04210ade29b81f6848b091462d42ad893e0d7472b8df88203040432e427b9d8612746d34277956a2b5c56e810715b507060ae842b038109c60f2806684d7113c226817484d310a44ce88a484cf00e4425424d83d2019a121c1330ed508a6099802e8053169c28d40179c9e2e8c2248067062a) (ReplayFast.packedGroup 6 0xe3c426406d90c21d2c18b882510be15fc21f81b700da20dc750868b07be394418a885c80db025c0d0828d1d823014113806d0ae106de3a5831713f61f0c227805f062a0e3c640826f1531065600f8194836b00fc3198eaa825f0694097409580d202520d8c7fd0e761fec19587ea80cb1dac0b78706802b00540324027804e26ca0cac027059d00a601380288323009c0e3418f804e0ce20c5c0270845031601380c4830b009c5094181804e2d1a0bfc02709b905f601385a682db009c538416b804e0d9a0b4c02708590596013869a82bf009c22e415d804e1baa0abc0270dd1055601386e082a3009c0f1414f86aa023a09ec5c1065a0e8a09dc0270665020e1a78082815f05cc057412f89ae0e52090c0270dad042e0b68e9681eb13bc279840681c724dc1f5403d807a1aca054c02706da086a053c1bb00ce076a000c6090c16177c2e78191031e0f8c00081fc81070d340bf407d80fa11e403e847701062c5c01f8b33167a12ec1848b3f1552050c59b840d05c60b840c488b5166a0e442aa8611146617d433d88f71621020e189807d95f6029c588807d01062ccc59e8b17062a050c59b8ba31d561dac0dd821704720eb42f140a7804e2c5c03e803f01062ccc59e801f002e117c5d181bb15f6048411c833f01ea2cec0bf83d90836137424185a701c6399203ecb33167a2c5c002847f09022c9457d81d1024208e403e833f1c41020e0418b33167a2c5c18d8aa902862cdc17d8071014e1dac097810b05e60ea41d6870b102e02a4262823915f5042e59b8071162e18d42d085d3004a287409e81bb05862bea053cb3716660bec59e8b17000a2c9457d8071082a074401782c3047217241d6813a8107009c5998b3d162e029c00b8b1106162aa40a18b370062388c2cd85a10bbe17d430c818511ee13a410c821d07220e4c0bf8b09099e28cc36b8b3506d21cbc1718e8110d101f65998afb02fe03d411c406f87aa1d22031c40f1189018603e8de30e59009e041802700c210e40cc811900de020c21c8b8e80c301bc0418439171e001c033806300c2053c03788d10806055c12d8d4b0215053e03784c3010623440138921038600dc0ca85d10c2e2604274897880df054415c815500de0014755406f802e01bc141815080df020c01381c90ad615942b7806f119a247c4b2848f02aa173400285ef090e029c742823e80df020c01381c90872066410c815d03de053c46a8927061e01bc020898c82bb020c15c8155000a1f9c15c843f0fd1055618b800682a3020c21c8027033204640a7c0830872009c0cc82b903ea05d437182308107020c0a788eb13c6268418889450c9624cc017414f82a2053c0138199056a0ae471b84bb046200145c84151829e0ae425d8eaa8107055415a82b912fe258c0418d868217042c3b5408392ea130c468803100e2057409680830b3e1744261831102a10576201896d02ba009c0cc81ed0902312a0aec14f056a0ae46898e3682ab07e42618311042a1df44b6892104e6234416185d10b3e24244bc410b821623e20a8c2c31241053e03686e281d300340744125899e2292090cb33167a2ce41a082388237046c09a813315c5046e5988ca8821f34a4510834f19d5042e098896c820f2abc5b48be50ed504060a88eb481ef19c40b280f681c7120416b402187060082052c471098d012e02580a481970b0415f4017862e005a064c06d0f1d031e00f829c817f12ec19840bd85122de205ac18b0f79007618b801c81670a34055c4311111007600b82148027004c23d80b3055e02cc16b801d07b60c1c1c180230b0e11ec05a8a330156053a059ce1108be11ec0c5816b0b0e152c0f1803f003a0e0c02a801709de1b5c31e820f1b0e073422880070642200c0598e130ca9004e05e8013050200fc0118692802702f401f802308be083c00983070f421a4a05ec58708f60074708845f031602f41078d870a661f641ed8100817b11ec00e8e11031602f41ed80bf077e14cc2978459035a040205fc0bd0502008c2c3847b0316270a05ec11b003902d62c3847b1c22117c0c585a70792141c299837507b60b1a059c4db1a4902ae708845f0316118426984070aea14cc1638cf506e101f60b6816f0ded008e2c38e11016625a405580230ad2290a011c587016900760118155003a161c03e80b312d238446d980b588f61baa059ce111b0e02ae29986e11c7101f600b802b800e072a011c9f7003b045417e4017862a02ac033806100c600ac01182fd003a0abc22f80b31ba202d400b807d041a19ec0d081a503c20ab42de407d80ce149c036818b0d4e224c136840703de10d403e40b58056008c17e80ab003a019c0f282af0cf6149c75c85348157117c015878b016a05e406440238056005c011402b802e117c0c5847f0056371c1858403015610c4441813917de32ba055c02b080626ac6fa830b1b8e120400b801d0316097c05e80bf049e1adc0e087cd050a02aa05fc25f1322253c1fc832909aa0df41ae876505b20cf205ec02b0806007412f89ab1bea11fc240801708be062c15b81ed08561adc72b826d06ba1d94103402b88fe120400e806d00ce018c1858005079e11842c5802b00ce06a419b825e8057011c0c5826504be06dc0608125005501de2498daa802f0c5400b8481002e031c05e8077012e02fc00e80a7007e)))) (q (q (ReplayFast.packedGroup 6 0x18f203ec45f083615b4265812f06f5000e001861c80e7000c3364041847a02040188073008233c4182807d03de07dc02981e6810300c423b8055063501160228dbe80fb11dc0404041808201ce01880068083015413280e50902019c04b403182f2007c04940279a52043c74d4017802e0eca012c35513e1008657a81ce80070084013802500060f0c1e0803113be242c4ee8133069e04d41dd86570c2a05644f284bb032a053a018c027004a000c1e183c51aa218c42fa85950cae18440208031038e25441f2832500e612ec0ca814f127101ce0128027038e10340108a0503822462018c03107b600840128003067e01f448a8341121e020c48c82e911460b8c0398906810702e4001407d867e0094001834f069227b403e80b9140901f601883db004a000c17488bb05c6273c039c36d14060c0c05440418042009401389f912260d3c0e0403180620f1c1e0830908f2200201ac41b0a9a11ac0b48406806300c41e383c10616214a018c025006a008401380310ab605240a685570782010409886fd0f36020c1c4890b13be0d3c0108025004e08e403988f280830084013899900fa23ec020899e826300840138131026e245201ac1430043000c0ad84cf027a2fc4001815b099e04f46a2803500420f1c1e0853108361534240846b003e05f407e880082b700d409e8003137e0e7c2af8569031504f601a802100060f141e0835906b60e7c1d0856702b61704432403580420f1c1e183c110f600d41858309111e000c1e183c10e5622541e2888d06b6343442187550656224201ac003112a009c09e89dd13d2096401a413d80420e3a01ac9871aa2179401a4021860e000c0db835b0386008409e41c3878e0f0c42841b7860e0f1c1e18851062a0c1c00183c70aaa1a740b0825b1b7e06dc01280271332262449588ab1aa2075c1e58634836f1fc42408844827728cc4c140218042158409d413d878e0f14183884e826b0f0c1e089df121617cc4eb40739282010449a4025804a25540138135137a26a46a8862d0b2212ec0398081134900960138135137a25c40018419135200944a988ae8277157c09e4135804e26a46a886350ba63a9a014c41b0a9a11ac2a580288177047c2fd40839aa234244644027804e237201ac4c901760aea013c8e7006a230c001841b010604d42a5854d11d2007c1a088e31c4a133c452836f11be009c0aa81b6826b020c001803511860d6c09d88ed11d20d0447184cf114a0b8c46f4083810604d401a88c3000638941b688df06b604ec0dbc2e311d904d604180351186000c712836d11be0d6c0e1826705ca227a041c003006a230c1e188e30396184431f88bd04b2234a01ac003078e0f0c041833f11ba00d447088e706aa238c19386410b2a18bc30a82f107c60b2a041c003010623b405cc1950275020e04188df05c62372041c083113e0ba446e408391ce23a41e283c111ba0d3c0ac86110c7e0c9c471836d14060c1c43e4073878e0f146c0404180e20f1c1e186530381000e0018083039223746a886350ba61404497400383b2072404183c7078610440018071038e0bcc19f8347069a18d42e981b713da01044e788a506da0fe420282df01720582020c2e305ca281445d80d9128206ec161400383b2072403980410106230c001834d11d1000e47483c707860f141e081cb0c2218542c785f50c7e195c17982f11c860ee400183e711c6150416a813511bd07660e480831362104477881c711cd072e4a888c6839301cc020808311c226a448589df07860f04274834d0c22185431f86571c860eec4eb812d0392271417288b304ce07620e4c1c9069a13a4308863f1c86275c2a089dd026b22941b683f9122e0ffa039c08307860f0409a807313520d4c0ed40738106010409a80730816072c0f28073081604d40e581de83830f0c1e08bfe826b0f0c1e088dd06a6344447486150cae0eec09a88d880e707cc0f188dd11c223b420b84bb1a2223a430886150bea195c03981c1119e150417e41e383e60f0c1e081e31352076e68889df03b618520f9c35303cb0d444db41e383be10440e341df87860f046a88457136d076e09982f883970d4c0e341c987860f04274834d0c2500960388d511a1200920e3cd510c5622d2020c0410806071c04181c9131626a46a881db0c69072602084030392071c0e5808283b3104401882cb0c2217d46a889dc8397104401882cb0c2217d46a8898f0062104416586110c3217d42e98d5103b224d2020c1c903be12ec46e80410e8e06ec0e5404183be12ec46e88df082e0f1c1e2844f088e06ec20e842b1196010416a86210ba60b0c46341df8392237420188d711da071c0ef81cb8472231a0e4c083038e072446e89b706a20d0c4d88901039626b20edc5d3125e076620981d11189072e4d480711aa218d42d08025115e099c033812d03760a8449741c9869a23a44ef8d510c6a174c2808940838f020c491897b149e25c20e1c3c3078201546d4887e83830f0c1e083b8836f0d341a989148107251c0db88c11382279c4778d510bea18441748a0909760b944ea8a07134e013c04189f304d227fa0dbc9c1036e251c4f38a0711de35442fa8611134e013c04189f3129227fa0dbc9d513820f1c1e288ef13ce354431682e30b22282420b84bb0bda36044b0406d8f3e19c410b806c812f) (q (ReplayFast.packedGroup 6 0xe6471b4099832a228420c80b517ae0d6c1aa84bb1c9e097410a8e8f003a10a4213842507f2344c00680dd07b205540c7855519f6026412940dd871a3bd42e140b58976001405a40d39b4e080c6d240cd819a098a00acc050029031621388a0817b0a1414780d68173016c2d280ae816b065416440b38a9a03b2018c343006100b608e802c8133361413d408f847a270a00dc01b0a09023649d8364810b085438f4075803e01d203bc01f0d950196335861b0bfa1c542bc8b648083001c6df8047023201041ad80b8808300e46df8047000e046425d84170192344c022804104be105c03384bb0086117c4da8e3304260314213829b02ba0f741c786a90719010610a804080a319ac30d8715051201da020c8bf008201441338007007204646df800d01d2105c06482c906b6149c12f8d7d1ab60efc1c64041917e001c020806680a336fc072838f008e019c0038001042a0c4c16481ee8033091c13c401382d6062a008c0131c9e0ffc7558017007e006400f805100221ab420d8633045a126c0d1800703c101460098e4f07fe3aac00c806500a21ae420080df17e1014600983ff1d56005c01f801900a2097c0608b0b08021acc24d81a303c1014600987ff1d56005c01f8019019e0a3439d87fd0fd60e5c3f980df037e02f2009c00100ca3aac00b80cf0e76004c0d9819903421fac05e87fc80273aac01f8b6f08f6005c009811102a5003e0b9874e8017100c004c009082e00e400581231d1d002e00480390215002600c8039001e002c00481f703ba2d7445b8c7709021a4c0958099060e10c41424019810a00740898009001e002c45b80850072043c0288019011e02cc0468430811f00e404280090016003c45b8113021e014463b80191c6e157404783ed0a1206b42508e8f086d023e224808f175e197a047ced10d6900667588019022e08c41e6808f03ed0236140808d1b6203fc6eb847f016902ce042800b1c6d014601c81130012002c00788b7021e002406e844f026202cc0368285025e36c406987a105020b7418d80f100a20f640a8827d0a962f5a098c665025f113c19d4123897607da089c4030109043e23c80848217105c13540b3846207dc0f6842b0371021607380b30506005c007800b0012033c1468c770ed6043c21c84bb0ffa1cec3f58101010a3404085410f802e00e40f88199002e02cc146810f0ffa1fac007800b0012033c63b873b00ca02f2087c0b30a6e005a059c017007200240fb81ed0856048c089812f021e06e43fc84bb0a721ff439d87030cc2192400b830b01661fc475a87f4825f005c01c81ed03ee12ec75581a10246384c06b4123871e044e18a8017007207dc25d81ed1d5606843f5819908721ff408086430e7500b63b98ab7005a2bf2088c7fd0ff2005c146873b02261faa087c73b007e043c6028199062e1fec47f87fc821f00fc00b839b0fd504062bf87fa810320443a0870f0102201207ec4bb089d03ee25d84191d1d03be27785dd0a9a3aac183854b08f611ac00f80fd02fa065427a8385096503b60ab8120815b152c05640d7982e2e6c2cb80ed18d62b6463c8c7f082a035a076c1bb089611340de40d7805e04dc62e40d394ce165c63582e904d6320205dc3f707de38ca03dc02d160a035c03d858c812f21c41eb403582fe15340ab803480ef17f430d87150af201da02cc059165e2c9c17480971435016604b8a1b15f2016458a40ad8a9a054204bc0670376025a054ce571731025e5958af9154e2c9c20a8079005d016659381d304720b9459484291c12292200bc01700b211dc5d140598e761ff402c87ff09c61ea414580970ff211140a0409786262e8a02cc06704a2025c3b587ff0e761ea438380590ffa15e43608ba3088a340c3f583130ff238346bf890d015a349c1da84fb01a601ec3f780ef048e296a04bc7a9158e04b412887f317461ff422287ff0af21c1c39d810f17fa1fd404b87f907ae35fc48681410cc203b4270862505b63b6204bc589028d024e6d081a9070d01ce23c8309097a00041418317012e12ec70980931d8201cc3fe873b0fc604443f881010fea142c6d08d17027605440d483371a5e0cb408a80a901760e3a039c283062e1c1c04b84bb1c2600040498ec10ffa1f8c15980890e761ffc3f780fb0af214a42f483090fe2124469c8073033213f464b410f82e61cea07dc3170e0e16a405740939c26024c14180188127384c04b84bb062e0a0c0a1825903ee024c6df40118d5a0042070c8bf03dd02a60f788bf03ed025e033828302ea11e425d809700ce0c5c7668d9f0d25025e141828504a206ac0d6801f012e080463b8d3308d1025e24c801f0c66058c6eb84688127069c07d4083929620ba040c0f302e6016c091407d83a237ea020c4bb062e0c32019c16d071d00c6019876d0ba216c42e4863f03f606741d78d0e80570c741c54001800212040208031003e019c03e802b00820154578407d8a9615340c88184800333c403e80810ada18cc018801f0082050c6798cf100fa0964240812d04b603840008279034e0f82000c54b0a9a06ec00f85411c26020c0c881b513722fdc6068b7f00020aaa041c1ef03ee011c1114081808213bc020854b0a9a05440af81430836007c2038691085e0baa03ec04102860964020841b0a961534240801f1dda073403e815109de) (ReplayFast.packedGroup 6 0x12cc02080328007004c002800301c200240f780648013177400d80010026393c03d40038036004c0008e4f000a005c01f81ef01c2004c2ee8be9026100060018013000a000448d87310012038409880a1016a004c06e80018002006c009801f0ff61dac00887fd087e046c083401f800a000c0f7801f0042011c05a40218d26001400181ef003e07dc02980050169007e23d801b0026001409080b309a2038425180ef09ca0082001c0130036005c235847b01c200142278003014e040c0328da3086a2f72001c013089e006c07087c90f96005c17d800500261aac0328c1b12fa30dc6288c4715a60c04038801f18aa13a430885f505ea114c22a80028037014400d80930026113c05387cb0f92019c01d80050d560a1c09b4093800a07b40f780410012099200dc03b0026024c01d80510026001423f848102a6010404e8113086610bc0d2826504ba351c00d821504a635d42c5818e813b0014009847f02a60144020848101c500ee02880a5007606a400281130496286201dc0a500a2004c0028067143209241258113085e06bc21a80e10262027409380b1007502960288005100d024e08180e080f70014713810280df00140f7809312b9014623f800500f601bc0f7819900a2004c06b88390f3204042c1815311fa011c07480730106069409a81cf06f624dc12e813909de0c8a037c0a5114210ac21c80510026001406b813d10721e6446d89cb0106122c6d8806e80f702f4028c47f0282014403d8067195d01ee002805102823b0c259807b195d01460a08005086201440f78ec303522f0c751846f01510146033800508de39f40288db1021d024e00281ef0126368a0a0c005082e228448d80bb0e6210ac3868163002604c209ec013089e0024450842b0176031420b8005020207b418e879300e60d94130807c826b004c09a413b80261f22087c013021d04e612f80b104c904de227804914d5007600e8aee809300740244081803a1082020c01d0081004600e8010806b0074040401f803e00d2077c01d01dd04d600e8880826300742e14045803a011207bc01d01ed023e00f808e812b007404a40a5803a0292097c01d093504b600f82b08257007c09c4127803e1af2091c01d117d047600e8e3a822f00747554113803e1ada088c01d1279043e00e8230821700745e94101803a353207ac01d0e3903c600e861a81db007433540eb803a376a074c01d1a25038600e831a81a7007438040d1803a1c22065c01d0e0d02b600e8712813f007438c407d803a1c6a034c01d0e45012e00e86f6805b00743924025803a1c9a00ac005003a012c08c80471b7e0054012800d00d201ec761814312be00a4016407b803a04640238dbf0026050c29d8318805b00b469540158096003408c83070029012e00e800900d1009606b800d87b2009c00e800d003e001420d8119009600941b78d4702be02b421780f48097007401380050232106c020801307b201a40dd8d13060e28cc03e833f0706012c0bf80d30aea04840c0850d1d863aac1bc803380f600ca025c41b0026001400f846f042a118402581570cf203ac203407d803a0104002841b0716260c03e848107d501f60028e1301c901ce00e8dbe80c7019c00e80e0805b2d440998cd0802711e400980e9097600146398d2b00e633443b581371bbd004e076847900260c5c02084bb000a019c0f780e908ee0c4c01681a51206018c5d9819f15d6032c3f0809e80c706ec0198063168a319c0688ae680c7018c55b8ad715562b0c039807d05c217241c886d080c7018c5238afd01a301cc12140638376032c096813305c22c4c5a683910ede018a065c1bb0ed600bc039864680670f4c5c28c41185e12e41148b82802712ec002806703de0c5c020802d034a004a016c4bd096e0c4c019846680270c5c0338041120600b4009407b87a60bdc590402d837612ec074800508ee0c4c03d876b031200b411c82e3157204cc57f407b80e6291c2fb8058805b1dac0c482390739004e01684bb000a07bc07480cb0376067c15280730ed6004c1718af716d22f246018239082a064c15380d501a2172403d85f505a223c2009c0e9097a12dc5dd8b53047239d419f801319ad03b623c80050246005c07485e681d733ec2ba40e9800a0c2451981750612019c18b8d15000a28cc18640e5828601e43b540dd800a05c2069c4ed07fd030e08087fc8007143c2898515000502c6005818c8133071468a40498fa21c02014c01d009236fc132841b0ece012400f80290162026427c818b02ca162a04cc0c308361d9c024801f005202c427880988187007448d8da30d8902d600e81e68163007402483071a7628cc3624099803a01246df801f123604641af8a33086a0ddc18484070b16057a00ec01d062e1fec18587f11d0a0c5c18a87f90ff608bc39d4091981a02445624027801203f2003c0b10eca030c0134005800a001a030c1270531001629b8007062e001418b806080cb019c349406180c2113c05387a880c320a4033801701d501466cf86651b460c7c6864015946612ca004c19509762284727801d17ae1d14215833f084a02d420c84391d1e015c04c805106be0024064801500c2019451a4051832a12ec00f88a11c9e106405a8e8f003a2f5c04c8d13067e109421c835904ba0904069894f1d62014451a40d381a6))) (q (ReplayFast.packedGroup 6 0x85c03d4037842e01d2019c21701d500c66d2801a805f026c00d402d80122e2a015c00916fd00960d0801a803f0a3400e4015800a07da004c005001e00240fb801300130054010802500e6011c021801f010e009400a8073008e003c0008009006607ba00fc03f003d009600a800f01d200040158005004900ae0108d6f007a38da012c01500e6011c08c83a5001e010c01c805702c20cfc11c802f082e26d40408082802b0014000801504c9008e75f83df0021006e0128825004600ac413882f07061d0c03880ad0656006c40f8307015500ae056802300561d0c079802d0061009619f802b0046002403880ad105e3b840128827058a1a2c2dc8743006305cc02d8ed2804b01c4417843f0046002419f8ee1005620c42bd80ad001e00c43a1805b0656043440f82831b42069c0124031815a1de40b78071105e10fc0118009067e3b8401588310af6003c3a1805b0656043440f82831d96345c3638820805b16cc016808b05fd00ae3a1802b104a033c06a81430ef100ae3a1882f0056006e0568071001e0cac00d402b905e02b43a18071004600ac1c18827033600b618388228057033c007836509ee029400a8023804620aa012c17b1d3e031a011c3d1000100860208005001e07dc05981ec802f0014031400f8002003c011805d0095003e00b800f005a002443b857b00461d440b983070a42215a00bc06700560094010809501fa003c51b801700620d5c54e8475152500c63a589fb00fa01b4026401781fa025400b8a9d069a0d045508a930d3a225200bc01700622a4c005884a806328dc01b8415032e174430b804f153900ae07e8023195e0c1c0184025812a03f451b802112ae03f4512834f1539005e00b8a568043003c010857b0046110c17683070c4a19dc012809f091612aa012c00f0046110c17686250cee08dc4e340218046003c2218009004a04443a980b901160c1c42c400f801e0254034806700560184011805d0012014c053804900de05ec08f8065012603f427180211542096c09f4049876e03f454e402b8056029c007c05f00d2003c033802300ba00240298065012603f404a85791a0e2a641c18058805701a4011805d0012014c1d5806701fa025454e40238276025401587cd00121f1c069817700460b340248bce805701543e2802b01a604ec02887ca80ab00ac002854101a604ec3e5809501fa1cdc024806706562a643dc838314ae03fc6eb8bf1013a2a82028c73703360c1c3e0402b8f8e00ac09d87cb012a034c46d87b70f5205dc2a080970cc21a1c2bf8de10ab2121402885170146352404e8d7103f21d1414b402b8276025406981770a82171404b40238f96034c1e8802311b604d43db401b851a207a008c235091a17a433e8683016212c2004c48108d611ec0088055000a1dac709807900120242008c01b0022161c095802b0251006e00b801a80471114054401189ea004200fc22d00f5004600880df019a0d8a008c0850b0e12040c3854f0046001423d85330a5a0234073808f003e264423d846b000a0044096408f8012153c2998005011e13640d4801a810b0c1c2c3854f000a14cc29684311321020e0428083091a04040448235016e087c0fc80b4816f123404482350bd233e42d48675015e04143a840b5842a384a059c1e9002502c621c8ede807b05ec00580db007a158c0a240a98d5604ea009c01301b9029e009885e814b004c0a940a180261fea007c013001d025e0098096803b004c00e40118026004204ec01301ed006e009801a8133004c4ed40038026000a04ac0130fb5024e00987a480db004c036408580261e62040c013019101ee009811680eb004c0854071802620b2034c01300d101be009878880cb004c4394061802621aa02fc0130e9d0166009886680a7004c43a405180260382025c0d300be012a018ca33014d00be000802f004200c400a8c710626014406c8c0f00a60162018cb97004200bc00a80b718e20c4c1838d1518ca10e463680d9049a303c0dd8bd501ae0e0c17686230c5219142dd8031042e387a018c0f101da03d408480311bd90166240808080a72e5c05b81e917aa06ec10b80991c3e3192028cc0f00120392017c021181e01440098c6f172e10fc017811c80a3004c6378b9703aa1f24017c1ef18de07543238ad718da319c017813302460162010ca61145a255c0288a69069a0d0453680d714ca0084092860c80a328b453080590bee29a2026c43f0afe013433f868d132501362d585bb015e052c6e240118902004201dc4a7018500ce00982c8804701d40004021800a03ea00fc0130aa500760d880ca8037113c04a401180460002004c0130021000e09780168003000400d80130592000c00d80010026393c004830300990026001801b0002004c004801d0b1600140f780130a4a045414f806e803b007400d8013003e1fec0018005001207bc35282cd00020ffc72780570082008435c811680430d141b1880901a20ef4406401f803600040098003000a00240f786a5003a01045d8841b05fa021200ec00503ee0026001801b0002004c00280e1001200746a4828109460a7c081850b1a2e007c352806101f2063a00fc01b0229002600d800502ce006c0018d9f000a019c00b8807050a2d72001c01b002600140018009002e07bc0d08116801301940dd86931882) (q (ReplayFast.packedGroup 3 0x1c3fc8e130196009c01080a1163e1fcc1c1800900361fc401a836b0916022c351873c8013000405080cb0076004404485a9015e1cea003c0011c26032c050803b004622b400d848b0fe10016002803d00020072002c1ef0332000405080330076032c00880890b52088405787408003003c00480270012004c0048099000a0004010800b0f060934022825f0182031420b80bf04fe00fc003807f06ba00da004c015002e0002002c001004200b2000c001004e000400981eb00030054002800100520022000c043001a0002021c00504c9006e24a801a8083060c00d403f80ee006a004c009052500f6760801a8073) (ReplayFast.packedGroup 2 0xf0002007c00280070012035c0008e130176000a004c02d000f0004002800700561cec3fe80a10076008401384390176000c3f58ead00d5000e0008039000600940188163005e00641084007800202840658e13000e1ff439d8039003601043fa819b0fe1001e00080050872))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21462 : (runProg 6 (evenMask 217) (s21462,get4 s21462 0) p21462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h76 h82 h88 h90 h94 h96 h100 h102 h104 h110 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21462 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5393 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1052,(R Z6688 u44 44),Z1052,Z1052⟩,⟨(R u113 Z2535 113),Z7458,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3589⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5844,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1393,(R (R Z6844 u98 98) u110 110),Z1393,Z1393⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z7679 u44 44),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3847⟩,⟨⟨(R Z562 u76 76),(R Z6131 u98 98),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 Z2009 104),(R Z7047 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3037 63),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6398 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2241,(R (R (R Z7204 u82 82) u88 88) u94 94),Z2241,Z2241⟩,(R u63 Z3270 63),(R (R Z5141 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5443 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z6739,Z1154,Z1154⟩,⟨(R u49 Z2598 49),(R (R (R Z7514 u88 88) u94 94) u101 101),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3651⟩,⟨⟨(R u79 Z344 79),Z5958,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1495 u94 94),Z6882,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 Z2850 127),(R (R Z7709 u94 94) u101 101),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3885⟩,⟨⟨(R u79 Z656 79),(R (R Z6178 u82 82) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2095,(R Z7092 u88 88),Z2095,Z2095⟩,Z3124,(R (R Z4855 u32 32) u96 96)⟩,⟨⟨Z948,(R Z6522 u94 94),Z948,Z948⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R (R Z7238 u82 82) u94 94) u98 98),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3380,Z5191⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5626,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,Z6776,Z1235,Z1235⟩,⟨Z2665,(R Z7536 u88 88),Z2665,Z2665⟩,Z3701⟩,⟨⟨(R u65 Z440 65),Z6027,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6922 u70 70) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,(R (R (R Z7759 u44 44) u98 98) u110 110),Z2912,Z2912⟩,(R (R (R Z4271 u22 22) u32 32) u96 96)⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z6219 u82 82) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z2141,(R Z7127 u94 94),Z2141,Z2141⟩,Z3177,(R (R (R Z4950 u22 22) u76 76) u124 124)⟩,⟨⟨Z973,(R Z6567 u98 98),Z973,Z973⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7279 u82 82) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3460,(R (R Z5260 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5736 u32 32) u96 96) u124 124),Z173,Z173⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z6819 u98 98),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2739 113),(R Z7640 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3760⟩,⟨⟨(R u90 Z502 90),(R (R Z6071 u70 70) u101 101),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1817,(R (R (R Z6987 u44 44) u70 70) u94 94),Z1817,Z1817⟩,⟨Z2976,(R Z7836 u44 44),Z2976,Z2976⟩,(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R u79 Z750 79),Z6291,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2186 u98 98),Z7162,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u127 Z3249 127),Z5068⟩,⟨⟨Z989,(R (R Z6616 u101 101) u110 110),Z989,Z989⟩,⟨(R u49 Z2509 49),(R Z7353 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3519,(R Z5312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5399 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,Z6707,Z1063,Z1063⟩,⟨Z2541,(R (R Z7491 u88 88) u98 98),Z2541,Z2541⟩,Z3598⟩,⟨⟨(R u15 Z308 15),Z5849,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,(R Z6851 u44 44),Z1404,Z1404⟩,⟨(R u63 Z2811 63),(R (R Z7688 u94 94) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3861⟩,⟨⟨(R Z589 u44 44),Z6136,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z7057 u94 94),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3062 127),(R Z4792 u22 22)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6451 u94 94),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7209 u82 82) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u127 Z3298 127),(R (R Z5145 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5459 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1177 u88 88),(R Z6748 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2623 113),(R (R Z7519 u88 88) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3660⟩,⟨⟨Z356,(R Z5974 u88 88),Z356,Z356⟩,⟨Z1510,(R (R Z6890 u70 70) u94 94),Z1510,Z1510⟩,⟨Z2866,(R (R Z7727 u94 94) u110 110),Z2866,Z2866⟩,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u79 Z660 79),(R (R Z6190 u82 82) u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2108,Z7109,Z2108,Z2108⟩,(R u63 Z3128 63),Z4882⟩,⟨⟨Z952,(R (R Z6539 u98 98) u101 101),Z952,Z952⟩,⟨Z2352,(R (R Z7245 u82 82) u94 94),Z2352,Z2352⟩,Z3397,(R (R (R Z5197 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5659 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1264 90),(R Z6794 u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2695 u124 124),(R (R Z7552 u44 44) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3719⟩,⟨⟨(R u65 Z449 65),(R Z6038 u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1727 36),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2932 49),(R (R Z7765 u98 98) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4304 u22 22)⟩,⟨⟨(R u15 Z730 15),Z6234,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2145,(R (R Z7132 u44 44) u98 98),Z2145,Z2145⟩,(R Z3201 u54 54),(R (R (R Z5004 u32 32) u76 76) u96 96)⟩,⟨⟨Z977,Z6578,Z977,Z977⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7287 u82 82) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3488,(R (R Z5265 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5743 u32 32) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1356,(R Z6825 u110 110),Z1356,Z1356⟩,⟨(R u118 Z2783 118),(R Z7646 u98 98),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3764⟩,⟨⟨(R Z507 u76 76),(R (R Z6087 u70 70) u110 110),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u36 Z1834 36),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2990 u26 26),(R (R Z7843 u44 44) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4544 u32 32) u96 96)⟩,⟨⟨(R u79 Z757 79),Z6338,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2212 u44 44),(R Z7167 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3254 127),Z5072⟩,⟨⟨Z1006,(R Z6655 u44 44),Z1006,Z1006⟩,⟨(R u49 Z2518 49),(R Z7361 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3542,(R (R Z5325 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5406 u22 22) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,(R (R Z6721 u70 70) u98 98),Z1074,Z1074⟩,⟨(R u49 Z2549 49),(R Z7503 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3632⟩,⟨⟨(R u15 Z320 15),(R Z5864 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R Z6870 u110 110),Z1447,Z1447⟩,⟨(R u63 Z2826 63),(R (R (R Z7693 u94 94) u98 98) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨(R u15 Z619 15),Z6148,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 Z2066 104),(R Z7071 u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3082,(R Z4798 u22 22)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z6476 u44 44),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2295,(R (R Z7214 u82 82) u88 88),Z2295,Z2295⟩,Z3320,Z5177⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5463 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1188,(R (R Z6754 u82 82) u98 98),Z1188,Z1188⟩,⟨(R u113 Z2634 113),(R (R Z7525 u88 88) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3666⟩,⟨⟨(R u104 Z386 104),Z5994,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6900 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2884 u40 40),(R (R Z7737 u98 98) u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨Z688,(R (R Z6196 u82 82) u98 98),Z688,Z688⟩,⟨Z2113,Z7117,Z2113,Z2113⟩,(R u127 Z3153 127),(R Z4917 u76 76)⟩,⟨⟨Z964,(R (R Z6551 u44 44) u98 98),Z964,Z964⟩,⟨Z2360,(R (R (R Z7252 u44 44) u82 82) u98 98),Z2360,Z2360⟩,Z3418,(R Z5205 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5727 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,(R Z6800 u88 88),Z1280,Z1280⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7561 u88 88) u110 110),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3735⟩,⟨⟨Z466,(R (R Z6046 u70 70) u88 88),Z466,Z466⟩,⟨(R u36 Z1772 36),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2947 113),(R (R Z7787 u44 44) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4438⟩,⟨⟨(R u79 Z742 79),(R Z6250 u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2155,(R Z7140 u44 44),Z2155,Z2155⟩,(R u63 Z3232 63),(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124)⟩,⟨⟨Z981,Z6590,Z981,Z981⟩,⟨Z2454,(R (R Z7315 u44 44) u88 88),Z2454,Z2454⟩,Z3495,Z5295⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5749 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1375,(R Z6830 u94 94),Z1375,Z1375⟩,⟨(R u118 Z2790 118),(R Z7651 u98 98),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3808⟩,⟨⟨(R u15 Z518 15),(R Z6102 u82 82),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1892 u38 38),(R Z7006 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u90 Z3001 90),Z4630⟩,⟨⟨(R u15 Z762 15),(R (R Z6363 u88 88) u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2219,(R Z7176 u82 82),Z2219,Z2219⟩,(R u127 Z3260 127),(R Z5084 u22 22)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z6670,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u113 Z2527 113),(R Z7389 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553,(R (R (R Z5365 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5413 u22 22) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,(R Z6731 u82 82),Z1130,Z1130⟩,⟨(R u113 Z2569 113),(R (R Z7508 u88 88) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3641⟩,⟨⟨(R u79 Z335 79),Z5870,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1490,(R Z6875 u44 44),Z1490,Z1490⟩,⟨(R u127 Z2841 127),(R (R Z7701 u94 94) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3877⟩,⟨⟨(R u79 Z645 79),Z6159,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z2076 104),(R (R Z7085 u88 88) u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R Z3094 u44 44),(R (R Z4851 u32 32) u96 96)⟩,⟨⟨Z917,(R (R Z6503 u94 94) u101 101),Z917,Z917⟩,⟨Z2318,(R Z7229 u82 82),Z2318,Z2318⟩,Z3328,Z5186⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5604 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z6765 u88 88),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2647,(R (R Z7530 u88 88) u98 98),Z2647,Z2647⟩,Z3683⟩,⟨⟨(R u1 Z415 1),(R Z6014 u110 110),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6908 u70 70) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2891 104),(R (R Z7754 u44 44) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z4202⟩,⟨⟨Z694,(R Z6211 u82 82),Z694,Z694⟩,⟨Z2133,(R Z7122 u94 94),Z2133,Z2133⟩,(R u127 Z3164 127),(R Z4934 u76 76)⟩,⟨⟨Z969,(R (R Z6556 u98 98) u110 110),Z969,Z969⟩,⟨(R Z2369 u38 38),(R (R Z7260 u44 44) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3437,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R Z5731 u32 32) u96 96),Z158,Z158⟩,⟨(R u90 Z1324 90),(R Z6805 u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2724 u54 54),(R Z7591 u98 98),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3747⟩,⟨⟨(R Z484 u26 26),(R (R Z6059 u70 70) u94 94),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1812 u100 100),(R (R Z6977 u44 44) u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2956 113),Z7795,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4482⟩,⟨⟨(R u79 Z746 79),(R Z6276 u44 44),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2172,(R (R Z7147 u44 44) u101 101),Z2172,Z2172⟩,(R u63 Z3241 63),(R Z5053 u76 76)⟩,⟨⟨Z985,(R Z6608 u101 101),Z985,Z985⟩,⟨(R u104 Z2497 104),Z7340,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3501,Z5307⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z5819,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1388,(R Z6838 u94 94),Z1388,Z1388⟩,⟨(R u118 (R u102 Z2795 102) 118),(R (R Z7662 u44 44) u101 101),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3829⟩,⟨⟨(R u79 Z551 79),(R Z6114 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1897,(R Z7041 u82 82),Z1897,Z1897⟩,(R Z3012 u124 124),(R Z4752 u22 22)⟩,⟨⟨(R u79 Z786 79),(R (R Z6386 u88 88) u110 110),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2230,(R (R Z7183 u44 44) u82 82),Z2230,Z2230⟩,(R u63 Z3265 63),(R (R Z5091 u32 32) u96 96)⟩,⟨⟨Z1023,(R (R Z6675 u44 44) u110 110),Z1023,Z1023⟩,⟨(R u113 Z2531 113),(R (R Z7403 u88 88) u101 101),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572,(R (R (R Z5369 u22 22) u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5394 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1053,(R Z6690 u110 110),Z1053,Z1053⟩,⟨(R u113 Z2536 113),(R Z7483 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3593⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5845 u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1394,(R Z6845 u98 98),Z1394,Z1394⟩,⟨(R u118 Z2801 118),(R Z7681 u44 44),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3854⟩,⟨⟨Z586,(R Z6132 u98 98),Z586,Z586⟩,⟨(R u104 Z2010 104),(R (R Z7049 u82 82) u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3056 127),(R Z4784 u22 22)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6410 u98 98),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2269,(R (R (R Z7205 u82 82) u88 88) u98 98),Z2269,Z2269⟩,(R u63 Z3272 63),(R (R Z5142 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5456 u32 32) u96 96),Z35,Z35⟩,⟨Z1167,Z6742,Z1167,Z1167⟩,⟨(R u49 Z2610 49),(R (R Z7516 u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3652⟩,⟨⟨(R u79 Z346 79),Z5959,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1496 u94 94),(R (R Z6884 u70 70) u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 Z2852 127),(R Z7720 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3886⟩,⟨⟨(R u79 Z657 79),(R (R Z6179 u82 82) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2096,(R Z7094 u88 88),Z2096,Z2096⟩,(R u63 Z3125 63),(R (R Z4856 u32 32) u96 96)⟩,⟨⟨Z949,(R Z6534 u98 98),Z949,Z949⟩,⟨(R Z2344 u110 110),(R (R Z7239 u82 82) u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3392,(R Z5192 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5643,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1259 u26 26),(R Z6783 u98 98),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2666 36),(R Z7538 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3703⟩,⟨⟨(R u65 Z441 65),(R Z6031 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6936 u70 70) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2920 49),(R (R Z7760 u44 44) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4272 u22 22) u32 32) u96 96)⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R Z6220 u82 82) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z2142,(R Z7128 u98 98),Z2142,Z2142⟩,Z3183,(R (R (R Z4955 u32 32) u76 76) u96 96)⟩,⟨⟨Z974,(R Z6568 u98 98),Z974,Z974⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7282 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3463,(R (R Z5261 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R Z5737 u32 32) u96 96),Z179,Z179⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6820,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2744 113),(R Z7642 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3761⟩,⟨⟨Z503,(R Z6079 u70 70),Z503,Z503⟩,⟨(R u36 Z1821 36),(R (R Z6989 u70 70) u94 94),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2977,(R Z7837 u110 110),Z2977,Z2977⟩,(R (R Z4540 u32 32) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6294 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z7163 u44 44) u110 110),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R u127 Z3250 127),Z5069⟩,⟨⟨Z990,(R Z6618 u101 101),Z990,Z990⟩,⟨(R u49 Z2510 49),(R (R Z7354 u98 98) u101 101),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3521,(R (R (R Z5316 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5400 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R Z6713 u70 70),Z1070,Z1070⟩,⟨(R u49 Z2543 49),(R (R Z7496 u44 44) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3602⟩,⟨⟨(R u15 Z309 15),Z5851,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1414,Z6855,Z1414,Z1414⟩,⟨(R u63 Z2814 63),(R (R (R Z7689 u94 94) u98 98) u101 101),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3863⟩,⟨⟨(R Z590 u44 44),(R Z6139 u101 101),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z7058 u98 98),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3063 127),(R Z4795 u22 22)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6455 u98 98),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z7210 u44 44) u82 82) u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R (R Z3316 u96 96) u124 124),(R (R (R Z5146 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5460 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1179 u88 88),(R (R Z6750 u82 82) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2624 113),(R (R Z7521 u88 88) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3661⟩,⟨⟨Z365,(R Z5987 u94 94),Z365,Z365⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z6891 u70 70) u98 98),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7733 u98 98) u101 101),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z4018⟩,⟨⟨Z669,(R (R Z6191 u82 82) u94 94),Z669,Z669⟩,⟨Z2109,(R Z7110 u101 101),Z2109,Z2109⟩,(R u63 Z3140 63),Z4894⟩,⟨⟨Z960,(R (R Z6540 u98 98) u101 101),Z960,Z960⟩,⟨Z2354,(R (R Z7248 u82 82) u98 98),Z2354,Z2354⟩,Z3399,(R Z5200 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5660 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1265 90),(R (R Z6795 u88 88) u94 94),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2696 u100 100),(R (R (R Z7557 u44 44) u88 88) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3721⟩,⟨⟨(R u65 Z450 65),(R Z6039 u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1737 u38 38),(R (R Z6950 u70 70) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7767 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4326 u32 32) u96 96)⟩,⟨⟨(R u15 Z735 15),(R Z6238 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2146,(R (R Z7133 u98 98) u110 110),Z2146,Z2146⟩,(R u118 Z3208 118),(R (R (R Z5005 u32 32) u76 76) u96 96)⟩,⟨⟨Z978,(R Z6584 u44 44),Z978,Z978⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7289 u82 82) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3489,(R (R (R Z5266 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5744 u32 32) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1364,Z6826,Z1364,Z1364⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z7647 u44 44) u98 98),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3765⟩,⟨⟨Z512,(R Z6090 u70 70),Z512,Z512⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R Z6997 u70 70) u98 98) u110 110),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z2991 u26 26),(R (R Z7845 u44 44) u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R (R (R Z4548 u32 32) u96 96) u124 124)⟩,⟨⟨Z758,(R Z6354 u88 88),Z758,Z758⟩,⟨(R Z2214 u44 44),(R Z7169 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3256 127),(R (R (R Z5077 u22 22) u32 32) u96 96)⟩,⟨⟨Z1016,(R Z6656 u44 44),Z1016,Z1016⟩,⟨(R u49 Z2524 49),(R Z7366 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545,(R (R (R Z5341 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5408 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R Z6722 u70 70),Z1075,Z1075⟩,⟨(R u49 Z2550 49),(R (R Z7504 u88 88) u101 101),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3635⟩,⟨⟨(R u79 Z328 79),Z5865,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,Z6871,Z1452,Z1452⟩,⟨(R u127 Z2834 127),(R (R Z7694 u94 94) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3873⟩,⟨⟨(R u15 Z621 15),(R Z6151 u44 44),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z7072 u98 98),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,Z3084,(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R Z887 u22 22),(R (R Z6494 u94 94) u98 98),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2300,(R Z7224 u82 82),Z2300,Z2300⟩,Z3323,Z5183⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5485,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1189,(R Z6755 u82 82),Z1189,Z1189⟩,⟨(R u113 Z2635 113),(R (R (R Z7526 u44 44) u88 88) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3668⟩,⟨⟨(R u104 Z397 104),(R Z5999 u101 101),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z7738 u98 98),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,Z4138⟩,⟨⟨Z689,(R Z6198 u82 82),Z689,Z689⟩,⟨Z2116,(R (R Z7118 u94 94) u98 98),Z2116,Z2116⟩,(R u127 Z3154 127),(R Z4920 u76 76)⟩,⟨⟨Z965,(R (R Z6552 u44 44) u98 98),Z965,Z965⟩,⟨Z2361,(R (R (R Z7253 u82 82) u98 98) u110 110),Z2361,Z2361⟩,Z3432,(R (R Z5206 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5728 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,(R (R Z6801 u44 44) u88 88),Z1287,Z1287⟩,⟨(R u49 Z2712 49),(R (R Z7563 u88 88) u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3742⟩,⟨⟨Z470,(R Z6051 u70 70),Z470,Z470⟩,⟨Z1783,(R (R Z6956 u70 70) u88 88),Z1783,Z1783⟩,⟨(R u113 Z2952 113),(R Z7788 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4442⟩,⟨⟨(R u79 Z743 79),(R Z6254 u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2156,(R Z7141 u110 110),Z2156,Z2156⟩,(R u63 Z3233 63),(R (R (R Z5011 u32 32) u76 76) u96 96)⟩,⟨⟨Z982,Z6598,Z982,Z982⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7317 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3496,Z5297⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5750 u32 32) u96 96) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1376,(R (R Z6834 u44 44) u94 94),Z1376,Z1376⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z7655 u44 44),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3823⟩,⟨⟨(R u15 Z519 15),(R Z6103 u82 82),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z7027 u44 44) u70 70) u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u90 Z3009 90),Z4657⟩,⟨⟨(R u15 Z763 15),(R (R Z6364 u88 88) u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2223,(R (R Z7177 u82 82) u94 94),Z2223,Z2223⟩,(R u127 Z3261 127),(R Z5085 u22 22)⟩,⟨⟨(R Z1020 u82 82),Z6671,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u113 Z2528 113),(R Z7392 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3557,(R (R (R Z5366 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5414 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,Z6736,Z1132,Z1132⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7509 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3642⟩,⟨⟨(R u79 Z340 79),(R Z5871 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1491,(R Z6877 u44 44),Z1491,Z1491⟩,⟨(R u127 Z2846 127),(R Z7702 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3878⟩,⟨⟨(R u79 Z646 79),Z6168,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7086 u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R Z3095 u44 44),(R (R Z4852 u32 32) u96 96)⟩,⟨⟨Z935,(R Z6512 u94 94),Z935,Z935⟩,⟨Z2319,(R (R Z7233 u44 44) u82 82),Z2319,Z2319⟩,Z3372,Z5187⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),(R (R Z5605 u32 32) u96 96),(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6767,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u36 Z2653 36),(R (R Z7531 u88 88) u101 101),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3684⟩,⟨⟨(R u1 Z426 1),(R Z6015 u110 110),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1659,(R (R (R Z6912 u44 44) u70 70) u82 82),Z1659,Z1659⟩,⟨(R u118 (R u104 Z2897 104) 118),(R (R Z7755 u98 98) u110 110),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,Z4222⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6212 u82 82),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2134,(R (R Z7123 u44 44) u94 94),Z2134,Z2134⟩,(R u127 Z3165 127),(R (R (R (R Z4941 u22 22) u32 32) u76 76) u96 96)⟩,⟨⟨Z970,(R Z6558 u98 98),Z970,Z970⟩,⟨(R Z2370 u38 38),(R (R Z7261 u82 82) u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3439,(R (R Z5247 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5733 u32 32) u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 Z1330 90),(R Z6814 u110 110),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7633 u94 94) u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3756⟩,⟨⟨(R u90 Z491 90),(R (R Z6062 u70 70) u98 98),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1813 u100 100),(R (R Z6978 u70 70) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2958 113),(R (R (R Z7808 u44 44) u101 101) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4524 u32 32) u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z6278 u110 110),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2178,(R Z7158 u44 44),Z2178,Z2178⟩,(R u63 Z3244 63),(R Z5057 u22 22)⟩,⟨⟨Z986,(R (R Z6610 u44 44) u101 101),Z986,Z986⟩,⟨(R u104 Z2498 104),(R (R Z7343 u94 94) u98 98),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3505,(R Z5308 u124 124)⟩⟩,⟨⟨⟨Z249,Z5828,Z249,Z249⟩,⟨Z1389,(R (R Z6840 u98 98) u101 101),Z1389,Z1389⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7674 u110 110),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3830⟩,⟨⟨(R u79 Z555 79),(R Z6127 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1977,(R (R Z7042 u82 82) u94 94),Z1977,Z1977⟩,(R u63 Z3019 63),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R u79 Z788 79),(R (R Z6387 u88 88) u110 110),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2236,(R Z7185 u82 82),Z2236,Z2236⟩,(R u63 Z3266 63),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R Z1046 u22 22),(R (R Z6676 u44 44) u110 110),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u113 Z2532 113),(R (R Z7406 u44 44) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575,(R (R (R Z5370 u22 22) u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5395 u22 22) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1057,(R Z6691 u110 110),Z1057,Z1057⟩,⟨(R u113 Z2538 113),(R Z7489 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3595⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5846,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1402,(R Z6847 u98 98),Z1402,Z1402⟩,⟨Z2806,(R Z7682 u110 110),Z2806,Z2806⟩,Z3858⟩,⟨⟨(R Z587 u44 44),Z6134,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z2029 u101 101),(R Z7050 u82 82),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u127 Z3057 127),(R Z4786 u22 22)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6420 u101 101),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7206 u82 82) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u127 Z3292 127),(R (R Z5143 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5457 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,Z6745,Z1168,Z1168⟩,⟨(R u113 Z2621 113),(R (R (R Z7517 u44 44) u88 88) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3654⟩,⟨⟨Z349,Z5960,Z349,Z349⟩,⟨(R Z1497 u94 94),(R (R Z6887 u70 70) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2855,(R (R (R Z7723 u44 44) u94 94) u110 110),Z2855,Z2855⟩,(R (R Z3930 u32 32) u96 96)⟩,⟨⟨(R u79 Z658 79),(R Z6184 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2104,(R Z7107 u94 94),Z2104,Z2104⟩,(R u63 Z3126 63),(R (R (R Z4857 u32 32) u96 96) u124 124)⟩,⟨⟨Z950,(R Z6535 u98 98),Z950,Z950⟩,⟨(R (R Z2345 u101 101) u110 110),(R (R (R Z7243 u44 44) u82 82) u94 94),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3394,(R Z5193 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5655 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1260 u26 26),Z6784,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2667 36),(R (R (R Z7541 u44 44) u88 88) u101 101),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3716⟩,⟨⟨(R u65 Z446 65),(R Z6032 u70 70),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6947 u70 70) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2921 49),(R (R Z7762 u44 44) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4290 u22 22)⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R Z6222 u82 82),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z2143,(R (R Z7129 u98 98) u101 101),Z2143,Z2143⟩,Z3196,(R (R (R Z4980 u32 32) u76 76) u96 96)⟩,⟨⟨Z975,(R Z6571 u101 101),Z975,Z975⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7283 u44 44) u82 82) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3465,(R (R Z5262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5739 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z6823,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u118 Z2781 118),(R Z7643 u98 98),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3762⟩,⟨⟨(R u90 Z504 90),(R (R Z6082 u44 44) u70 70),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u36 Z1822 36),(R (R Z6992 u70 70) u98 98),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2982,(R Z7839 u110 110),Z2982,Z2982⟩,(R (R Z4541 u32 32) u96 96)⟩,⟨⟨(R u79 Z752 79),Z6302,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z7164 u44 44),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,(R u127 Z3252 127),Z5070⟩,⟨⟨Z1004,(R Z6619 u101 101),Z1004,Z1004⟩,⟨(R u49 Z2511 49),(R Z7356 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3524,(R Z5323 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5401 u22 22) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1071,(R (R Z6714 u70 70) u82 82),Z1071,Z1071⟩,⟨(R u49 Z2544 49),(R (R Z7501 u88 88) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613⟩,⟨⟨(R u15 Z315 15),Z5853,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1422 90),(R (R Z6858 u44 44) u101 101),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 Z2815 63),(R (R Z7691 u94 94) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3864⟩,⟨⟨(R Z591 u44 44),(R Z6140 u101 101),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u104 Z2064 104),Z7062,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z3068 u124 124),(R Z4796 u22 22)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6458,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z7211 u82 82) u88 88) u110 110),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3317,Z5173⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5461 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1180 u88 88),(R Z6752 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z7522 u88 88) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3663⟩,⟨⟨(R Z375 u40 40),(R Z5990 u98 98),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z6896 u44 44) u70 70),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R (R Z2882 u40 40) u54 54),(R Z7735 u98 98),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,Z4026⟩,⟨⟨Z671,(R (R Z6194 u82 82) u98 98),Z671,Z671⟩,⟨Z2110,(R Z7114 u110 110),Z2110,Z2110⟩,(R u127 Z3151 127),(R (R (R Z4910 u32 32) u76 76) u96 96)⟩,⟨⟨Z961,(R Z6547 u98 98),Z961,Z961⟩,⟨Z2355,(R (R (R Z7249 u82 82) u98 98) u101 101),Z2355,Z2355⟩,Z3412,(R Z5203 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5661 u32 32) u96 96) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1267 90),(R (R Z6796 u88 88) u98 98),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7558 u44 44) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3722⟩,⟨⟨(R u65 Z452 65),(R Z6042 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R (R Z6953 u70 70) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2943 113),(R (R Z7772 u101 101) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4328 u32 32) u96 96)⟩,⟨⟨(R u15 Z739 15),Z6242,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2153,(R Z7134 u98 98),Z2153,Z2153⟩,(R u118 Z3214 118),(R (R (R Z5008 u32 32) u76 76) u96 96)⟩,⟨⟨Z979,(R Z6586 u110 110),Z979,Z979⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7291 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3491,(R (R Z5267 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5747 u32 32) u96 96),Z194,Z194⟩,⟨Z1366,Z6828,Z1366,Z1366⟩,⟨(R u118 Z2788 118),(R (R Z7648 u98 98) u110 110),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3767⟩,⟨⟨(R u15 Z513 15),(R Z6091 u70 70),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z6998 u70 70) u98 98),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2997,(R Z7850 u110 110),Z2997,Z2997⟩,(R (R Z4552 u32 32) u96 96)⟩,⟨⟨(R u15 Z759 15),(R (R Z6358 u88 88) u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2217,Z7171,Z2217,Z2217⟩,(R u127 Z3257 127),(R Z5081 u22 22)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z6659 u110 110),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u113 Z2525 113),Z7369,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3546,(R Z5349 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5411 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R Z6726 u44 44) u70 70),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R u49 Z2551 49),(R Z7506 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3637⟩,⟨⟨(R u79 Z331 79),Z5867,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1470,Z6873,Z1470,Z1470⟩,⟨(R u127 Z2837 127),(R (R Z7696 u94 94) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3874⟩,⟨⟨(R u15 Z622 15),(R Z6155 u110 110),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z7083 u88 88),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,Z3086,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R Z888 u26 26),(R (R Z6495 u94 94) u98 98),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2301,(R (R Z7227 u82 82) u94 94),Z2301,Z2301⟩,Z3324,Z5184⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5600 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,(R (R Z6759 u44 44) u82 82),Z1192,Z1192⟩,⟨(R u113 Z2636 113),(R (R (R Z7527 u88 88) u98 98) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3670⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z6000 u101 101),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6905 u70 70) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 Z2886 118),(R Z7740 u98 98),(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R (R Z4148 u32 32) u96 96)⟩,⟨⟨Z690,(R (R Z6203 u82 82) u101 101),Z690,Z690⟩,⟨Z2130,(R Z7119 u94 94),Z2130,Z2130⟩,(R u127 Z3162 127),(R (R Z4921 u22 22) u76 76)⟩,⟨⟨Z966,(R (R Z6554 u98 98) u110 110),Z966,Z966⟩,⟨Z2364,(R (R Z7254 u82 82) u98 98),Z2364,Z2364⟩,Z3434,(R Z5207 u22 22)⟩⟩,⟨⟨⟨Z139,(R (R Z5729 u32 32) u96 96),Z139,Z139⟩,⟨(R u90 Z1317 90),(R (R Z6802 u88 88) u110 110),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2717 49),(R Z7565 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3745⟩,⟨⟨Z472,(R Z6054 u70 70),Z472,Z472⟩,⟨Z1791,(R (R Z6971 u70 70) u94 94),Z1791,Z1791⟩,⟨(R u113 Z2953 113),(R Z7791 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4450⟩,⟨⟨(R u79 Z744 79),(R Z6255 u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2165,Z7142,Z2165,Z2165⟩,(R u63 Z3234 63),(R Z5047 u76 76)⟩,⟨⟨Z983,Z6599,Z983,Z983⟩,⟨(R Z2477 u44 44),(R Z7333 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3498,Z5303⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5751 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R (R Z6835 u94 94) u110 110),Z1381,Z1381⟩,⟨(R u118 Z2792 118),(R Z7656 u110 110),(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3826⟩,⟨⟨(R u15 Z531 15),(R Z6104 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1894 u38 38),(R (R Z7028 u44 44) u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u90 Z3010 90),(R (R Z4735 u22 22) u76 76)⟩,⟨⟨(R u15 Z765 15),(R (R Z6370 u88 88) u101 101),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2224,(R (R Z7178 u82 82) u98 98),Z2224,Z2224⟩,(R u127 Z3263 127),(R (R Z5086 u22 22) u124 124)⟩,⟨⟨(R Z1021 u88 88),Z6672,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u113 Z2529 113),Z7396,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3559,(R (R (R Z5367 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5415 u22 22) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z6737 u94 94),Z1133,Z1133⟩,⟨Z2594,(R (R (R Z7512 u88 88) u94 94) u98 98),Z2594,Z2594⟩,Z3644⟩,⟨⟨(R u79 Z341 79),(R Z5872 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1493,(R Z6878 u110 110),Z1493,Z1493⟩,⟨(R u127 Z2847 127),(R Z7704 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3880⟩,⟨⟨(R u79 Z647 79),(R Z6170 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2083,(R (R Z7090 u44 44) u88 88),Z2083,Z2083⟩,(R Z3096 u44 44),(R (R Z4853 u32 32) u96 96)⟩,⟨⟨Z940,(R (R Z6514 u44 44) u94 94),Z940,Z940⟩,⟨Z2340,(R (R Z7234 u82 82) u110 110),Z2340,Z2340⟩,Z3375,(R Z5188 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5606 u32 32) u96 96) u124 124),Z88,Z88⟩,⟨(R Z1205 u22 22),(R Z6768 u94 94),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u36 Z2661 36),(R (R Z7534 u44 44) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3686⟩,⟨⟨(R u65 Z434 65),Z6018,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z7756 u98 98),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z4230⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z6214 u44 44) u82 82),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2135,(R (R Z7124 u94 94) u110 110),Z2135,Z2135⟩,(R u127 Z3166 127),(R (R Z4946 u22 22) u76 76)⟩,⟨⟨Z971,(R Z6559 u98 98),Z971,Z971⟩,⟨(R Z2372 u38 38),(R Z7262 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3451,Z5255⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5734 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z6815,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7638 u44 44) u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3758⟩,⟨⟨Z492,(R (R Z6063 u70 70) u98 98),Z492,Z492⟩,⟨(R Z1814 u100 100),(R Z6981 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2961,(R (R Z7812 u101 101) u110 110),Z2961,Z2961⟩,(R (R Z4528 u32 32) u96 96)⟩,⟨⟨(R u79 Z748 79),Z6282,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z7159 u110 110),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,(R u63 Z3247 63),(R (R Z5062 u32 32) u96 96)⟩,⟨⟨Z987,(R (R Z6611 u44 44) u101 101),Z987,Z987⟩,⟨Z2499,(R Z7344 u94 94),Z2499,Z2499⟩,Z3506,Z5309⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5839,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1390,(R Z6842 u98 98),Z1390,Z1390⟩,⟨(R u118 Z2797 118),Z7677,(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3831⟩,⟨⟨(R u79 Z556 79),(R Z6128 u94 94),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2001 u40 40),(R (R Z7043 u82 82) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3024 63),Z4764⟩,⟨⟨(R u79 Z793 79),(R Z6389 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2238,(R (R Z7202 u82 82) u88 88),Z2238,Z2238⟩,(R u63 Z3267 63),(R (R Z5127 u32 32) u96 96)⟩,⟨⟨(R Z1048 u22 22),(R Z6680 u44 44),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2533 113),(R Z7444 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3578,(R (R (R (R Z5371 u22 22) u32 32) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5398 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,(R Z6699 u110 110),Z1058,Z1058⟩,⟨(R u113 Z2540 113),(R (R Z7490 u88 88) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3596⟩,⟨⟨Z300,(R Z5848 u124 124),Z300,Z300⟩,⟨Z1403,(R Z6848 u101 101),Z1403,Z1403⟩,⟨(R u63 Z2808 63),(R Z7684 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3860⟩,⟨⟨(R Z588 u44 44),Z6135,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z7052 u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u127 Z3061 127),(R (R (R Z4788 u22 22) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6431 u44 44),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z7207 u82 82) u88 88) u101 101),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u127 Z3293 127),(R (R Z5144 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5458 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1176 u88 88),Z6747,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2622 113),(R (R (R Z7518 u88 88) u94 94) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3656⟩,⟨⟨Z353,(R Z5962 u82 82),Z353,Z353⟩,⟨Z1499,(R Z6889 u70 70),Z1499,Z1499⟩,⟨Z2859,(R (R Z7724 u44 44) u94 94),Z2859,Z2859⟩,Z3998⟩,⟨⟨(R u79 Z659 79),(R Z6186 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2105,(R Z7108 u98 98),Z2105,Z2105⟩,(R u63 Z3127 63),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨Z951,(R (R Z6538 u98 98) u101 101),Z951,Z951⟩,⟨Z2351,(R (R (R Z7244 u82 82) u94 94) u110 110),Z2351,Z2351⟩,Z3395,(R Z5195 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5656 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1262 90),Z6790,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7543 u88 88) u101 101),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3718⟩,⟨⟨(R u65 Z447 65),(R (R Z6035 u70 70) u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2926 49),(R (R Z7763 u98 98) u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4302 u22 22)⟩,⟨⟨(R u15 Z727 15),(R Z6231 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2144,(R Z7131 u98 98),Z2144,Z2144⟩,(R Z3198 u54 54),(R (R (R Z4991 u32 32) u76 76) u96 96)⟩,⟨⟨Z976,(R Z6572 u101 101),Z976,Z976⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7284 u44 44) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3467,(R (R Z5264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5740 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1341,(R Z6824 u44 44),Z1341,Z1341⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R Z7644 u98 98) u101 101),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3763⟩,⟨⟨(R u90 Z505 90),(R (R Z6083 u44 44) u70 70),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u36 Z1828 36),(R (R (R Z6993 u70 70) u98 98) u101 101),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2989 u26 26),Z7841,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R Z4543 u32 32) u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z6310 u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2189,(R Z7166 u44 44),Z2189,Z2189⟩,(R u127 Z3253 127),(R Z5071 u124 124)⟩,⟨⟨Z1005,(R Z6627 u101 101),Z1005,Z1005⟩,⟨(R u49 Z2514 49),(R (R Z7358 u98 98) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3536,(R Z5324 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5405 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,(R (R Z6717 u70 70) u88 88),Z1072,Z1072⟩,⟨(R u49 Z2545 49),(R (R Z7502 u88 88) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3620⟩,⟨⟨(R u15 Z318 15),Z5863,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6860 u101 101),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u63 Z2820 63),(R (R (R Z7692 u44 44) u94 94) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3866⟩,⟨⟨Z618,Z6147,Z618,Z618⟩,⟨(R u104 Z2065 104),Z7067,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3075,(R (R Z4797 u22 22) u124 124)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6463 u101 101),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z7212 u82 82) u88 88),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3318,Z5174⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5462 u32 32) u96 96) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z6753 u82 82) u94 94),Z1181,Z1181⟩,⟨(R u113 Z2633 113),(R (R (R Z7523 u88 88) u98 98) u101 101),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3665⟩,⟨⟨(R Z378 u40 40),(R Z5991 u98 98),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6898 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2883 u40 40) u54 54),(R (R Z7736 u44 44) u98 98),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,Z4038⟩,⟨⟨Z686,(R (R Z6195 u82 82) u98 98),Z686,Z686⟩,⟨Z2112,Z7115,Z2112,Z2112⟩,(R u127 Z3152 127),(R Z4916 u76 76)⟩,⟨⟨Z963,(R Z6548 u98 98),Z963,Z963⟩,⟨Z2358,(R (R Z7251 u82 82) u98 98),Z2358,Z2358⟩,Z3417,(R Z5204 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5726 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1268 90),(R Z6797 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7560 u44 44) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3733⟩,⟨⟨Z459,(R Z6043 u70 70),Z459,Z459⟩,⟨(R u36 Z1770 36),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2946 113),(R Z7783 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u15 Z741 15),Z6246,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2154,(R Z7136 u98 98),Z2154,Z2154⟩,(R (R Z3226 u94 94) u110 110),(R (R (R Z5009 u32 32) u76 76) u96 96)⟩,⟨⟨Z980,(R Z6587 u110 110),Z980,Z980⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7308 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3493,Z5294⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5748 u32 32) u96 96) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R (R Z6829 u94 94) u98 98),Z1369,Z1369⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z7649 u98 98),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3774⟩,⟨⟨(R u15 Z517 15),(R Z6099 u70 70),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1885,(R (R Z7004 u44 44) u70 70),Z1885,Z1885⟩,(R u90 Z2998 90),Z4622⟩,⟨⟨(R u15 Z760 15),(R (R Z6362 u88 88) u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2218,(R (R Z7174 u82 82) u88 88),Z2218,Z2218⟩,(R u127 Z3259 127),(R Z5083 u22 22)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z6660 u110 110),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u113 Z2526 113),Z7387,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3547,(R (R (R Z5352 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5412 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z6728 u70 70),Z1129,Z1129⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z7507 u44 44) u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3639⟩,⟨⟨(R u79 Z334 79),(R Z5868 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1471,(R (R Z6874 u44 44) u110 110),Z1471,Z1471⟩,⟨(R u127 Z2840 127),(R (R Z7700 u44 44) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩,⟨⟨(R u15 Z634 15),(R Z6156 u110 110),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z7084 u88 88) u94 94),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R Z3092 u44 44),(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6496 u94 94) u98 98),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2313,(R (R Z7228 u82 82) u98 98),Z2313,Z2313⟩,Z3326,(R Z5185 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5601 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z6761 u82 82),Z1201,Z1201⟩,⟨Z2645,(R (R Z7528 u88 88) u98 98),Z2645,Z2645⟩,Z3680⟩,⟨⟨(R u1 Z414 1),(R Z6012 u44 44),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z4158⟩,⟨⟨Z691,(R (R Z6204 u82 82) u101 101),Z691,Z691⟩,⟨Z2131,(R (R Z7120 u94 94) u101 101),Z2131,Z2131⟩,(R u127 Z3163 127),(R (R (R Z4926 u32 32) u76 76) u96 96)⟩,⟨⟨Z967,(R (R Z6555 u98 98) u110 110),Z967,Z967⟩,⟨Z2367,(R (R Z7256 u82 82) u98 98),Z2367,Z2367⟩,Z3436,(R (R Z5211 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5730 u32 32) u96 96) u124 124),Z141,Z141⟩,⟨(R u90 Z1318 90),(R Z6803 u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2719 49),(R Z7585 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3746⟩,⟨⟨(R Z480 u26 26),(R Z6055 u70 70),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1808,(R (R Z6972 u70 70) u98 98),Z1808,Z1808⟩,⟨(R u113 Z2955 113),(R Z7793 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4472 u32 32) u96 96)⟩,⟨⟨(R u79 Z745 79),Z6270,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2166,Z7144,Z2166,Z2166⟩,(R u63 Z3235 63),(R Z5050 u76 76)⟩,⟨⟨Z984,(R Z6607 u101 101),Z984,Z984⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7338 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3500,Z5306⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5752 u32 32) u96 96) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,(R Z6836 u94 94),Z1382,Z1382⟩,⟨(R u118 (R u102 Z2793 102) 118),Z7657,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3828⟩,⟨⟨(R u79 Z550 79),Z6106,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1896 u38 38),(R (R Z7031 u70 70) u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u90 Z3011 90),(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z767 15),(R (R Z6382 u44 44) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2229,(R Z7179 u82 82),Z2229,Z2229⟩,Z3264,(R Z5087 u22 22)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z6674 u44 44) u110 110),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u113 Z2530 113),(R Z7399 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3561,(R (R (R Z5368 u22 22) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5432 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1153,(R Z6738 u98 98),Z1153,Z1153⟩,⟨(R u49 Z2597 49),(R (R Z7513 u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3649⟩,⟨⟨(R u79 Z343 79),(R Z5955 u70 70),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1494 u94 94),(R Z6880 u110 110),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 Z2849 127),(R (R (R Z7707 u44 44) u94 94) u101 101),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨(R u79 Z648 79),(R Z6174 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2084,(R (R Z7091 u88 88) u110 110),Z2084,Z2084⟩,(R Z3097 u44 44),(R (R Z4854 u32 32) u96 96)⟩,⟨⟨Z941,(R (R Z6519 u94 94) u110 110),Z941,Z941⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z7235 u82 82),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3378,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5607 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z6774 u44 44),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u36 Z2664 36),(R (R Z7535 u88 88) u110 110),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3697⟩,⟨⟨(R u65 Z437 65),Z6026,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6914 u70 70) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2902 104),(R Z7758 u98 98),(R u104 Z2902 104),(R u104 Z2902 104)⟩,(R (R (R Z4270 u22 22) u32 32) u96 96)⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z6216 u44 44) u82 82),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2136,(R Z7125 u94 94),Z2136,Z2136⟩,Z3175,(R (R Z4949 u22 22) u76 76)⟩,⟨⟨Z972,(R Z6566 u98 98),Z972,Z972⟩,⟨(R Z2374 u38 38),(R Z7264 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3456,(R Z5256 u124 124)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5735 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z6818 u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7639 u94 94) u110 110),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3759⟩,⟨⟨(R u90 Z495 90),(R Z6067 u70 70),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1815 u100 100),(R (R (R Z6982 u70 70) u94 94) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2965,(R (R Z7833 u44 44) u110 110),Z2965,Z2965⟩,(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R u79 Z749 79),Z6290,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2184 u98 98) u110 110),Z7160,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,(R u127 Z3248 127),Z5066⟩,⟨⟨Z988,(R (R Z6615 u101 101) u110 110),Z988,Z988⟩,⟨(R Z2503 u110 110),(R Z7350 u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3517,Z5311⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5843,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1392,(R (R Z6843 u44 44) u98 98),Z1392,Z1392⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z7678 u44 44) u110 110),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3832⟩,⟨⟨(R u79 Z557 79),(R Z6130 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2002 u40 40),(R Z7044 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3025 63),(R Z4768 u22 22)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6390 u88 88),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2240,(R (R Z7203 u82 82) u88 88),Z2240,Z2240⟩,(R u63 Z3269 63),(R (R Z5140 u32 32) u96 96)⟩,⟨⟨Z1051,(R Z6687 u44 44),Z1051,Z1051⟩,⟨(R u113 Z2534 113),(R Z7450 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3579,(R (R (R Z5372 u22 22) u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21462 ok21462)
