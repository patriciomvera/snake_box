import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 107759119400998) (lf 57349)) (node (lf 10773132750418740527108) (lf 12214255640) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50033081278475) (lf 1004384090159480844) (lf 50033081278475) (lf 50033081278475)) (node (lf 8657969257) (lf 120959097700444) (lf 8657969257) (lf 8657969257))) (node (node (lf 11476787339) (lf 963859940119330832) (lf 945859281344233528) (lf 11476787339)) (node (lf 32439150206995) (lf 117658213859356) (lf 32439150206995) (lf 32439150206995)) (node (lf 981902380672499858) (lf 81370840555540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599003) (lf 76972793724940) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840614172431630340) (lf 12080930868) (lf 1062957271447568452) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 105014769418282) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 909808493555810324) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230797) (lf 819734300642705424) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 117660227125306) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 103361073111100) (lf 7986798631) (lf 7986798631)) (node (lf 3408175) (lf 103358120001572) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204359) (lf 3309929) (lf 990885382684344362) (lf 1204359)) (node (lf 58827026571307) (lf 688152) (lf 58827026571307) (lf 58827026571307)) (node (lf 13624713357) (lf 1004410478438940684) (lf 13624713357) (lf 13624713357)) (node (lf 16846315699) (lf 7305577262904345001996) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 117660831105048) (lf 990902974870536248) (lf 10537246859)) (node (lf 133603213598867) (lf 12080021548) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 107764957872164) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498287898684) (lf 8707754992490189996044) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 5838921751) (lf 12483584058) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 8855301945472603127860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 1062972119015325738) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 7748515297854340235284) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 102264245534736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1004421477313478724) (lf 7181262891) (lf 7181262891)) (node (lf 3326265) (lf 1062952873400696868) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1220741) (lf 3449251) (lf 8707755008982864412714) (lf 1220741)) (node (lf 59926403964965) (lf 981870486713892892) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 1062926485121916940) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 990868890009763852) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 981874339434151964) (lf 882808888037507132) (lf 13892706439)) (node (lf 33538661720085) (lf 12885426220) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 6980100132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 891794094777729044) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 102266795671606) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 1062954527366152242) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 990873288862040084) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 819740897712504856) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 1080977167783460942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429734148749317144620) (lf 108864469794886) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 990907372917112868) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490069639) (lf 3441023) (lf 7453331380370105925682) (lf 13490069639)) (node (lf 11745452175) (lf 9150404801462079504412) (lf 11745452175) (lf 11745452175)) (node (lf 184723188547600) (lf 1004406080929234964) (lf 184723188547600) (lf 184723188547600)) (node (lf 66527500640313) (lf 7969759128750899150860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 119857706909740) (lf 8707836083671761879100) (lf 10403094675)) (node (lf 104465887019158) (lf 1117010363385823276) (lf 104465887019158) (lf 104465887019158)) (node (lf 16644776150) (lf 108864469516326) (lf 16644776150) (lf 16644776150)) (node (lf 2056415) (lf 8117333085738890510356) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 1080981569252753494) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472861) (lf 1135007169977679926) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 6980100152) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 891806189405683748) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 136347495268376) (lf 4362346525) (lf 4362346525)) (node (lf 4899528773) (lf 138552827412566) (lf 4899528773) (lf 4899528773)) (node (lf 16175194347) (lf 972892981051457618) (lf 16175194347) (lf 16175194347)) (node (lf 3342667) (lf 1062947375842476070) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3178845) (lf 990910671452045350) (lf 548869)) (node (lf 88255274414894044026257412) (lf 864793387331960856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328519691862294538) (lf 105012756004876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541484) (lf 1062970465587028060) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 1062952873400696888) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 138548935098396) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133264076883) (lf 12818104356) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846250203) (lf 7453331359479384997900) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 1135006073083625524) (lf 1062958370959196230) (lf 810733704834072708)) (node (lf 94905178124558541550665770) (lf 7084369478396991160372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 1004406082405629994) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952513) (lf 81370840236052) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 85771570872336) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 138550948364346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 135255904018630) (lf 1062972120223285308) (lf 135255904018630) (lf 135255904018630)) (node (lf 3162419) (lf 115454224302116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3244397) (lf 7305757423382114566186) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 14630469656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611397) (lf 1004413776973873164) (lf 15906611397) (lf 15906611397)) (node (lf 16980533429) (lf 8117234002149041668108) (lf 16980533429) (lf 16980533429))) (node (node (lf 10537246853) (lf 136350381572120) (lf 990907372917112888) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 900819985864507436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 108858027065380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067049149) (lf 8117540246923703418892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 927848738507571264) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 109963242962996) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553297944732) (lf 1004406082942500914) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326221) (lf 8707745989688981749780) (lf 3326221) (lf 3326221))) (node (node (lf 270351) (lf 9150449830861283524624) (lf 270351) (lf 270351)) (node (lf 11953868501719538221060) (lf 113263120072776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726059) (lf 107759119622212) (lf 15906726059) (lf 15906726059)) (node (lf 3473723) (lf 972885277557686308) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 972870984980430890) (lf 13221666949)) (node (lf 33538124849165) (lf 95667980976156) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 122605478903828) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 76969572352012) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784716) (lf 1134996726765027356) (lf 891816087292264508) (lf 1224996691971784716)) (node (lf 12685058227) (lf 963880277192015916) (lf 12685058227) (lf 12685058227)) (node (lf 48934106603545) (lf 129757338239012) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007711) (lf 990873288056274964) (lf 1007711) (lf 1007711))) (node (node (lf 3959644171) (lf 13826023502) (lf 3959644171) (lf 3959644171)) (node (lf 68723570810925) (lf 7379562420672666271798) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 107764957872184) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 3758407716) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 1116978477548142616) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 131955220676686) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091627) (lf 1062972120894373958) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 1062968266563715108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646737) (lf 89619861889040) (lf 8707709977384637136946) (lf 1646737)) (node (lf 1071961176664260750) (lf 102265050841116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 891794096455729172) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 6936777489418304241676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 136350381572140) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 35737953558581) (lf 16912449580) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 115461539381286) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 6936777493816350752788) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 1080983768276009050) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697948) (lf 136351656640566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7047258181) (lf 882810542942093372) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 93465468026916) (lf 3326245) (lf 3326245))) (node (node (lf 10805813393) (lf 819754091852234776) (lf 10805813393) (lf 10805813393)) (node (lf 7047028807) (lf 136355548954736) (lf 7047028807) (lf 7047028807)) (node (lf 16040943823) (lf 115461539561554) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 118753161838630) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 6936777505910978658346) (lf 155659)) (node (lf 56628540137479) (lf 12885426200) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893197963) (lf 860285394758287372) (lf 13893197963) (lf 13893197963)) (node (lf 7718199347) (lf 129757338239080) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957921293) (lf 1135014318145765392) (lf 990899676335603768) (lf 24740957921293)) (node (lf 102816619602099) (lf 11677319212) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 122606955348004) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 846753702739410956) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 12215148598) (lf 1062960569982451786) (lf 810733704834072708)) (node (lf 103916399648923) (lf 8855256909476329340980) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 1004413778987139114) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 7453331363877431509012) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 9664036880) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 113262583201856) (lf 17248559293) (lf 17248559293)) (node (lf 13282196226605860044900) (lf 909834889686761540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 129749620293668) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1089541) (lf 3375473) (lf 8117414162626811232298) (lf 1089541)) (node (lf 129204361715851) (lf 1117024657037197336) (lf 129204361715851) (lf 129204361715851)) (node (lf 129757137682628) (lf 972854491702034444) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980418741) (lf 765688905285795852) (lf 16980418741) (lf 16980418741))) (node (node (lf 5301739535) (lf 878300893853155356) (lf 1062968266563715128) (lf 5301739535)) (node (lf 31339638579237) (lf 1135007169977434156) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 115461539381284) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224522429) (lf 8707854071681992327180) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31338296188949) (lf 13087801408) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064504349) (lf 12080283700) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 1004413779524010034) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 7969903248337021779988) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 117657408552976) (lf 778267) (lf 778267)) (node (lf 15369576645) (lf 117661166649416) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 1062972120760156228) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 945864778902454308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 1062942977796407338) (lf 4765048839)) (node (lf 11068532865973856059428) (lf 7379508363183486566428) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1071978770998050958) (lf 1004396185324437524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 76972793577484) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 100066497314860) (lf 909830485801779260) (lf 10805715085)) (node (lf 1499191) (lf 1117002666804314156) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 105015306240038) (lf 66526426865737) (lf 66526426865737)) (node (lf 115457138689183988937637950) (lf 81367618863124) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 688163) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187765) (lf 9150449851752004452406) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925351) (lf 122608834625592) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 111055640772644) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 100059182366744) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 1080981565829988436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 972888576562495562) (lf 16175177957) (lf 16175177957)) (node (lf 3227975) (lf 801734195516096550) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885787659) (lf 89619861700624) (lf 8707755013380910923826) (lf 2885787659)) (node (lf 1581201) (lf 9150449837458353291292) (lf 1581201) (lf 1581201)) (node (lf 102157552558725185994768402) (lf 945860935041040404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056315) (lf 8707664920497642422284) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 107214061338670) (lf 909834883848290372) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 819750795330633774) (lf 66524816023607) (lf 66524816023607)) (node (lf 104575551798932480008470554) (lf 120959097602086) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 7748434233061047418900) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 16644333688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 105565599039546) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1004413780195098684) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 882803388063301668) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 12080021528) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 12818571300) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040714415) (lf 1062972121699680338) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 882808885621522470) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 882798990016839722) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 109956800512024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461643) (lf 860290892316508172) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990835) (lf 6567707499954620760076) (lf 1990835) (lf 1990835))) (node (node (lf 9887652997286160605194) (lf 105564055535640) (lf 990900775847247928) (lf 9887652997286160605194)) (node (lf 133603213615283) (lf 900818886352863276) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972254741) (lf 14965735460) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025499227553852) (lf 882782499758440460) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5838675991) (lf 1135007172595253302) (lf 990910672257384536) (lf 5838675991)) (node (lf 138001260109995) (lf 102266661453876) (lf 138001260109995) (lf 138001260109995)) (node (lf 1567303803656110108) (lf 990896932791222314) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3326211) (lf 846758100785922068) (lf 3326211) (lf 3326211))) (node (node (lf 6936696433977169445004) (lf 98965710602256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 13282196226605860028488) (lf 945863680263340100) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408183) (lf 945859281344233508) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 882798992432857130) (lf 2483200005)) (node (lf 1053944578863022218) (lf 837755296490553372) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062970471896088716) (lf 105012756545548) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136355684057268) (lf 882782497342259212) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 13892722831) (lf 864780749122306076) (lf 7305793462074738245692) (lf 13892722831)) (node (lf 29140480991253) (lf 1080966172666970156) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 120959097602084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104127525053) (lf 801722100888141844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84628054252200188107210772) (lf 1135012670153392192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 136351522422836) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 990896933328093234) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 8707809040083765051412) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 136349106503696) (lf 778255) (lf 778255)) (node (lf 47834058006599) (lf 136352864600136) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 972886377539240006) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 1062958370958917668) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3539325) (lf 97863514652722) (lf 1630343)) (node (lf 25841409253391) (lf 6863008536317934354460) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302198289) (lf 81370236256276) (lf 5302198289) (lf 5302198289)) (node (lf 9150697582724241866934) (lf 6936741460621285212172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 109962102112300) (lf 945859282820808764) (lf 5570207763)) (node (lf 30239992635415) (lf 13825065004) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900403601361141784) (lf 105015977410598) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105567) (lf 6567806583544469602324) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 138549404860500) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 8043708257722201391158) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990891) (lf 118760074313784) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 801734195516096548) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627507527822) (lf 113254932512792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 16912449620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 111057654505546) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 93465468026918) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597722763) (lf 837759150552727568) (lf 1062947375842918450) (lf 9597722763)) (node (lf 131954281660560) (lf 9298059818845317169180) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 1004421474092253204) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332411) (lf 909804095509299212) (lf 8255332411) (lf 8255332411))) (node (node (lf 46732801155093) (lf 837768497676632116) (lf 8117540277710028996676) (lf 46732801155093)) (node (lf 66524279119897) (lf 109962840309806) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139091) (lf 129757338239014) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034801) (lf 8707664924895688933396) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 1135039058432458864) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 8043708259921224646714) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 990896933999181884) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 972875381952888868) (lf 3375405) (lf 3375405))) (node (node (lf 417827) (lf 837769590141796376) (lf 417827) (lf 417827)) (node (lf 14564270279) (lf 118760074371160) (lf 14564270279) (lf 14564270279)) (node (lf 7584211053) (lf 122610042863704) (lf 7584211053) (lf 7584211053)) (node (lf 3490135) (lf 103361072824358) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 1062957271447273510) (lf 90117)) (node (lf 10773348927599370608674) (lf 1080963973643681816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12175328519692063694914) (lf 105012755988492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 120953259155548) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 981891930814890000) (lf 972880879511109688) (lf 13624270987)) (node (lf 63225878454323) (lf 119857237147676) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089988771729391762) (lf 122605479460884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980598971) (lf 1062926485121597452) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 8117540278809540624454) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 136351119769646) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 93464864161834) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050817) (lf 945837291111645204) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730843) (lf 864770297587499024) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 119859250413626) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 122608163815484) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 107756703383588) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335431) (lf 3342697) (lf 93465468141610) (lf 1335431)) (node (lf 32438747488267) (lf 136347495596056) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906611403) (lf 891817738975625228) (lf 15906611403) (lf 15906611403)) (node (lf 16309182643) (lf 7453151215494289850380) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 1335320) (lf 111057654333496) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 1135006070465789996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 107758515421220) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599021) (lf 909804097522712588) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 9150449850652492824628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 105015306289202) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 7969876226739257507860) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615890572) (lf 9150422809263519252496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 9150666030031676768320) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 990899682979577924) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 891820483057057828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3473785) (lf 909820590197129258) (lf 1613957)) (node (lf 33538124898317) (lf 10469343260) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302181903) (lf 1062972117002059788) (lf 5302181903) (lf 5302181903)) (node (lf 8121147447) (lf 76972793561100) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 10940022812) (lf 8707746011679214305340) (lf 13892968591)) (node (lf 11363464596172608782372) (lf 1116998268757737516) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1777753) (lf 14966128676) (lf 1777753) (lf 1777753)) (node (lf 1056863) (lf 909808493555646484) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 13423370312) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 8855274924974350483510) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 1062972119552196658) (lf 942187) (lf 942187)) (node (lf 3473689) (lf 1062930883168501780) (lf 3473689) (lf 3473689))) (node (node (lf 1564833) (lf 864776894657298456) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 117661569302606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314407980) (lf 108858631249990) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195205) (lf 115455700910116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646727) (lf 3473791) (lf 7748479285549995622450) (lf 1646727)) (node (lf 16040452267) (lf 7084387479601361141788) (lf 16040452267) (lf 16040452267)) (node (lf 1513271052682723344) (lf 882810540257738772) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 13872528070710259417176) (lf 8117333081340843999244) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12013707411) (lf 119859854393388) (lf 990895279094595644) (lf 12013707411)) (node (lf 135252682399922) (lf 14630469676) (lf 135252682399922) (lf 135252682399922)) (node (lf 136354006221000) (lf 122608834625574) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056383) (lf 765693307493105684) (lf 2056383) (lf 2056383))) (node (node (lf 51129505521677) (lf 1135024766928781398) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971869) (lf 117659958689846) (lf 139100905971869) (lf 139100905971869)) (node (lf 8929278100447367282850) (lf 14966128696) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 945849385739436068) (lf 3227941) (lf 3227941))) (node (node (lf 2214797329) (lf 138546786959384) (lf 2214797329) (lf 2214797329)) (node (lf 48933166964805) (lf 131956025983066) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 972892974609006674) (lf 16175194343) (lf 16175194343)) (node (lf 3178833) (lf 103358120001574) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 1062968266563715110) (lf 90119)) (node (lf 30239724199943) (lf 12482723864) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 122604942049292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 1062972122370768988) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 1116982327450206224) (lf 891820483057057848) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 810743593928343596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369477) (lf 14965588004) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846250171) (lf 7748479264659274694668) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771907383428) (lf 1135014320561684532) (lf 8117540281008563880010) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 7379517383576880857140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 882810541734133802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1157563659344281792) (lf 1062930883168108564) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 103914654638221) (lf 819734300642869264) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 109964048269376) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 891820491177246788) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 118753161838628) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335443) (lf 3260781) (lf 7453331375972059414570) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 16107044888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832672909) (lf 945860934504169484) (lf 14832672909) (lf 14832672909)) (node (lf 16980582629) (lf 666609717644263436) (lf 16980582629) (lf 16980582629))) (node (node (lf 702640716170477700) (lf 138549404860440) (lf 1062964968028782648) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 100061195714604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 122608834625572) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050861) (lf 972854492306014220) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429905047) (lf 105564055699520) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 9298059832039456702516) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 7969885233938512265236) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 109960827043856) (lf 778273) (lf 778273)) (node (lf 11953940559313576148996) (lf 8855365006862502707272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 122608700686404) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 990899676335603748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3219847) (lf 8707836073776157229098) (lf 1105927)) (node (lf 59927477723173) (lf 6715425576528734748700) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 105013292875796) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 846753699786440716) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 98966985670700) (lf 8707755018878469062716) (lf 9731956877)) (node (lf 12148170901) (lf 981894675969933356) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882121) (lf 105014769303590) (lf 66526426882121) (lf 66526426882121)) (node (lf 974959) (lf 81370840072212) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 1080977167783411747) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 864791189650931766) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 107758515421240) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 103358119854116) (lf 3440925) (lf 3440925))) (node (node (lf 1564827) (lf 1134992876326060056) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 136353267253326) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175177963) (lf 945866978798223434) (lf 16175177963) (lf 16175177963)) (node (lf 3342661) (lf 120953259130916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960827551876) (lf 138549404860483) (lf 7969876243231931924530) (lf 109960827551876)) (node (lf 1581231) (lf 7379562406379015110684) (lf 1581231) (lf 1581231)) (node (lf 63227623530515) (lf 1004411578487455764) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712130777) (lf 7231925394598193938444) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013756563) (lf 138549404860460) (lf 891820485338775620) (lf 12013756563)) (node (lf 31339772813337) (lf 810743596075876398) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278219) (lf 122609640030246) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 7231925398996240449556) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569869) (lf 1135026963804553306) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 138550679928886) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 882808887433527356) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 1062942977795899428) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 864790088797028376) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745223) (lf 138554572243056) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 115455701016658) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 120952453529638) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 801734199140040746) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 1080969471201902616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15772377291) (lf 1004400582834143244) (lf 15772377291) (lf 15772377291)) (node (lf 2023667) (lf 666609713080860684) (lf 2023667) (lf 2023667))) (node (node (lf 24740957888517) (lf 89620666875928) (lf 107759119401016) (lf 24740957888517)) (node (lf 100617462112403) (lf 819754091852234796) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 105015306240036) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926889492573) (lf 8707709956493916209164) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 98966516703364) (lf 13087719478) (lf 8707836095766389784658) (lf 98966516703364)) (node (lf 138001394393267) (lf 9150404814656219037748) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 945860936517435434) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 7748479269057321205780) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 1080943082922672144) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 12885590080) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040712) (lf 909834883244310596) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326259) (lf 882808885621522468) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 846770195413827626) (lf 1409392645)) (node (lf 837765199679471754) (lf 1135043453861691416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120959836651660) (lf 1004421473555382284) (lf 120959836651660) (lf 120959836651660)) (node (lf 138555110080740) (lf 801717702841630732) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 3154239499) (lf 819744752848519196) (lf 120953259130936) (lf 3154239499)) (node (lf 31339638579221) (lf 864793387331960876) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 122609640030244) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980484317) (lf 1062926485121990668) (lf 16980484317) (lf 16980484317))) (node (node (lf 48932092846101) (lf 1080969474624847936) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860085) (lf 117659824472116) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 945860937054306354) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 909808495569223700) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 119856431841296) (lf 188431) (lf 188431)) (node (lf 13490495621) (lf 119860189937736) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 1004413780866187334) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 972886377069330468) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9666409167489918418951) (lf 3441021) (lf 846774590507515954) (lf 9666409167489918418951)) (node (lf 11068532865973856059404) (lf 810733700471226396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998018190) (lf 860285395295158292) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 1062926485121449996) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319057) (lf 100060054863916) (lf 8707773033276978577468) (lf 1319057)) (node (lf 31339772796967) (lf 1135017065582231596) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972287513) (lf 122607492284454) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105595) (lf 846758097832951828) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1335380) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 9298023804341949300790) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 111063492804664) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 118753161691172) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 102258474057752) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 14630469716) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 1004421477716131914) (lf 16980517101) (lf 16980517101)) (node (lf 3260743) (lf 93462246801446) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033271307) (lf 810737552788455440) (lf 909824988243640370) (lf 5033271307)) (node (lf 1974465) (lf 9298023790048298139676) (lf 1974465) (lf 1974465)) (node (lf 102158438002440724053245970) (lf 1004418175557320724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 846753699786588172) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 11678277678) (lf 8707773037675025088580) (lf 1220629)) (node (lf 66524279136281) (lf 100067235512366) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 122610311200806) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 7969795161945964691476) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 16644595832) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 9298023806540972556346) (lf 532543) (lf 532543)) (node (lf 1941733) (lf 945860937725395004) (lf 1941733) (lf 1941733)) (node (lf 3162411) (lf 891810587452260388) (lf 3162411) (lf 3162411))) (node (node (lf 303139) (lf 1080962874132037656) (lf 303139) (lf 303139)) (node (lf 7047159881) (lf 12818571320) (lf 7047159881) (lf 7047159881)) (node (lf 8855513644349823500462) (lf 990910678095855704) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424597) (lf 891816085010481190) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 891806189405798442) (lf 1335429)) (node (lf 1400875) (lf 13422362648) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1004406080392364044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 666609714423037964) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997285959254020) (lf 109964249595928) (lf 108858631045176) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 98961684070444) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 105015977410596) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020102025499227422780) (lf 8707745985290935238668) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838659603) (lf 1135014320695902262) (lf 1062968266563846232) (lf 5838659603)) (node (lf 7010609527555859234970) (lf 7379562419573154644020) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567320846287716380) (lf 1004423674591936554) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3350935) (lf 8707709960891962720276) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 7084369458605781860368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 119859653066816) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1004418178778546244) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 972880879511109668) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 8707746001783609655338) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 864776894657429532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129757137633420) (lf 76972794044428) (lf 129757137633420) (lf 129757137633420)) (node (lf 138554707312820) (lf 891789696731217932) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 11745222795) (lf 927831143905607708) (lf 7748515319844572790844) (lf 11745222795)) (node (lf 33538930286629) (lf 1135009369000722476) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 120952655151140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 81367618846740) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028832560988180) (lf 109964249694280) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738221977645) (lf 138550545711156) (lf 35738221977645) (lf 35738221977645)) (node (lf 876645) (lf 1004423675128807474) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 8117540251321749930004) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 138548129792016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 138551887888456) (lf 56630687948871) (lf 56630687948871)) (node (lf 68726792429613) (lf 1004421477447696454) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506497) (lf 111057654333476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 1062947375842525234) (lf 13355835527)) (node (lf 61026049810471) (lf 7084369465202851627036) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948817) (lf 122605479067668) (lf 7583948817) (lf 7583948817)) (node (lf 2039929) (lf 7231889365801174908940) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 113260637044780) (lf 8707809062073997606972) (lf 3422740499)) (node (lf 65424633159703) (lf 117653516222508) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762043081) (lf 122608163455014) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105535) (lf 765693304271880212) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 981902379597906006) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 113261912113206) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 122610042732600) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 93462246801444) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 5637505048) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 119861129461846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 122609103339594) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 1062942977795899430) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10403029131) (lf 864780748316999696) (lf 882808885621522488) (lf 10403029131)) (node (lf 1466419) (lf 113260167282716) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 990896931314827284) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255135803) (lf 945832893065134092) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 963877534721294388) (lf 972885278631592004) (lf 46732801187861)) (node (lf 66524816023577) (lf 113261375242286) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439131) (lf 860285396771553322) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034753) (lf 846758097833099284) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186389) (lf 1135043456478969976) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581247) (lf 113262180548666) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 990895278490615868) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 990889780730806308) (lf 3391789) (lf 3391789))) (node (node (lf 1400995) (lf 864791188308672536) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 120959097626716) (lf 14564270277) (lf 14564270277)) (node (lf 7584211049) (lf 1062968272133914712) (lf 7584211049) (lf 7584211049)) (node (lf 3539287) (lf 1062952873400696870) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 1062958370958917670) (lf 155653)) (node (lf 10773348923200854310916) (lf 1116992771199516696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175256455500754599946) (lf 76972189581324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 122610311299164) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 10939924496) (lf 990895278289027128) (lf 11476885643)) (node (lf 32439284424723) (lf 131951865233436) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089990970752647314) (lf 1062930883168428052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 7231970430594467725324) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 1080962877555081268) (lf 972886378143219782) (lf 99516339626131)) (node (lf 32439015923739) (lf 138550143057966) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 122606955462698) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 972858889278521364) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 9663873040) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 131953878499386) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 1062954528037240892) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 108856349229092) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3178861) (lf 1062942977796014122) (lf 1204363)) (node (lf 58827831894059) (lf 14362001432) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832722061) (lf 1004411577950584844) (lf 14832722061) (lf 14832722061)) (node (lf 16980582643) (lf 7748299120674179547148) (lf 16980582643) (lf 16980582643))) (node (node (lf 9731940485) (lf 1597464) (lf 1062960569982206008) (lf 9731940485)) (node (lf 8929061901273753084066) (lf 837769590141796396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215151174) (lf 122608700391460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599005) (lf 8117513225325939146764) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642899) (lf 1135009371618508858) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 122607492333618) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 8117450179329202356244) (lf 3260685) (lf 3260685))) (node (node (lf 270363) (lf 7600923328666862616592) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 9298276011418640646208) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1004423676336767044) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 909834881834975268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 8117513241818613563434) (lf 10000375941)) (node (lf 59927477723179) (lf 1080949679992438812) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717255) (lf 105013292859412) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 1062926485121433612) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 13087506460) (lf 7748524327043827548220) (lf 7600842263877932630150)) (node (lf 11363464596172608782356) (lf 1135012667535654956) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48934106603593) (lf 129755190755364) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007735) (lf 945837291111481364) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 113262784577614) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 9150422830154240180278) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 105015977410616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 93461307244580) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 900805692213133336) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 8855401038958056620110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788191944845590572) (lf 122608834904134) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227973) (lf 1062964968028782628) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187973) (lf 3506559) (lf 7969840214434912895026) (lf 1187973)) (node (lf 16040452239) (lf 7379535384781250838556) (lf 16040452239) (lf 16040452239)) (node (lf 184725470248976) (lf 1004410478975811604) (lf 184725470248976) (lf 184725470248976)) (node (lf 13872528070710259417144) (lf 765688909446594572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 1335340) (lf 8707854098070271393852) (lf 14161191059)) (node (lf 1107989974220161174) (lf 16107044908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354006221000) (lf 111063492804646) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023663) (lf 8707628896098669903892) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 14631067738) (lf 33537050976269) (lf 33537050976269)) (node (lf 864795044787683484) (lf 119858981978166) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876069) (lf 129755190755384) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 972870983906312228) (lf 3260709) (lf 3260709))) (node (node (lf 4362346521) (lf 864786790262095896) (lf 4362346521) (lf 4362346521)) (node (lf 57729259987013) (lf 136354072559706) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 1004421478253002834) (lf 16175194319) (lf 16175194319)) (node (lf 3211601) (lf 107756703383590) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 129749620686886) (lf 155655)) (node (lf 56628540203047) (lf 1135009369000722456) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 860280996711710732) (lf 14698537163) (lf 14698537163)) (node (lf 7986896947) (lf 129755190755432) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 1116999919636250640) (lf 945863679390810168) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 819750793317302316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 105014769303588) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846119099) (lf 7969840193544191967244) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703378) (lf 837769597188259894) (lf 972888577166475338) (lf 98966516703378)) (node (lf 94905178124558541550600218) (lf 819754093865517108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 882798991828877354) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7231970434992514236436) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 864770297587662864) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 9150485886046581620800) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 891820484734795844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 120952453529636) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3342701) (lf 7748479281151949111338) (lf 1597587)) (node (lf 102816082649227) (lf 16643981336) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906414733) (lf 1004418175020449804) (lf 15906414733) (lf 15906414733)) (node (lf 16980582581) (lf 8707529812508821061644) (lf 16980582581) (lf 16980582581))) (node (node (lf 1171471) (lf 89620667007004) (lf 990910671452045368) (lf 1171471)) (node (lf 1482805) (lf 12214255660) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 111057050353700) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050845) (lf 8707836057283482812428) (lf 17249050845) (lf 17249050845))) (node (node (lf 963870385950048390) (lf 981890282822516800) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 113261777895476) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 882803389875388466) (lf 778331) (lf 778331)) (node (lf 3408145) (lf 8117459186528457113620) (lf 3408145) (lf 3408145))) (node (node (lf 221207) (lf 113259361976336) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 963880277192114248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 1062957277017636932) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 107759119400996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 990885383489945642) (lf 2617368583)) (node (lf 59926403915789) (lf 6862999529118679597084) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998051014) (lf 122605478920212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 891789696731234316) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187983) (lf 98960543219756) (lf 7748542341442337062972) (lf 1187983)) (node (lf 12685058197) (lf 13422362668) (lf 12685058197) (lf 12685058197)) (node (lf 48934106505241) (lf 93464864047142) (lf 48934106505241) (lf 48934106505241)) (node (lf 974943) (lf 1062930883167944724) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 117660831105108) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 105565330604086) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 122608700391480) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 107756703236132) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 95660598984728) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 138552290541646) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 1004418179181199434) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 1062970465587003428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 89619861536784) (lf 882803390479368242) (lf 1138699)) (node (lf 1433745) (lf 864776895999770652) (lf 1433745) (lf 1433745)) (node (lf 63228026216531) (lf 909808494965243924) (lf 63228026216531) (lf 63228026216531)) (node (lf 17249018073) (lf 7969795157547918180364) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161240211) (lf 138551552344108) (lf 8707755023276515573828) (lf 14161240211)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626206978123) (lf 118760074313766) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 7305712375291212873748) (lf 1958079) (lf 1958079))) (node (node (lf 85835946946058649289785356) (lf 16107462768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429913244) (lf 9150666024534118629430) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693637) (lf 1004410481660166204) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 97860293378084) (lf 3211559) (lf 3211559))) (node (node (lf 12953329809) (lf 900818886352863256) (lf 12953329809) (lf 12953329809)) (node (lf 5973286981) (lf 138555109113976) (lf 5973286981) (lf 5973286981)) (node (lf 16040911055) (lf 122609640210514) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 6979780646) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 8707664936990316838954) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1116998268757737496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504331) (lf 105012756152332) (lf 14698504331) (lf 14698504331)) (node (lf 2056435) (lf 666609713215078412) (lf 2056435) (lf 2056435))) (node (node (lf 9887580933094851559428) (lf 10939105304) (lf 1062957271447273528) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 837768490630152236) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076869) (lf 122607492284452) (lf 51133264076869) (lf 51133264076869)) (node (lf 68726792364093) (lf 7305793435686459179020) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 990907373722501202) (lf 1237015)) (node (lf 103916399583387) (lf 7084387492795500675124) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 972882534281707562) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 7969840197942238478356) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730837) (lf 95667175669776) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 1116998268757901376) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 1004413780731969604) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375413) (lf 891816085010481188) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 8707709972986590625834) (lf 2483134469)) (node (lf 1053944579064422562) (lf 810733698323677212) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129755929673868) (lf 990896930777956364) (lf 129755929673868) (lf 129755929673868)) (node (lf 1135043461781422260) (lf 76969572335628) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 3154239495) (lf 878301993364799516) (lf 1062970465587003448) (lf 3154239495)) (node (lf 33538661834789) (lf 900822184887795756) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 118760074313764) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980484285) (lf 81366410887188) (lf 16980484285) (lf 16980484285))) (node (node (lf 10330428900450345598996) (lf 1080971125838446656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 119858847760436) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 972882534818578482) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 7969939277134040809492) (lf 3178773) (lf 3178773))) (node (node (lf 778263) (lf 9150566924451595370512) (lf 778263) (lf 778263)) (node (lf 1026930679425286276) (lf 8855419050058031251528) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 1004418178912763974) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 990900775847247908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171591) (lf 3473789) (lf 882803388063350834) (lf 1171591)) (node (lf 11068532865973856010252) (lf 98966515908636) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8781650092016033906830) (lf 1004400583371014164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 6567806579146423091212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 102265520603180) (lf 7969939299124273365052) (lf 1204243)) (node (lf 31339772796951) (lf 113255335444524) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426865689) (lf 12818251814) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105591) (lf 882786895388786708) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1597524) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 109963377180726) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 122609103093816) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 6979633188) (lf 3408159) (lf 3408159))) (node (node (lf 1564815) (lf 105557411594264) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 16107044948) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 1004423676739420234) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 846770192460890150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033517067) (lf 878300893047848976) (lf 972875383026942002) (lf 5033517067)) (node (lf 1974417) (lf 900805693018800156) (lf 1974417) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 972882532805312532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 882782497342423052) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004497941) (lf 13087653934) (lf 8117513256112264724548) (lf 29139004497941)) (node (lf 35737953542169) (lf 102266258800686) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357895706) (lf 12818645030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 8117369114535909539860) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663780156267462668) (lf 16912769148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 109963645616186) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1004418178241675324) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 909824986230177828) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 1116991671687872536) (lf 319523) (lf 319523)) (node (lf 119310502125765) (lf 105015977697340) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 1004423677678944344) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 945859281344233510) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 909820588183715882) (lf 1597573)) (node (lf 32438747504683) (lf 1117002666804314136) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832722117) (lf 882810539720867852) (lf 14832722117) (lf 14832722117)) (node (lf 16577880243) (lf 6936642381429482881036) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605188) (lf 13086916632) (lf 1062958370958917688) (lf 9887652997286160605188)) (node (lf 133603213631667) (lf 963869282075574316) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200348022960848916) (lf 103360468844580) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852675792889672121417788) (lf 7969885229540465754124) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175943) (lf 864793393975787578) (lf 1062970465587101788) (lf 3691175943)) (node (lf 9224227824150620029098) (lf 864790090139303988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043740) (lf 105014769811498) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3408135) (lf 7305793440084505690132) (lf 3408135) (lf 3408135))) (node (node (lf 8117414157133615939732) (lf 100065222246416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 972885284470063172) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 990895278289027108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 7969885246033140170794) (lf 4630814725)) (node (lf 33538124898341) (lf 900805692213264412) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 122604942589964) (lf 1695823) (lf 1695823)) (node (lf 138555109966004) (lf 945832893064970252) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 13892706443) (lf 89620667334684) (lf 7969876248729490063420) (lf 13892706443)) (node (lf 33538930286613) (lf 900825483422728236) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 122610311200804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056891) (lf 846758097832935444) (lf 1056891) (lf 1056891))) (node (node (lf 10330573028833030774806) (lf 963880282359513160) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35738221977629) (lf 7084387493895012302902) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 105015306682418) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 972858890352525332) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 85764859985944) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 963883575726997582) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 990900782491205702) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 1062960569982205988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 7231970451485188653106) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 819740899725983772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583899665) (lf 860290892853379092) (lf 7583899665) (lf 7583899665)) (node (lf 66528440295513) (lf 7305676342096147333132) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570453523) (lf 10939433004) (lf 8117540273311982485564) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 688172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 107764957872166) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056439) (lf 6936741465019331723284) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 14362632278) (lf 14698373275) (lf 14698373275)) (node (lf 106115557138589) (lf 12214501430) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925283) (lf 120959097602104) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 846770192460890148) (lf 3522847) (lf 3522847))) (node (node (lf 2214830105) (lf 360472) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1062960569982378058) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 846774590507466790) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476770955) (lf 878307490117713936) (lf 891816085010481208) (lf 11476770955)) (node (lf 32439284441139) (lf 10469670940) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1004423673115541524) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599027) (lf 972854491232010252) (lf 16980599027) (lf 16980599027))) (node (node (lf 83417800140907063963435012) (lf 981883685752750132) (lf 8707836088069808390212) (lf 83417800140907063963435012)) (node (lf 11511308769138242404404) (lf 11677630510) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 138003542139083) (lf 801734198536060970) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969217) (lf 882786895388934164) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230805) (lf 79167790186512) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 12482936890) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1004423675799896124) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 97863514603556) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 900819985864507416) (lf 1466531) (lf 1466531)) (node (lf 118760746303684) (lf 12818645087) (lf 118760746303684) (lf 118760746303684)) (node (lf 70926084186217) (lf 1062968266563772504) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211609) (lf 891820483057057830) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 111057654333478) (lf 286725)) (node (lf 10773348927598900822020) (lf 1135007169977434136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328513094792527882) (lf 122604942032908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17248952557) (lf 1062970471157170268) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 13087408144) (lf 103361072824376) (lf 13624369291)) (node (lf 63225878470707) (lf 136349911810076) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 1062972117538930708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 7305757406889440149516) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1080971125033140276) (lf 8707836089169320017990) (lf 99516339626117)) (node (lf 67623924949035) (lf 6863008549512073887796) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 860290894329774122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 990873288056438804) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638229) (lf 1116971880478343184) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601592) (lf 136351925076026) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 1062952873400983612) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 111055640920100) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3195245) (lf 7231970447087142141994) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1080981565829988376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463885) (lf 909832137485139980) (lf 15906463885) (lf 15906463885)) (node (lf 16712097973) (lf 7969660049559096819724) (lf 16712097973) (lf 16712097973))) (node (node (lf 10537279629) (lf 131952334995480) (lf 972892974139195448) (lf 10537279629)) (node (lf 8929043885775664726162) (lf 864791188308672556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 108864469516324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598973) (lf 945832894541742092) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282159239) (lf 927847087293972544) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 900818887158333492) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353181) (lf 860290894866645042) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 882786897804951572) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 105562780467216) (lf 270359) (lf 270359)) (node (lf 11953940565910847266882) (lf 8043708267617806041160) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906726091) (lf 107764958167108) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 945863679390810148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 8117540263416377835562) (lf 13221601413)) (node (lf 59926403964941) (lf 1134992876326191132) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 81370236092436) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 765688905285812236) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 1080953531236483100) (lf 7969885255928744820796) (lf 1187857)) (node (lf 103915996995733) (lf 109956800512044) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882133) (lf 129749620613156) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007727) (lf 972858889278357524) (lf 1007727) (lf 1007727))) (node (node (lf 3959644179) (lf 13825761358) (lf 3959644179) (lf 3959644179)) (node (lf 33538661785629) (lf 9297996782744185028662) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 122608163455032) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 97859890626596) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 10469212184) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 119860592590926) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314358828) (lf 1062958370959122502) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260741) (lf 118754235842596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646725) (lf 3539327) (lf 846774593460338738) (lf 1646725)) (node (lf 131403384971407) (lf 837755298235498524) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 891817739512496148) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 8707628891700623392780) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013723795) (lf 1597484) (lf 1062952873401057340) (lf 12013723795)) (node (lf 135252682399894) (lf 16643981356) (lf 135252682399894) (lf 135252682399894)) (node (lf 16644776136) (lf 122609103093798) (lf 16644776136) (lf 16644776136)) (node (lf 2023647) (lf 801722101290909716) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 14631329882) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730676) (lf 131953610063926) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315726437) (lf 129757338239032) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 990885382684229668) (lf 3309861) (lf 3309861))) (node (node (lf 4362346513) (lf 11677319192) (lf 4362346513) (lf 4362346513)) (node (lf 5973286983) (lf 138553095848026) (lf 5973286983) (lf 5973286983)) (node (lf 16175194287) (lf 1004423677276291154) (lf 16175194287) (lf 16175194287)) (node (lf 3244369) (lf 108856349229094) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 801734195918815274) (lf 548871)) (node (lf 56628003266567) (lf 900825483422728216) (lf 56628003266567) (lf 56628003266567)) (node (lf 15772278987) (lf 1004396184787566604) (lf 15772278987) (lf 15772278987)) (node (lf 8255332403) (lf 129749620686943) (lf 8255332403) (lf 8255332403))) (node (node (lf 24740152582149) (lf 1134996725959720976) (lf 972885277557686328) (lf 24740152582149)) (node (lf 92487031319405306755432466) (lf 864786790262095916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 93464864047140) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298289549712696230074) (lf 8117414146134136815628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966046916740) (lf 107214598209590) (lf 990902975675990090) (lf 98966046916740)) (node (lf 103916399648939) (lf 100067638165556) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 1004410480452206634) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 7305757411287486660628) (lf 3187075) (lf 3187075))) (node (node (lf 121508719763613) (lf 79170474704912) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559201) (lf 9298059838636526469184) (lf 12953559201) (lf 12953559201)) (node (lf 108807751488355205487820872) (lf 1004411581708681284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277107) (lf 6979780644) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7969840210036866383914) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 16912449560) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611341) (lf 972882532268441612) (lf 15906611341) (lf 15906611341)) (node (lf 16711983285) (lf 76968364376076) (lf 16711983285) (lf 16711983285))) (node (node (lf 3154255887) (lf 810737553593761820) (lf 118754235842616) (lf 3154255887)) (node (lf 33538930286643) (lf 1116992771199516716) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 122609103093796) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249050813) (lf 990868890815528972) (lf 17249050813) (lf 17249050813))) (node (node (lf 31337759301653) (lf 12886237248) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064504365) (lf 981883680853753908) (lf 33539064504365) (lf 33539064504365)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 3440913) (lf 891794097059708948) (lf 3440913) (lf 3440913))) (node (node (lf 221199) (lf 9664364560) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 13422461000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187)) (node (lf 3277117) (lf 1062957271447273508) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 8707854088174666743850) (lf 2617434119)) (node (lf 59927477723149) (lf 7084360458003596869660) (lf 59927477723149) (lf 59927477723149)) (node (lf 999912930287337614) (lf 860280997248581652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 972854491231862796) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 107214463729708) (lf 7969903270327254335548) (lf 1187981)) (node (lf 103366241173652) (lf 1080973869248479276) (lf 103366241173652) (lf 103366241173652)) (node (lf 66526426882073) (lf 122606955348006) (lf 66526426882073) (lf 66526426882073)) (node (lf 909407) (lf 801722100888158228) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 119857706909780) (lf 10537361547) (lf 10537361547)) (node (lf 95509714816837451367415836) (lf 8855301946572114755638) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876131) (lf 108858027065400) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 108856349081636) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 98959536521240) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 14362001492) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091621) (lf 972888583004946506) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211591) (lf 129749620686884) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1812045835) (lf 734172510832263184) (lf 8707746006181656166450) (lf 1812045835)) (node (lf 1974447) (lf 105563585773596) (lf 1974447) (lf 1974447)) (node (lf 50033618214931) (lf 1004413777510744084) (lf 50033618214931) (lf 50033618214931)) (node (lf 140754200477912) (lf 801717706465624076) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161436819) (lf 878300895061114926) (lf 7969903274725300846660) (lf 14161436819)) (node (lf 35737953558553) (lf 7084369475098456277038) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 122610042732582) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445859000902036996286) (lf 7453286327881157722132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127537679366701088780) (lf 16107724912) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898681500) (lf 864793388674187322) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7315693605) (lf 909832140706365500) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 846774590507466788) (lf 3309863) (lf 3309863))) (node (node (lf 105563922071696) (lf 98961684070424) (lf 105563922071696) (lf 105563922071696)) (node (lf 7047028805) (lf 105013293342740) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 1062964968028889170) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 129749620293670) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 846770192461004842) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1135012667535654936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 122604942196748) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990867) (lf 6272559594774731063308) (lf 1990867) (lf 1990867))) (node (node (lf 9887652990688889487364) (lf 100066497314840) (lf 972886377069330488) (lf 9887652990688889487364)) (node (lf 102816485367955) (lf 864790088797028396) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076821) (lf 12818251812) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020102025499227553884) (lf 7969876222341210996748) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3691192343) (lf 1116992774085738550) (lf 1062964968028962898) (lf 3691192343)) (node (lf 138001394393259) (lf 837768492375031860) (lf 138001394393259) (lf 138001394393259)) (node (lf 1567320846287716436) (lf 972870984376451114) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3318163) (lf 8117414150532183326740) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730829) (lf 7084360451406527102992) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 1135012667535818816) (lf 581699) (lf 581699)) (node (lf 13282196226605860044872) (lf 945863686705791044) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359031) (lf 909830483788398628) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 7305793452179133595690) (lf 4630618117)) (node (lf 1053937981793255562) (lf 819740897712635932) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129757137682572) (lf 1004423672578670604) (lf 129757137682572) (lf 129757137682572)) (node (lf 138555110080692) (lf 846753699786424332) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 129749620686904) (lf 5301985295)) (node (lf 33538661834773) (lf 12482723884) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 122610042732580) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980353213) (lf 765693303332306964) (lf 16980353213) (lf 16980353213))) (node (node (lf 10330573015638421454868) (lf 1116998271643877440) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 68723570860077) (lf 131953475846196) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 972875382422962226) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 8117513229723985657876) (lf 3277077) (lf 3277077))) (node (node (lf 516111) (lf 131951059927056) (lf 516111) (lf 516111)) (node (lf 1630279) (lf 131954818023496) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 972886383981690950) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 108858631045156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3506557) (lf 972875381952938034) (lf 1237127)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 7583948873) (lf 105013293023252) (lf 7583948873) (lf 7583948873)) (node (lf 16577650871) (lf 765688906225369100) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 105564055535660) (lf 8117513251714218213436) (lf 3422724115)) (node (lf 31339772698647) (lf 981897974504865836) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426767385) (lf 14965735462) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105583) (lf 81370840088596) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 131952334995540) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665309) (lf 9150485880549023481910) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892515) (lf 122609640030264) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 129749620146212) (lf 3440927) (lf 3440927))) (node (node (lf 1826959) (lf 109955994976280) (lf 1826959) (lf 1826959)) (node (lf 7896134315035445444742) (lf 16643981396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 111063493050442) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 882798990016725030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 80396297311661228071944203) (lf 819744752043212816) (lf 8707836078174203740210) (lf 80396297311661228071944203)) (node (lf 16174817425) (lf 109961632350236) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020456222074355730) (lf 972858889748545556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332443) (lf 891789696731381772) (lf 8255332443) (lf 8255332443))) (node (node (lf 46731190542357) (lf 1135014320159031342) (lf 8707809066472044118084) (lf 46731190542357)) (node (lf 66524816023605) (lf 105564793733166) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 129755190755366) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 801722104512135188) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736230924) (lf 16913031292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 9298059835337991585850) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 972882535489667132) (lf 1876165) (lf 1876165)) (node (lf 3309867) (lf 945853783786012708) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 1135006070465789976) (lf 352291) (lf 352291)) (node (lf 13490512069) (lf 107764958093380) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946281) (lf 118754235899992) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 972880879511109670) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 972870983906426922) (lf 1138823)) (node (lf 25841543503883) (lf 13825064984) (lf 25841543503883) (lf 25841543503883)) (node (lf 15906463941) (lf 882782499154460684) (lf 15906463941) (lf 15906463941)) (node (lf 16846315731) (lf 7231790286609372577804) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 117658683621400) (lf 972888576092618808) (lf 9731940491)) (node (lf 133602945163411) (lf 981883680853491756) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 122608163455012) (lf 1761367) (lf 1761367)) (node (lf 14020088513050138345532) (lf 891789699013197836) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5838659591) (lf 981886984287633466) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150620029082) (lf 105565196386356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567320846287667228) (lf 93465468461098) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3457291) (lf 7453367392674450538516) (lf 3457291) (lf 3457291))) (node (node (lf 8117414157133615939724) (lf 9150404794865009737744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 136352327729216) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 972885278027612228) (lf 7315742763) (lf 7315742763)) (node (lf 3277113) (lf 103361072824356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3424633) (lf 891806191687614506) (lf 1155205)) (node (lf 24741897609229) (lf 85767544471580) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1062954524816015372) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 972854491231846412) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 107212853379100) (lf 8117450201319434911804) (lf 11745222791)) (node (lf 31339638464533) (lf 105558753935404) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 12818645028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 882786895388770324) (lf 1056887) (lf 1056887))) (node (node (lf 10330573028833030774804) (lf 963880284506996808) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 68723839311925) (lf 837769591886659638) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 97863514972210) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 8707836061681529323540) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 810733698323546136) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 13825114190) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630630956) (lf 1004423676470984774) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3547567) (lf 972892974139195428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3408255) (lf 7305757427780161077298) (lf 1187975)) (node (lf 11142328850567594819598) (lf 100066027552796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184725470298184) (lf 846758100181942292) (lf 184725470298184) (lf 184725470298184)) (node (lf 66528440295481) (lf 7748398199865981878284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 117658683621420) (lf 972880880585080892) (lf 10134659219)) (node (lf 135801968418967) (lf 14362001452) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564376776) (lf 122608700391462) (lf 14564376776) (lf 14564376776)) (node (lf 2056431) (lf 7969759133148945661972) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 1116992771199762486) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990851) (lf 12818645048) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 882798990016725028) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 131948911886360) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 136353804124246) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 1062972121162809418) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 882803388063301670) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624254603) (lf 107212048072720) (lf 909830483788398648) (lf 13624254603)) (node (lf 63225610018867) (lf 1134992876326518812) (lf 63225610018867) (lf 63225610018867)) (node (lf 1089990970954113218) (lf 105013293416468) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599019) (lf 990868890009927692) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980732527781374738436) (lf 981891933230809140) (lf 990899677141106756) (lf 83418980732527781374738436)) (node (lf 11511308765289750364184) (lf 117659421818926) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138003407855819) (lf 1004400584847409194) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 891794094777892884) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186381) (lf 810727101253746704) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 1135009369000935482) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 105015977771068) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 1062947375842476068) (lf 3359023) (lf 3359023))) (node (node (lf 29140078338053) (lf 100061195714584) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 860268902083624972) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 1062972122102333528) (lf 7584194665) (lf 7584194665)) (node (lf 3359067) (lf 972885277557686310) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p37318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0413444558a6e1152119c1fb046508de0fd8236846b07ec11a45038a66140a20dc3a10835113e29b844e889b14dc22644538a6e114a171c37f05c50b9e1bf82e688ff0e8c23f432386fa0c8a18ec37d06390c6e1be831a847307ec11c4a1583f62852151c1fd05450a9e0fe82a6890f0e8c2434481874612021edc39f07b5130629a84c0897f14d425f44bd8a6a12f2170c37f05c10b961bf82e4855707f415542a583fa0a92154c1fd055108ee0fd823a87bb0e7c1ee43d9873e0f621eac39f07a90f5e1cf83d6890b0e8c24244b98a6a12e225dc53509750e4e1bd8392a42b179489d450b8a66142a283c5330a0d141629985048a1314cc28451ef874647ba8efc1fb23bd45ce29a9172a34707f48d1517f86fe45fa8dec28d237a040a909c19502191d0642087408eab1d540dd521180760eb2907c5530c691fe640887f88f3721043cd520d84c2020411b45cf8b92173c2b1520b817e02ec01743ad872a0eb2904d2030c11120e1d184828ea31efc3a85207829619ec23484f2a3db1a0c18e4faba3da3e9c75f84911f550ed602183b4a40b13542638a24a407178c2f08562907f210441f44838c46120a900c5350ca60f3425f448381de120a278c14508d213c28ffc3a10b66158a8fec0450b8d0c7e1be831ea3f7039424251f9891a124c65b83fb194947d68fa8cbca3ef14d427051f59966122465b51f3855600bc1168159064147be299853508fd0a360fc828ca1af0e8c0728482a17f42fc24d849321ad42fe8f790bea3e31a0c18f50bfa17e435c1fd848d21b947be24b849102d242ec1fd90d4a3db47b4762848f1d9147b624d84931f81469e38091a6a3d71c0c1c951e98746120a8f3c0af04bd47960f4835b0a4e4782190c37d0641478e1be8683064147860a8819ea3bf16cc0448238a3bb15a42ca4b238bde17ac2b143a9872a0ea2589c1f700e208a23b9c2470ee527d626b8bb093d7133c2668bb893d327ec4f489eb16120bec58949eb85de0bcc59149e993f627d44f482f113d5476e36e86d30cdd476637a869aa3af00dc8e951d583ee01d411451d38ada0eba3b9c56d0b3e0e540fb8071006e08a43b983ae8f93203c3e44739901e1ce28e8c5730d6a18d28e7c6b70c6d47363e5873b8f621cea8e5c6df0dc20f1c22651c981f605c28e3c6e30dbe09a28e2c7030d75470e2ee8379015e09728e0c6f7071146fe1ca856d075546f63c48734a37746bc37f86eea3730e7c29b853507b946de03a82268f1321243c451b581de121a16ec37705b90a7e017913f053e0b928d9c535228200bc0a681d8a3631ecc3bfc85d0efd1d264288748a35f19fc33e8562a35b16ac2f951ab8d02149435d44518a6e030c22851a98cf6052c18551a78bc21bba8d2c53306fa1a3437751a38c4603bc15341a38c26158c3248638834306840de81a2a34315ac103519f8b0601441e2519d832204228cdc8290ec5466638787c0a32f1ae41b5519583e600d41268208a32709348c8c5ff231f16742e0518d81c600ba8c5c59f048e17028c4c0ab02f206140ec5187875617148c0c7c5105320e44145161831645828bdce7d0842427a8bad1811f1615dc847803d0aca45d48954773a2f61dca8bad1751f1615dc847803d03e615cc85885650a9e15246ac8d5b049a09041258e7d203e420c11b823904c20c3c82b8207055a0ae478280450322458a8c2c241225545d67c58577211e00f41ca856522ea45dc1d551759f1615cc85891750aee423c01e85650e2f1f2438b91838ece44aa8c0c7670e2e1f247c58577211e00f41ca8565075615dc8bb908ea2ff195c09582e4a2fb1d7c89547d98fb245ee42487c0a2f317fc2e0517787de42ba8bac241049a407c03e8e7c840b00dc0fb823f0ae208128b9c657025612f28b8c10322df1d9439bc82f0e6d45b609e866922d71d14408884482271a04283410d8226006408645c780fa02aa2e1c5c70a76170a8b4c59d0b89459e345831ca2cb14fc2c95163821200948ac916181a202aa8acc0e101be0762003c57f000e16543b5d1590ed511462f88450a2bf14dc2f88454a2a309147b3513383fa0b2c89940098012000c8a847718a6e114238dc71b0ee145763b787d5901e1f523e6c8490fb11c3e38787cc800f001c000857f0429456e3e691599092206a8abc8490ee5455601281108fdf1f3c3ed47a18e361e82389c7130fdd454e0048001103b15f41e147118e2220723c7c7130f1d1f3e38887cea2a31674203514f8fba20e43f6514d873a0ed23b6c76d10961e2a3bbc7df0eed452e2e287d9109220928a4c84b0ed9451e07181108fbf1c5c3ef514590921daa3c6c78d0eeb20e43ba514381ca0442398c8370e61028e0f480a3033545060928129005d44fe0938123005d44f634081530a0d44ee299840d08a106de0db81af0cea0c3434e91398f462174426438b86e60e2a50ac08104c208ea502c05f00ca00ba31ec091019118de31e854b0c6d27ee5028a1505f20bb44fd4a15940a2d441758a14940b0bdc17482f5140944de89b833b064e2ada89bcb71065e2b0289ad135091212548465135a11e123c853513381c618641535131837e071c0cf512f838207240cf512d87e64302895c1f3040944a636d86d302a20c7a893d0870bfe4222892cbe5098e2f6a891c0450221448624584951e6d447e1ca84990751) (ReplayFast.packedGroup 6 0x4bee22880c30be24be68ef8268a5ef061c8ac52f5a5d64b7c97392eda5da4b7c138924b17d22e7c5738b03170e2f9451686fd043a0ca433d814b03ca4bce186838b25e31e943da52eda5be47941ad82790a4e4782975d2ed25d54bbe03e92e0a5db109c22852eba5be4ba605392e784f24b960f592e386c247aa94dd29b07554b862d48236a5bf09d496f51b1a3620972938c35b24e148c633d9230a497148492552df84e609bc38089b9173e2b9c58181e7015e4b745e585d30a4e182436f86bb064a0d6c1b18b8716720874932877f0f660e1417a8a2ca5bb1c042f2928ca5b7087419482530ef21df43bf87b904ba1b041c552d982a247c296bc6190c714b563d9838ca4734acc0ae923906414b4e5c38ae716064b4633d92a6a59f00fc05552cd8e8204d2961d2c302ae0a8a965c5730c694b0e8d192c305494b262d88238a58f03d40ee8170a58b19cc34e52c38c42141a960c04100d54afe09182e0a57b09f48d452bb81c60a8a95cc12b097d06de10e81b6a54f08748e192a706194ade10e91c2a56b191416e52b3882a056c28452b1881a4abe36986d7255b1424955c1c90ee14aa63a88172a54f1e943c05237828619d491b81728e3b1d0438e52a58ea21a6a951c045015513ce0a284f2a543072428445458e22151294fc097253b1ca43e5529b8b2a4a6638887c2a52f0104433802ea52b16cc3b852938b0e0f6a948c7012507174c94152238d02488a947c3cb089d4a362e98608a517038c944c041021d4a1e2a485590c7148e611b82330b6648e2942c3c707f94a0e35d92818dbe182293fc38b02e649f63a787baa4f7490c1d65279829a053c50252598286496293bc14d029e00ba92cc33924b149d608b813ca4e7185c86b527182a2478a937c43924db15dc31c526b8daa1b7435d52698e5220b2933c64f0ddd187630e86eea4cb177c12e51e183d64782931c59524c31c443b0525f869a3a4a914c345245149763728268a4b7050c92cc6750619495e2d48234a4ab15dc8a652538dee49461c5869d249f20bc3da524d843a0c32925c6812493054c91152478e22209a922c20724871da43e5524187121d1409e523fa27e0b9a91ec68d0a1548ee07b813885431a1c0aa82a106451ffe3ff8746a473057428447558e921d5291bc69d0ea31d4442c5235829619ec18652339cc209348255231829613d2917c29b05c1179e2f38608a45b474c1c5522b823204f2914c6f707151cfe39f8136a44f054c2845225828a144c33984f4a447103428452218ade487e1269195243b466c2e25189881a1142418c8310efe1e8c8c4825c836f19d434e81b7109a1dfc12e521b881a48660ae868d0a11485e1e3844ea41b03dc0b852078dca12fa8f9c1e123cf1bf41c551d38e661eea8e0c14302e546de3408508a34f1af41c551a18e1a1f0239fc7490e7d1d163a287baa31306bc18651878e261f1a8b1c67309e54586053819aa23f10ec21a840d0a51219e02a805703b121960dd881490c7179422948618bca182242fc3c7097d217607786230551216e0fe91f290a301148b1484f808a462214fc37f053d212e1ca918689e314b4278463d83be18f2424c52d240d19fe33f91a690830de48f3483986e6470241bc39523a520762d091b690230e5c40e480f83e64682403c03f22c10a260fc8288840307cc100438d86e60e3212ec37904b908a60fb8228845707dc115422783ee089a205c39908150efe1cb83be878b0e5c1e2421783ea085a109c1f5042508560fa8214843307d410c425f86f2097a203c399080d0c261ba8308840f07cc103420383e6080a104c1f304110a3e0fc828e851707e4145438986e60e221c3c373070d0e161b9838487570e541d547bf8076447a1d3c395074d0ebe1ca83ae88e70e6c23943c1872e0f021e1c397078511de1cd847688e30e6c23844f58a5a13d238fc7bf0e3d1ef63df87bc8f5b1efc3d6479d8f7e1e723c3c7bf0f0d06ee40881ba8e9f20443a747b19022201a399c8110e651d16408874480271ec400947698f621da2394c7b10e511e4e3d887928e2b203c38a47e9901e1fa2393c80f0e4d1fc640787f080ef20dc03b4835906e20d23c1c8370f051df641b877c8fe721043f947f790821fda417c851109d200642888008f4b21443d2477b90a21dea3aec85d0eb91c6642e87188fff21743ff47f590ba1fd23d1c85d0f451e5e42e8796901b20bc40647af905e1eba3cfc82f0f3d202e41c880a8fcf20e43f347dd90721f72391c8390e451ff642587fc8fcb212c3f2475b90921d6a386c8490e191fae42487ea8da3218c368481990ce1b4240bc85f0da1205643286d090272184368475d90b61b422a2c8150a891d6e40985448eb320642a24757902e15120ddc75b03751d4e3ac81ba8e3f1d740dd471d8eae06ea38cc753037501de38f807680a71c7402940138e32004a38ac71500251c36386801286170dd4185430d86ea0c32279c52d09e5129629784a4894f14bc25344a98a5e12a2202c399080910261cc840888070e642014475873611d2890c499224147fe0fd920ca3db0df48f643b5873a0ed2089c533022547ae1bd91eaa3f707ec8ff51f186fa47c28f2c0a723c947561d191faa38f16848ea40bf817e471a8dac623236946562b79194a3530dd48d4519f872e467a8b3c37d22cd44f6292913c84d3)) (q (ReplayFast.packedGroup 6 0x2bbc625932b055a4e2c24a848f19da33a41668cd926ba08243b387c90756335467a538b991200f42b8932b27130ab4922d245075d4e1e1668cd8a6fb1704416876904054de69be8c8926560ab49bc8cdd085210742158cf719ca30242b79353006a4654039937f8ebe1d9c3b187cd0e4e20a4203809708b617029bcd37d19124cac1568571007a08243b387c926fe0eaa9bac65b09cd4dce039932d8ece1c9c04d51bf8afa0efa66acaef18960f9467093390aa64e1a577d37926e6322401c932b055a1b8c0e58aef19aa33c424d8cdd26ea1d9c39c80fd02ce144460484210a1228a266ad32d19aa4de42a385770ae633d466e8cf7092633a49c393750ece1f246448039237d4e1e1ef83e519c24e16255938180b20f6a996ccd526ea1d84388875f0f9a4de4079932b06fa0e049c08cdd092633a430b9371059e1adc3198cf50cb64cfc67084ab08fe47a427484f7004a0084672932d07b6154411d8ccb270701d42d08408a7034cc466ad37326560ab45778c8900724dd43b3873901fa4de436d86e919da12642468cdd19d210ac2bb86171812059466c86b70cde18ca668c07301352bbe9bc80f3265633540998ced2666337424d849319e233a45779371059d2bbe995813319da2bbc17d82ef26e632241bf937d26ea1d7c3b087890e2233d4668856b0a821654557862f26620fbc66e5379a6e6322401c8aef26560ab41bf93750ece1ce40808cd502660bbc17d8ced16be18bc9bc4cd195de4cac15682c919aa3344177828c96ff0cac1a28b7ea6f34de4644803926ea1d9c3e4933119ba0eb49bfc3ef19e94df6644837d06f64d749928cd91996090411f8cf718121ae49bdc19706d54dd6644803926ea4de6644856b19e94dd6644932b055a081a9b6c19706fa0dec9a1c6b706d52bbe66a934326ea4db24f2c37f07020dec57782f313c94d0e9bc86db0dd219bc644932b055a4dd467a856b04061d84388837b2686337499683ef15794de69ba837b15854dd6995935d19b24dd41668c4aa6eb32249928ccb047e30241208cf726ba336467a856b26560ab401c9373085e33c410387670e721ad49ba8103093610b466e532599124d849ad9324a6eb057c1be837b02d24dd29bbc6170c654dd61b58cd8a6e7036406b8ce919a24dc61be837f26df03bc31182aaa6db0dfc1bd8aa705e627529b5c2f3142d4d4e2cf935319954da61009367a6aa025a9b2c003000a08a43c6828ea6bb3224125823d26b94d8e5d182f3169d4d861be838126954d7e56182ef155d4d7667b8ccb26b70df41c09256a6b306441b2532ba65632229abc07101354d4e1be83810b36167411d808919c94d46181859f16254cae9948cd126560ae415a8c4b19b24d4467a856b021a0644604803522564d4c9aac7230ec54d4e1be838102be0644604809b00da01c40398ccb19ca16cc11d5351a652334499582b519b20ae4625837d06f60d941b381910d6a4c929a7c6170d6618ea9a6c37d06f60d9a9a5c07d04654d262bb83b4a68f00e40809345a2de081a9a1c6db0dd24d06999866ea67f0f942be91dca67b182499dc38106f609e299cc4ab21ad4cde30880dd08e54cd6020932f81ca043a995c37f06f633544f4932b0db61ba467a866f101e1d84388932f19ba4cce2bb933187f60ed2997c37f06f627a432d932d07de0dfc1bd8b0b961627b41778b1aa65b0f7c1fc91dd0afa3382995c6db0dd200c401e8cdd0aee45341fd866ea6530df41bf93278c320a92992ccf7049a3022991c61723a94c2e267930aa6430cfc41c531f86ea19d43ae531d976e2ea422d89aaa63700f438b83a68c4311f4260461d8c42187298cc6750d394c5e01c8200a62b071c2855313814e07a40cf531187e24772987c15d0d1a141a8e9d1d307194c360a186750615496e1a6821d24b54c2e08c8641094d4c263cd87a6a60f15c41d65237867248da982d13f005e0a4c17249f58a2614445ec49eb899e13545e744cb93d628b450d84cb144927ae4f589f517bd4c0e5738acd09ae277297ec16902d6389a5bcc6750ce62de297cc5b90d414bd609584c0a5db190433352eb81da03a40ec52e382a20d5c0cc52df83ca0cfc37b82f507114b4e1be815103b1492e0a88320936b054c2098508911b223498192df25da4c04925852715ce4bf4975897312e22f944da868306b605448f886bb238a186436b8b9f08a61dc41e483c7081e158c5ef91b50c622ce45eb833b08d2436c2ff90d8936b4b7c976930313724c049258be5111a2e1c0a589b5064a4b8c96949b5a5be4bb44469301136a4b8e2f892f908a146361778a2c936b4b7c976930124962b9c98189b925ea268e0f591ea911b4c0c96f92ed2602492c57381c1017a03040618b030bba22344b8897313464b8c97a49a38392149c8c6488d838207240568527111622344da9305134646361ad918d23e14c1610e867b029609743c087a5246a0c344d4832523d54bb696f8be904da4c1405392eca52b08dc2f49294a5d74b7c975930126064c165e5845700d22ee2981d2df17d14c065f489b908b62f2a97fc5f10186114a97ec9b917d211745dc52f5973e2e1c5f2832902964b4a8c6c1c1225e0674054918ca56b048495a52358652087491a52eba5d64bd42f880c308a2114c1d0842308224bec1ad81a102a247c407181fd00b200bc1ad80410341) (q (ReplayFast.packedGroup 6 0xdfc1bd89f9960e2c241948a928223326c649837d06fe0b3c3168b4502220c0c9e38c8c8887110c15682cd0c5a27e25afc04513cb03940854443888632c41be837b13ca32e40cb836493cb126c622804516bd110e24786b7197108666498aef05a60df41bd865b0886086415682af0566326c622819106d2044435b8cb1091e32e210ccc9315de0b4c10c82fb19ee27928a1c789051933de1bf837b06fa2cf49b08aa7043a323210cc65b13f2110c6498aef05a6086252cc37d06f60daa10cc1111962123c65c8193043218dc1668c9b14b20c0c6468cf717e315245b0c5590c6529661be837f06f62cf45a3834514b108661be837f0d6e326c9b0821919192d0e1be837f06f62c1c584832b149504460228cc50dc61b6c0e580e50c2e12140888cb90a1233a46468b430d760b345afc19122852d0e1be837f0c6e0b3464d869506062d1a088c61701ca12140228cc506fa1bb436d837f032604441668c9b0a4218cc2a48cf7197e182464685ff06062d0a4fccc9315de0b4c1be837f188a124c24d8cb11972185c4fc86b719360b3c58386390606152467b8c8c93f30df41bd863726f60b3a221c65b19262d7c6498aef05a6110c658848f27b5110e2b993c7191a0df41bf86170c661ad464d8219860627e203bcc9315de0b4c60180770a7a15b4662844304312d7e9e38c8d15de0b4c1be837f06f60bec4f28b3d043a2a9a221c2b30886311210cd3c7191a0df41bd82190606326c35a836706d60b340af8c4501ae00ec8de421986fa0dfc59f407799262bbc1698c0306fa0dfc1bd8077188a110c10c8b0d16962cfc17d8b5f059a18b464d832d16c1110e1be837b055a0abc9ac8c9a84332bbc169837f13fd01de6498c0301ae00ec15980cf00ee04040a4c7370f8e0eba03bc2b30076035c57782d318062fc40988133025e32d401f814900d60fe4653805100ed0526577804b00b2329c2c18cbf07ca4f7a03bcaef0b060e540fa837107c20eb43e0870f228a1e2438683c304320a240a4843f0886088c03b8752a7bf0eb410b93dd8e361f2a994c21305471504146422586fa0dfc9b88225054632846018cb126520ab4165861905923114155939f0926006401293dd019e02aa9eed3dd0386072c217819ca7bb311464d9361191a33142cf824500760df41bd83af0f961f1439d8829020617141a28b6f86722dba39ac70d0e694f6e2178cb8a7a34dec65c53cd8afe369a9e4c7c1228a0852151c225194215a465f4225a72608949e482a327a231fc9b88de9092600f41be837f0c320aac9e680190042081c3b387c9075a0f7c03553d98b3e17029ebc3af230217029eac61905920a929e8c2a3019e30e29cfc0d5273d08961518da6841b0834112875aa7930dfc8994cf786fa0e0467b42a386fa0dfc151803d27924aec156880f0ece1f249e053c9854600f41be837f27a22ffc30c82a5055a4f229e9c03d279f203c3b387c9279d4f4615193cd007a203c3b387c926e24f4c9e88c2aa7a700f49e4c80f0ec21c44577857f07de4f242c953d189264f3e1f783aca79b0df41bf82ad264d4e463b387c9075d0a8e13d82a3055a4d4a151d3711b2e0e6c60e8aef0afe07d41be837f07024e4415192bb054a0094631860b0ab200e411d880f1a161d7c3ad859f0b4236b42138d90a72330749e6880f040600e46319361058e4e429e6cc1d0ec21c4401f8aef0afe4f242c983df019e0fa46c593cb80b201aa9e4c5f507020dec0678278a78f0df41c085a919ed4f16126912aa78713ac20453c187de0eaa9dfc2ad101d4ef68cd85c0a77715f42ff83e90b254ee660e823f1a154ede3308594a76b04cc0804dd78b3e167468e8ce91bad1fbe21f80090fde454a99ec6ed0db64cf29d9cc0d19d2309a9d8c57d0b254ebe2cf93ad8ace15f41f485ff0b26491c2e053ab8e421f3420353a98fde101a9d3c61723d1262e177898aa74b081c9d1d24307554e865a482f317194e7e1be837f273b1864155539b80e201cc6858ce91b214e663ea8756a72f0bcc8ee539585e60bec5535393a72615ac2b48ca0a727369c2b88cbea723342c11e8d68a71f45ac09c538d8ae61acc319535d807a4d74103538b8ab218d29c3c0150042043a9bcc6b50c754d763b08711267d49ee93d8206a6a70df41bf93271a554cae1648d6899ef01f411d4cf580e2025a678c7110b2533b63b4912a99d30df41c08ce58b66022411d4ce18ff220522a2c5450b293376930859299b316842034cd58e1a1d7c10347d38e261f4a665c56b24c6203a644c4cf1361312e29880b7037526064c082f11305302638a876695df335466e8c89199600d4604842d19ee15bc9a98cd915de1f34412935d0b892bbe66a8cdd1912332c01a8c09085a33dc9a981cb26f21b8c210850919ca000c6788aef1896101c204843f09d6338467483f723aa152c1da4ccb99aa33741be838119da33dc2ba842d083e30246728cf5270e166c2d08235199533d66048cf519124cac1568200a70f01cc66a8cdd0ebe1f34203843f19c24c961fb83b499eb3224992823f199533b666a8cdd19124cac1568ced181210846728cd919ea4d769928241199533d62b78209233645a266cd37919e22bbc6258cd9265533b69a98c890ade4de46788aef18964cac156824d232a1d8c41485c519b31a549c34cd5991200f42b8937919e2) (ReplayFast.packedGroup 6 0x1c143375171874e452e94c85929c0f0fc42b493b6991332244dc4dbd80a208526d1c073278536763d2830a9b17150c23a4d7980e616749bf4c7b849231ea6b9c727230535be18791de8fe31fc43c84d5d8dca18226a0c473001a0f1269cc24d18e133ee340850299ef15ac8954c7b858205948b8820898e3159c9dd8c67a4c244aa62bc073012d314e2738c350e0a1bba627c1530a1530d6273864b09bd30ae18782a8984f01cc2ce84069627167c1238b1282031cec0804c238cae4bd2608c05907b9303601e820896a301cc2ce914b080d2cfe06e82b5051e2cfc1044af196a214f4101875f22ae1e245784b5185164d943c7876504012c5e16592d68223304408882b11829102e8c383ae82232d4460c8b09186a0b342b8803d15de04449d98c0d1856185c2058495185e4ce460a8c2305a6160c0288207042e45243b0440b86fa0dfc5868b17050a102a606c48f01ba102a088cc350dc6072c1ff8509264630ac247811096130b341be837b032a2c225a8cb51007a15c4104875f22ae1e2460693b30f9a45145778c1505a6309c14685430a82182c30882171856002c8ea84e90811309e577800d042e15fc61c4c0d95de0c0c67b8af097ff185c27b91d495e30a2c1448543002208a251bc571047700f410342238df60e245a28666825f01dc112812f044634ac60e8c6300720ae406b823b1b3a2bc451b875f2726081a51bcaef03aa0e041bd91450f120a342a0860b0c22085c6cb804b00a228dc6c54b3f8f121d7a3b6cb3f0ebe081c29e8539051a1db41094b3fa28a1e249944af1844a2aae6958aef0b7f0b4c6a4423b983a0894695823b18c60df41bd849719f6368a11dcc6315de0dfc6a482d31555088e0978077044a2bbc1bf803d0ae216fc6088bff0572035c1118c0d182a0b4c103875f228a1e2414685410c16184410b8c2b00960144611823b185e1264555c13313fd08ee1be838107f212ac1ed91e90aa2009411d42238446305457782d315552bae91485fd8e321eca205caef06fa0dfc1c08b0d162e2bc4575422381ae0ae42b8803d0926126c24c8c2b186a30bc30b8c1515de0b4c103875f228a1e243e6828d0512150c2a08213042e088c025805118460fe425583d708fe10f427484f70816309a2dfc37d06f62cfc2df8c53093633ec69c45bf967e313c2df85fd093631fa2fecb3f189e16fc9b68e008b7f17f46338c7b032e315c15885be98cf2bbc2bf8571007a07541c0837b091e12546388c750c2e315c16982b1040e1d7c8a28217009601446338a37819e0fe425583d704f2485423f45fd8ae200f415c849b0932081c3af91450b7e065c6f98aef0afe35741698217007e012c0288dbd019e0fe403545bf95de15c401e82070ec620a4192837d06fe0dec1b586910d6e1ad46ae8e0705a609042cf85bf154a2a9c51b85fd060a34660f0927e989f4d841be837b189e126c68c8cfb832e4d0a59fd3610ae200f459f8cfb189e0ae49e793611a39349e2b88cd5807a4912578c22315e12fd62b893d2967f2cfc6298aef15560b4c62b4b3f8ae200f4577837d06f62fd469382b901ae2aac1698d650d6a0dac0af81498292040a578c571007a0e540fa820b19a92aae1be837f07022cfc578821d1555349e2b8803d06fa0dec6a086b527120d9a62ed3450205083606e820c989715c401e912a97eb09045a1c571007a1c5c1d74b098d6e0da24fcc571007a0ab417fd391041108363088474825f01dc11289f91a4e35a462e8c19007a15c415c82070ece1f241068d85106e04bc9b08d06825f31741068d85007a15c469382b9040e1d8c41482410b3e171434882cf0b3e090401e85710572081c3b188290eca1e7c3af87cd22ae1da41ca8bf515de07d41b8837f06f618dc32d8b431afe35146b7857f05a601d440e91c722d21d6458482ff04b60c1418384070dee18340f2812f18962052106c03d0ae2349c62e82b9040e1d7c1ca93c71a0e0b3c1068493093635cc6a98d789a671acc143c5730c75083657781f506fa0dfc1c08b0d162e2bac143820c9687126c2128d7893f301dc11281c3039627e46088199056a0b3c5778b4319ef0b4c60a4b51847a092c606935b187d27e603b822513f20b3c67b823d16a133de1128d2b056a0df49b08b471a1532e616982fe96a34d8468549f9859e0df44fc8b5118a60ad458b830319712d461be837b05822c5c58e8329153527e64fc8c53092634cc30b849b1a720b042b8803d040e1d8c3b088290e222d4411e8cf70d221acc6a08d138b3e171267bcaef0c6e18ec32d85731a7a35042bf85ff0b212d469b08cfa93f32bbc1be837f06f60ad45a88cb90926126c67b82d313f133de6898571007a0df41bd8cf71aca092c2ce82090ec620a42e28a95065a2a5a689d3c71a2634646a9c573269d33de6808ce91aa532e69b08c4e96a30ad41be823d168f0c0c54a4b458f7a211a03bc225194201dc64b4b3d8cb616523c9c28f0f261d62597c667108e1ef41c644438df60e32088c4eb165d01de601811100ed0866166836882230864088837d06f6110c622849b27a1110e1be837b03220daa10cc11119262bbc169837d06fe0dec64d9361191a0c0c59e8b4706862a92088c21919262bbc169837d06fe0dec2218c9b19ee0b3c088862d19622d145a8848f065632e40c98a6099ef0abc57782d306fa)))) (q (q (ReplayFast.packedGroup 6 0x33fc2b986b527a533b601a83bb0ad633b43e593c11b6533b601a8ced077536ce2998a270a6e169c20d806d083e00d41dd856b1ae6381401a856b012e36cc9aa8cdd22554d5629b929d88b22b626d9c5371b13116c56c4d63887e0ef26a1d29d0135320e3c4828a97a314cca064bab887e2d4641287cd184d289e6b18bab190636246a18a270b3a01cc9aa83bb0ace02346d98bd126da1a445a88435087e501a9b6cd631756320c6c48d430776159c9aa8a2700e614cc294815f01361ca441691909b6714cc3b387630e4e4fba5e8c3bb1a864d542b393c4944f4d541dd8d430ace32bc9e283bb26da12046e685670dd61b6429a87670ec21f243888041281e36549fe8577266636cc8a68dd30c120f7c25085ff144e163c26a8bd0a81f159c9e0540d8f961f1439493ef9052026c2e2815f27dd4d5601a8caf006a00dc6a183bb26aa32926a1cd43006a33226a1c3bb1a861d7c67b8cc89a8745143c4940d0776074c3738d6705ce33e4899857f042e0b4c6a1540d890237c40e986e7001a359c66482e719f244cc6a182b10c220b4c146537b8ad24f026c4cc831ac62eac9bd940b1b120924664540b832a14cc9f8537b849a32bc1268c83011a0eec9bd8435280f4ff4655537b8ace10fc61387db0e224eea9aad3fd19561fbe1f487ee99072eac6b1842919064d5401a93fea6ab14cc9bd9355193e090c64885a90dc2073435985731a66175c18f826f04694d56a0383bb08524d54299823f04921acc2b98529032a4f0468487c307de16a438885d719b617d4a04c57f0b25501e2148533194a09249bd8d6ca6ab15aca034c839ac62eac21483bb19064ffc9aa94078ad232929ffc03719494d566b18bab19064d543e5872927fd50062d48238a7ff14cc359852902be026c0398caea6ab320c21483bb27823292641cd3308520eec299856b006a1acc294815f032a4ffc3e593c11b2a34bc6b68073056a026c9aa8c82a7ff00d4676c56b19d94fee1ef84dea79f15fc6454d338c320b2c6994bab9ac60eec63793cf175631942b4803707ca0eac3e0870f087e0ef46264bab87320eec9e386eb0db214dc21f83e90852321c30485670b3a17fc6138bab12961f6c3e687df07621c4441287570b1e16f4305865b0d2218ca9e7cc6b279e358c6378c6b00e60eec9ff93fb190d4ffe01b856926520eac3e187110f961ca429b8535278e14cc2ca85930d6614a40af809508b62f0c5df84c71c2231e29fdc3a5011a16dc21a53eb81222b629e7d3fd18c94f1e2bf8c4ca7874ff46354ba78a6614dc1f4843f174d4db62bf8ce6a6cb196c99f4d418a8614fc6a04e118a6a14dc9e14e058afe337a6fcc57f19e5358e6b18daa9bdb16a42eb4dab811a10ca6b1d389011a14d429b84372666358c6d58df51bce4ff46df84a1087e2f0a6e2d3fd1b7d36ae9c485371b5637146f68bbe9b8b02346e28ded887e376e9fe8db49b8b07140e685330a6e2f1c288850f14f62f3435a819e9b5714cc29b84eb1b0612249fe8dbb087e2f1a6c1c4eb27f5358e29a8dcd1ba637542448bcf09424ff46d94cc3806a44aa641c56b006a082261ec4eb0419303630c80e305960aa2237c571181911b69ab929d106d0eee2368df9271237b49e786d90dce0eec70284890cde25421ddc46d1bf20eec6d593891bda10746ed846f27fa3712237c4a1087e11ba4a8cbd70a6a27aa237c5350a6e2f0a236c3bb266636aa1ddd3891bda14cc1dd9365091e320c702846d1b061adc9b6446d998615c401e8d6327fe0aec2378e11049611b2237ccc30ae200f49c48ded0776123c702936519064ffc2178c3d278e11b69d18208877711b4a0083ba88db15c466143bba80e4ffc5d783ad07761f021dec0510b060f0a1ddc535271237b41cd85330a6e2f4c5e78bbf12a211bc23693eb0a6614dc1de83bb0e1a1d6c03684010b36106c6ed54078dce1b6429a93cf1bf227ac3378bd6a7ff14d41ef93ff09be37e2a01c535280550163ee8c26a8070fec26f5401807a330a389c59d0fda1c4c3ee87c70812000c41b51b980b246e29fec5350a6e4ff29ffd32907c637129fec05907ee0f5a9fdc53317a5040608087caa7f30b3431d53f78a6614dc9fac0890b66106a9f9c61905514fc635b8528a7df1a4429453ed803e02aa9f5c3f91b894f3e9e793891bda14cc510846914514ca629a853726514fa61768212a7cf493c34c53e5861e0d9a9f1c5350a6646d29f0c5350a6614dc1ea83d70aa24f7e00f841aa7b70c3c1b253d781c6043a9e9c6190c754f4605b9264a79f14d451253c78a6609341248e1126f6360a9e1c3f925e91ff63fe87c2a36302dc2ef91b0a6cb124c9c48deca68b493c34d5339987a4d9461993c326ca30cc9e39343267230f29a1c48b090230b299cd3430ad24ce441087c9268a0eb29e3cc3d26ca300401d93430ad230cc24c83ad0f861c4499c8c332787198460b53b3899e2cca9b2d36518794e4641087c90755120629a853309014e2630b91ee89030394240537f8cb613828dac3a323694dee35c936d832a14a29b2d343268a15a41d587c30e224ce49a7c65b23ed4d1601e8c06a68714d429b83df07ca4bd461253398ad214d429b933f184a302c2bf859526530f7c97ac05907ad49fe346815d0641494637b867324a149162ce856d27ad183e3078675051d46f61ac91f0a307) (ReplayFast.packedGroup 6 0x37d266dc59b0b3a4f846734205840a338a667ccdd040d119635a85d6840b322c9c493fd19be3844677924504fe12645ac83df0ad200ec1d687c30fca49ec2a8854719d6036410280c7019e302c63d8cdb199e33e42ff8464999f031c35a85d70bea1192102d24504fe33ac06c895127fa337c7088cef09322d641ef856900760eb43e187110f8a20a43e587690e761f0402c927b0aae15542a885472766302c63d8cdb040a4fdc673919319f21ad42eb85f50b1e198466b4205840a333a9d9c27f01b21f3401d856927c2339c9d98ccf0b4201d420484eb19e610bc67c824123214ece01f81d3039a01f40178239259e03c40af830f02060b0466d524596b20f7c9fe8cdf1c2233bc93d855101e6120404a847519d6302c6458cf909164f8401e85ff19ce4914120824b199e336c9d2c07d2747033c9bcc19125454d5606c848d27694ce624983aea4f746e4671519d832204328a4d13319a5381637586d90c1137e63e28d83905216f2694c193021925462bf8d2919de360c04a8c0b229233ac4a88489091637e42158e0492a315fc66b8d2919de198437386d90cde25445115185807a0fc493d51499b06120413f4d839a5215fc6778cd702661b9c36c866f0cc228b2694c57f0afa38446714c87890233aa62ac03d24f511d613f80950776120423a8cb3180e109c216842f195e329465e8569091e0e9c3e087eb187a315464a4c6b80fa08da62ac27f2266074c37382e698a315cc9bc4c4d812a4d5461b4b598a6a14dc97a478b808a1b840e680e3181a00bc03e919d064111d63c5847504fe02543b98045055a0434087819101c61e3e3c782b1057634a23c7cd47056a34923c5c47504fe0254024842d055a305c08782b101c6304a23ac27f090215cc04a83bb0f162d6423a9355184230b461b8049083e453461484eb174e10fc3c78c2488eb196c2408427085a10bc6ca8d9b1b4a13ac5d384271b2a13ac702856b087e363c2ca881b10461f343f58769040e000c00284090a86384423a84891b412e9e2998537178d2d661dd803d0ad64e923c5c3bb0ad61e2c55cc03d27491e2e13f84810ae602541dd8ab90f160124214841f085a30dc8a68c29185a1e3e1fa8c330912360a3c5c56b0902074c3738e051b36337c1738d4d226634bc30880dd05a60a343c5878f22921d9410b8001040d2cf69d989f0957309fc2408095167a1dcc55c8d9a967b09fc2408573012a074c37385330a6e10a420f842d186e2c5c6148c0b184a30b421f8c1305ca13ac60b82d316b12ae61dd8427085a36546c7842f1b4a13ac5d391f707f91dce99c8c2084ff02541dd8c01189215ac13f8c87157210b4632803d07561f2c3b48b3d0ee6081a59ec3bb278e312404a8c0104fe321c55c856b085a319401e83ab0f861c4459e4773884e31bc2168c650ad62ae401e83ab0f821fac2178c7d189a185c30c8c730ee63152626c2ad0ae618e255ccc6b085a319213fcc49012a30041dd8ab904fe3134632842118de31449df87ef278531462ff856b278e3372626cab90ad600f49d193be957331ac9e0857718c909fe9e783bb189215ac0f993c7012a300455c85490aee31941ca803d07561f043e591450eb61da48c28c5119ee092c6308c4d040e01f411c823704ae0c3c62a827f042546162b59184a7c314cc29b807f08354f3e2ce859f18de4fdc62853c187be31ac63291dd808e453255ccab90b6e312404a8c0107761bac36c853323ba31942158c7d084231bc2758609272f17fc5f151dd83e615ac9e3839b007a0eac3e0875b0c161f0c38891dd0cb618e2684cd09074d4e4640d858ea6db303c9fb8c28a6ab4ce42148c20a65306441b7531185ea47d609c917d8e8a0e22522cddf09d637c2513c2750bad1dce275848f041902565138a450ee6107c62493ff0a6614dc2d3841b00da107c1dd8ca526f61f2c3e187290e2245f404a815f0a6614dc2d3841b23af009400b810aa2fb0fbc2b481d30dce14dc8be8c8b05ce326422d857f16b64e5c50f517da79e164a5e8c24302d6026a3b9c773148a312255cd38918e51dce55c8a45144e0eec37586d917a212043b991f50c1245e62ff8bd48ee70eec9fb8c9117a232f43b9940319491dce2cf824700e2159c1ca8037090232cc24791d70ee61f043e587c506021fac3948829181a026c2e28c950a260832690c51317a52f469fb8c91083a329401b85672782167c1238071006e2f42684d29923b933b61f8939126212ae66648a45944e0eec6768a451572321c6908d09090237c2690c57f19f1342629985370ad64fdc67f8d210e1e342401a912b0ece1d8439387c90e2233d41d585931b624ff46e4845b077e2f1c6d9c469177d34869fb8cff006a15ac8be4d0987be4f841f48dc898d74ca41f28c6a9573289c6768a450776167c9fb8cff0ad645e401a856b27dd291651393f719da33fc1dd86eb0dc21b640e68c511a424d546d983211a1218242ff8a4515720ce419885c3233646526d9d3f7006a33fc69083bb2816346c6d9856b0dd61b6430485ff26da170c9f7c82d0ed24f129b6c5330a262f8a6d9c0350ad614cc29b8db2a6ab00d42b585330a6e057c6d9d12b0ece1d8c3938829013601b420d859b22f133fe126823f1a4133b601a83bb0ad6289c9fb841f19da08fc1248d0f27821f2c3b48d090ad634149df82070562)) (q (ReplayFast.packedGroup 6 0xbc404e46698cd2273c4ed80fb137952a68a084bea94f13544ee54a58c2e18e2a51c0c503b152862908508a8fb12fca3e84b8a93f020411b549da3d2142aa4dc50b038e1302a4cc69b292f1d440b8524182324902a4ac6750611524ea4982fb05ee273aa49c9d505f22a5aa48c3451485523e29386baa91b03dc0ba548b82a6148c28445258a4a489a9c7d38f0ccd52261878234a90f009401080c4953704842534669953619a451a4a9b81ea03dc54d548595ce0bcc5564a4b949603dc586548380b2113aa40c3e11f5951fe5db84d717d12db617d82ef16d951f60928484a2933c8c79583e51e79053e012814f229151ee14891bca8f3071c1725477822e4f0a8e0c335238151d6284850302ae47a2450c745114112a632084a8a8e715f46655471a2b204b2a37c457172151b61e385f28e3b1c7409c517d83ca03d419e917d027551ae07581d8a2db190c08b916ca8d30bd41778a92a8cf05740aa8484a2d704f48b58666a8cb00f401a8e9a825704ac1735463907e198aa30c02100d5517e828903b07ca4102a2ec35b0d751c5e01e87169b7b160c6de53dda7ba2b9a83acf3d057241d2188c0eb0621516e40087b4a8b34bac24247178e2e503a962c0351ae633d204cc0351ae602620bbc14525524b1209ac0f5026905d60ba81a502ed04fe01c912a827704fc0d3813aa8af06b40b854558a1614a2a29c155140951460cb836ea89f513459c8b1105e627caa26d44d05f20bb4501544d96da0bac5184ba394260be45d14c2b859230aa920c1e52481501ea038fc6a86b01eca1a544b832e10c2a24c04300d5511e02b84c0a88b0d4c9675443a87e2fa2a20c15d064550fe51584d517a950f60cb80aaa877017425883da86230c4415454398de6199a9f6c01527d950de1878ce2a7bb133c56f4cd7a7ba335aa1ac17f01551f563b787d5233d509e00b9426a8672b4417d8abca8630bc44e8542f8e1e0f12a16c31504710ee61dc84a8947f0094055466981f228fa04ec6430cd1026604e8003013150ae0a8831ea85320fc4194abba8520cfc1938abaa8532acc1998ac4a84f007c035542581ce0a9aa11c05907b1508606b828ea83f03ac153541da2960eaaa0dd3dd07555066042823699db15a4676537d8ade4df259fc611167d0a7e2af829e909715b44254111844a044228ec48f0a3934e601a8d3897a301c45e8533980764ce28c2c569230931ee01a8c7aa6bb15a49ae52f98dea4be291cc68d247133ce9028cf285ff15c417f5417819e4b3a9e2c035278924f601c893c88cb15cc2324cd78ad2335a703c57f1c0d505601b83aea777159c9dd54138ada45a28c8c56723214d46122935089e31444278540f8ae2503a113c247044d049e09382e68c43193c310530d86724c324dac523136950461ae89a2a453078491452238a42488a924c523249120760fb881ca27b14cc89e540f807a0eaaa06c3e907de3e8aa03c3f307d23ecaa01c1fd03f64ffe1b3836f02a20c8a9f7c57109360bfa113c0710b3e089a9e7c411017a113a9e3c0410aee0fdc8a6423b8ad208ea95cc657257132e61588cb8a787190c16e531da69e4c729e0c1530a0d4efe4d98459178d4d963429364a76b01741eb537f838e06fc0cd536582a611e42918506a69f4d3c22c845d17914d3e4d68457136d48462d5841aa3f3148c24251938b0a0f6202dc05b03b146365c8845917154526087819a842b15fc10a4f3795de357c68e8d3d047a0c0c1698af08223044460e4d8b8c3a0aa26a0c53701720762450c1e50271227e44f88a10ac514762758c3d0a3a202c3f64bdf8a5e2f7a67cc4690a223cda679ca2d09922f7a162c27d058933be2f4856299d71b7c3b84ce78c3218ca17fc03d05fd338e03e823899bf07ac1c94cdb85e2463266bc3e524212f162ff843f09422f1262ec03918b9334e0c891fc990f0b348ce4c0b861e30325a8c5730b52119249ec2bf040d1e2e2b991d10d6a15642eb4205840a0e5c4a881d30dce1e2c04a827f1816322c24081f30ad633ac5a882e72266334c308893d19be0f946738475040e33e43af8cdb0eb52d460e986e719ae0b9c15891488f172d44102893d19be0f946738569075a1f0c388878b19de4d948fb4bad89d6362c6d1493d8f164ccc677478b99c61e2c9a48cde8f17338c10283eb12a215a46738bad012a09fc6058c8b03e6321c1cb85350942122c49e893f075a1f0438787eb1a820f143ad804b0c22334c165878a975b338c10283eb0a6a2d449c48ceb09422eb2673c03d1915338e6718205076e130c1fe4ce399c6302c6798ce7040a14dc2168cf91c0a17fc21f8bc899c733cc6738205012a2d446714cf3840a130c1db8cf3083a0ff2679c205076e130c8c98c0b19e602528c9c42107f933ce10284c3076e2d441fe80f319e607140e684211816066c0b38a7c99c714dc21f8bbe96a32d446719193057e35349c484931aad464e9c48ce30ad6081429a91f90932124c8c98de4a3f34e2467180390ad62d441028d9b091a3684103934f0ec21c442b5895107d216528c9d37f26b9338e9d98b51092632925a8c577040a4cc41da8ce3085210ac20e91f916a212349c4919296a315ac6e98c3316a237fa8c9c56b185a37346f88b51887e2d448c951f9a3f24ece9c48cb2a4f71f543b34ce3a712338c922c49709223792671cde7091a) (q (ReplayFast.packedGroup 6 0x3a747308e971d5638fc1f48716a8a7017c03280cd04da09d4a6280d3132e07f403486e5086a022c1da81c728a6152c173946aaac33cfc7568fc9209600cc9b4555f811210d4aaec6310769556e2ff8e42aab308fc8285233848248caaa9c56f0ace3f1a8d6c5852aa646b2aabcfaf207608f48615555847a43824cbc1fd132d260e31695508c47188c4c15553888a10d29b4c071047e4da2aa8c06909cd553e2b78206aa9b43b41de9002aa9715c496255498d6e0b3aaa3c43f1f751c5e120871696e32dc45375545a03209047c155298656248aa7ad52929e9550e9af89d4aa831e8c91a4b7196e20cd4560553f82863462a18d35f28622782a9ed0c721be43847468d391f3554ee85b824d1f1d53261f783e92115298617994c8938327045305539a46a2c02a9bc5ff2a4b3a441268f9eaa173a4c81a823f1f4153862b792c493830bec4e04cdb99b6549417d8a00a8b31bb43759458a86750cc4eb546f8ad64b12268d4e1143628842688a2ca8531bf41c64a5f8ae21c5a48bc1e5026d225e5b382ef14550296071810a813b09b413a94c5112e09c42d186e5013a538c17394bb046a06fc0e780a500ca01a4a859537082222a65ce946f17150276034862d112e09c45cf8275112e09c42db85d9115228445a682f3013922a64548a10813b2e745a68b8b0df2163404e48a989ae2e2a04ec09d2852180a44bca5f06c609d413682710b46031c37294c5014e479429385d5262644c40d0823502a60b9c03492790c5a4c8c1da84e7097a132ca968897122e22a244bc2fb05e2225aa9bc2e729fa071c0455535906a180aa98d53114d20ca45214a5f80d2297aa55c57f1995297e52f85d504da09d4a6294aaaa671034227553186820cac55b54ab8c5218b44b88cef28d9297e0348a5e965f1bec32d864319b62cba902c9eb240a288252fc6fb2a521b9452f838d07160beca9989c729c652aa52fc65b04ea1bec2db85d90f7220d4a98865b04ea175413694c50b46031c3728a5f29c652ec11a812b09ca0b9c0e381cf024602941718a05052a022c677841f2a5a0beca89d513145554b6857901f1cfa423c7c585692589029604f80a5227d4b1611f92c494bf09d4a9987b7107e09b42d1952d14be0d049ba9083215e0d6411a901f2a6a16345c2821d160154d657c821d16e954ce17d82f11401530e8f694c323e154c6a1f94e10c06163450d552f96ea2ecc91a8af8a9570d0419589d2894b19042524a5f8df6297c53b94ab150954b637d8aad159a52ac572552b8b1a180aa94c1e503c2271a5c4cb89065a0d145344b8997120cac54455278cea050ca4bd4970d39298653082ef139151aea3582aaaa170194a85552599b62da2a36cbe91796115c5dc541f8b0a51b282bc321283e0c723d6cf051f160ae482b47998f324f0a3cec3750c860bb413e88190f3a1eb4a91d3c32a4306b4185520d80a2085a6cec51524191e666ce8798a9bb537492c5201a402158aa8ac6fb2a293cd62348f34aa3f0fbc2b48716a5db2d149764a5d9df6414c15c8f809353042c1674997a8d600ba4c3ca5d141d260e077848492ff25fc4c389a905f2260a4c3c2f505ee261a4bfcb39132e0bec4bf499f852251e418f499b807e01aa4c0c99f13020bec179899a933f26a44c382ef133d46368c689a6a9c3538426b84d5175d54762678afe869f1a541a74a5d85f22c6a525ca5d1495526e36f86e52935546e9308202aa330f949d849c193860bc44e055179d8e00d471355158de62e8249bd097215e0f948474917926e0bbc48b55139436115c50f550ba27e1bb437586e505ca542c0ec546b8dda1bac073946aa8a70564a29551189ce45d2a87c4d71281543601e80391e45542e0fe80eb1409542637d8388a98b0e7ca62550794de2dc419c8ba0aa0b2fa451584cf17b9540e30c82a6a98b0e84a6295018172113aa7fc6fb17394d8e50182f114252db65b69362a9fb049c9825075a0ea3f1aa7dc9e922e953e695c84ca97472e8c59054f794360bec5dc429f824e0a7aa54d4ad295153d650881dd14dd53ce17d82f713d9534617b8b56a4fb078419e94d124fa05b2a62c555298953c603d807903b153be02380aaa9db16b411b54eb84fa4ad2a74c08503b1539e0158561090953964e380fb13e1538e1489479237953865eb84d31771537e0fd81fd125a510448e545785f6515aa65c2fb2995533ea67873ca9bb44e498c54cb89aa532aa6dc673170553662d68234a8af0d0407b851128ad297607a80f914b952ce26a94b2a477077491d54d787f610c2608cc1107f953561758aa6a9a7008c1ec54d183c20cf41c454cf828a1c62a66c5530ab217caa2bc1dd28ae0e22a65c0f703ca0d1428a883928af1edc3dd87410e9e515aa64c1170c864e3aa63c2f516712a56a638a3506562a52a63c33d064e28e2a0cc31d28320c7aa61c159046d0a7636f86e5053a530c17254998a2a5262a53cae7294e2b72a62c55b0be547260a183312391530e0e38322a9830f1c25c54bf8b46175aa5ec15106ae0a4418f54bb83fa0b8aa5cc5ad18d5515ea2b81389003200440b4cef8bda33ba79ccf3909163ca2a5bc6ed0dd6456408551f585de47d2a5ac34b147552ce07c938ea9571634a5554b1808a042aa57cabd05de2aa2a56c3a3073e12e29afd39526bd2b5607b8ad491cf23944738562a957) (ReplayFast.packedGroup 6 0x185c37294ad0bd217b40b885629bbb15dc6ee8cad1b26367c6d483f30bfe57d2656cdf72092100c6ec8cad262b17fcade4df787de0fb46fb50498f9a1f043ed87e52bc2503c6604ddd8ae615dc2b28ddd1b5e37f470783ef093212543ec8c851c122d7c6204d418dca4c54b1141718dbe05c40e3840d2092113a0b8c01b0bca1bb436f86e5097e12f442f8445229a25044b6845d110a05c46a084fb019e10ca0b8d249118607f40fd81bd24460c8c45189751242134c0b855a38dae1b54ad1562d8aa6155c1e89626ac57055c0175629869a2b626dcc3b51b71589e677844d08a6105c0e795c30ac536e6b138d9f07c236e2b13c3e707da3632675c1c7039e33ac28553158dbe111498a84bcac4b0724223850aac4712ec25c81cf0dca114ab10c3c90bda114ab0fc40f0ac55876226844f0dca586e0e784c0ac332504442845d12d94a86226844f0dbe4a82955c5030a0a1b7c95541718a2a03dc0b8523d9af2465239fc15d247905c60d881ab036a0ce439f817088f3254c4aa8bd92c221a0467784790a42140ab0bc271173558562978bceac270d7c1c95611889a1dc425583d103921a14285549ba9361132342c6850d12158ab07c5e50ee1370e6e183e11b51583605c8452ac1701248a656098dca1114260560785e645fc5b25605803600ac08556038a5a14bc5ed560180b2266a3f3c7e708bd57fe1f491beabfb169c2b155fb8fce1f423ecc0372baa1f641d555f98c0a1bba9c2c3f92709578e298852d2bc557de156810cabeb14c420195f388be1f943ed55f18a6214bc5e18bdf2bdf1794af6c7050c1157ae067899b2bd3008408553918e1e4e42af3c3f9258157962ff8da8a43b167c90e55e380ea1012af0c5310bfe117aaefc4ab08fd5756298852d2ba957762968bd2abb701fc01755d980fa00baaebc07900fe1dc2201c5310a5a167420151bf8a6214bc8df55d580e610128c3c03b09260ea48c3852d0a5e036423855d381ca00ba900c39d07624802ae8c2fb271d56ee298940f2b761182adec5312b79573e308828cab9b123c17f4c838b3a1022578c2d304022bc43af85431905572e22d8b2cab9353646728770ab8f18943158ceeab8b0dfc32686ee9d3b3a5c74e83e51d55570e32984bea5930c5c96455c18c3a0a9230dc61f0c361bbaadfc64f0dde187c26055bda81e56ec22f5139a2720c3292cc6f30cea496489c869aab771f9c3e255b98c2a184c37752ed83ce1bec976838cab6f077c1a6809102e556d63418322ab6719cc2878696ab63079cad7c343071556b60828107241556ae0f383290715356e18f80f10d1a1a1c23f4d599ab635640ec46478c92191c2b155a98b52338aad3c7072b3d173e31285ceab4b192cad1c3c710be073c22944a98232133c25455a1a5f609e2acfc35d19bd567635f838cab370f1c97f5599896a01741ed55978c9612faacac3451a31564e1ab924aa2fb0bd48be558d8aa21564ac65591897e52a40509130ab1f041c05481a0ab1b121401083d8ab17169c20d55898b0e1bbaac3c437086656162ba914ca4bb4974172558383ce0e2aac0d345071545be01c820722de03f2916c1e7245a03225b0c57316c2175aa69c61708fd2e3e2ab94d296572cac54c8abd067e2b4a595cb8f16360d0c5954b8f86760d245c7557f8a8e15442eb5521848a3e7a979c1df069a02440bb47998b4a175a0d3c1a7034a1e6216ec7b70f661e6c3d1952105b906a6194821d0dfa1774abf825d035206bc979557f8f021dfc3d287b3061a06948f34205840a0eea604cc09040155de053884e88d70e6c20387e10fbe004c2358756aa0f0e7cabb4b899712541aabecbe317d6144c542557b97762e2c1a28a76a993532484983e1213550ce2b8943296bf064c5af54ff8df253fa095c64d025551de1799476a78b15bc9e245258d02149296cc657025518860928620936b1a244da479386b64b620fcc1f90f25511e02c9446aaf31ad416753dda7ba2772abbc5850ac555d61268f5aaab755742ff955aa6d300d49b449eb99e62f5c4f58a20aa1755cca854e5b9cb609341238f5e9cb7396c1208e38aae755d4ab9555baab6091c1268f68aab7556c1208e64aab33f3caac8eb2aaeb093c122824b1c6155ceaa48e3704823962aa4c24d2a9155c686f83ef217955be85e8ab91f3555b602c9192aad73e7c748823f206555a68ef8432aacf0f841f790c8aacb15d41da5563827a1d163a28384aac316142229422aa7f145c405c80b0f892ae62b88ab8a98b531411e82491cb548ce919953e95b72b6caae555f8482408a56dcf5b048e38d24edcac713b6133456d555d9f223a0c11f9024aa93091c1278f5ca46748cc7b282471c7d54fe8258ead047e3f22a98c3031ef92dc6a988b70aa5b18b42734cd980ea336251cc303147153167af82431c7152de7468f9b047e40baa35c1ed06be47aa921c46f2486503aa29c49318b950ce2b685691f9d501e2b5856f0ae244028d6c03d1995412625a850a8e273fbc1208fd2841b1c4c106503d8fb2101a4cbcbb10992286a4c1c6310c52480a38bc32b2a7d027603480cf013a1c5caae843a8e2f09b413a94c501a603341388069013a260c31684d100ca017c06782ad018e149ca5b9549132e557cab09453083a46b4a968717280e3d948248d392079501eaa98247258a501ca194717aaa6))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c30b83c707a212ac4a98baf12ba4ab434486851a5a15cc218495d8bd234b46ee460b82e2585223bc3c72c4505c64ae865b02e214b42978bdb1b2611dc3058a810fb218cc2bb8573081a10c23ecc6150c2e4f02305c52f17c214ac28a8bfb0c161794adc8d4f0c65182e297852d17b61b240d881ab17ba2f84206921b25562e0430b83390c66370c2bb8daa88ef05c42978d9317c214b45ed895d0cb61b3436481ab0d8614346cc85b7271a1a5c30586150c2e214c426883f0f463764540840d085210bc285873f03922e0490a8339246e549c9868bdd08ee126424986631b96162c2c687d89bb31854296852f24922f6a6ccc1710a5e364c5f0852d17b61b240d881ab1b3215dc4308bdd1ba314342068523086a2a040468dc3064a0ce45c08c5982ba1cfc2418c589b874aa48ec4d998a1a257432d8d9302e214bc5f0852d17b618cc30b840d2312148c39f8aff15022e0419c9259043a2b7a6c9c52d0a5e05c45ed85210a5a14bc5ed8d878d021034a3a86172555352e0ae8c598d1a0c7a4aec1710a5e25745124bdf90b21ef41c5495d82e22f7c296852f17b6352c540895d166603e46c38be1227a49cc62c4d878a5e05c45ef895d1666361c1a48ade9b0f1a44297817117be257459980f91a962a042968bdb1b0e18ec30a92489b0f14bc2bb85732be22f746c98daf190a361c93981951bde123c7044d938a5e16e456f495d8a5e352c540895d12be14b45ed86c9036206ac361862f0c5a189cad38be119de2e646c98d99234a2e046e1884d10b21e8c3de830b107209ec17782e316c5370e4ae895f0d361a6428685b7081a49242268431086e1a1402383c92299366636e92489b2714bc5f0834315bd352e29786c9036206ac3618d4b166618b45f08863069a2b7a6a5c52f01ee057c36481b103561b0c156810d18b22f841a5c34b10c53166297895d12be14b45ed852b0d02571cae28b6305d631621e9c34510c505c60b881cf03aa02e41e98d4b0a5a14ac4b3896513662f94325885f176611745f185e52b721bbc30485730b4a158c1e88d0d083e113242fc64b09b6217a6a5c3d30a5a352c26a8a289a9714b41e98d4b17660f1c366852d035606d43618a291b022d9417994b3271e2cd407b8b2f176a2a0a6c0cc230c4645fa6b0c96512ce15dc1fe84c3145245ac17982f916ca2cd432b80672609352e29683d302e202e44d9845d17c617946a58d4f8ae618226a5c1d50a5614b405c89b308ba2f8c2f295b90cb64a343194b45871a2d143324cad8dba12ccb124bf39b5e383c66387ed87de2ae2225c5770bfe32b46d443d387a6103422683c702e2072491181d50a5656e422584d10c66139c2bb85731b3e32b46fe444b87a6103422683d1078e0e7c0b881c92446075429595b9018202e40e786c9036206ac361864b234a1bbc3448d2d089612f427c899b0865112e1e8839f078e34b420684ab2556148c5f985630ae6266c21a43d382e2073c0e486c9036206ac36186e50dbe17b42f4844b097e13041d1861707a6136c6968d0d1282286c92492230ac629dc5dd862f10c60d2c59443d38dca05c40e7844b098211ec30b83a308924a8406080bd03924e349118d370c6600bc2bb803f086905c63f6913b0fda1b7c0b8953309561114285815702b61cfc9558c4f0bca0f4c36481b103561b0c2908bf32666352a5f9c9751146230c5f989209a970e7c017803f086a15cca5f4d41912e2e7269fc39304f134de2a785610c65218e28a886297e7145419c8863a54a36723f6c7ed10c61dc422783c717e534b62bb914d0036158a5f9c39f0bca17a4296896517662f8ca83845d0aee15cc4d984350862029c5718a830a5218c4ae386b7166a2f941a3858d1b01218e0b884c30d9a14b40d581b50d862fcc26d886317ca28a4311960722d52fce3f68d1702e214b4afa8bf3095634345d94d1f85920e4a68bc5ed07a2114a686cdc307de0fa46c64bf382e21fb427383a10a5a28a44b28bb317e6114c1e895f5209218245f1845d1366103c2b1862f166a30c417a9616986335841f78d4a97e72ecc4b283a10bda111467795f5184618bca648b6505d62cd23f6c1710d9a14b429581ab036a1b0c30c86170fda218c5d984e70c4e2cd48bf8a2916ca0bac5f98d612b720fa42228d4e90c7130c26d83c714522f944318c2317c62d94179938f0cce52cc07b8847166a2a0c3de9429176b567c5cd47ed82e214b42288771089e17941e38bb30a5a1fb45f144038c2e186430584028fdb185c30c85590c16100c2ff83ef0fda4ccc6968bb508ef14b42978d931b32307c06e8477229e57525dac52d0a5e31ac2168d931b32343406e8477229e578a3f6d3331b5d100e296852f1bb234fc6f580dd08ee1fb43ee84032bc657547078d1f25de30ea0b8c52d0a5e05c46a085e90be22ed430586190c2e588c1e38445176628a42698dd11bc634dc06e84770fda1f74af195d51a2e31ac6184bb58dca52b42f4947d078e11145da8577229a006ca834bb58bca14b4afe8cef0ae657846ee8cad2bca2ed26a0c1710a5a14ac3b884531a820f1c1e895f5176637766fb8ddd1b3d57f62968964abeb0e842bb914d0036587aaf0cdaf1bfa12642458c8523aa37ba824c3a10ae657f20b8c171227537761f98da89a8356e430b861303a212f20b8cd4102e210346ee41719a82) (ReplayFast.packedGroup 6 0x2f7c34c43898fb21ad49fc41b98b6e066c0d0937f03d60c9435a8a1f17222f3434c884d10b21e8c3de830b071209ec17782e516b502fe0b7853102e21b240d881ab037202340538ad9135a02fc2db8431077e090412583c116f60c343d584038e6603221e0c52f0a622f0c4a48947014202a48a0852d178e26d43ec852b0d1a4c3c23d8bbf0782100c1ad844b86ae18ea201cd7b1ad6126c62f43bf8a5e14c45e189470a5a2f1c4a489b5014202a48a0852b077e1a34987847b177e0f0465d8ca30936311a1e0c37d01520284abb81912416527c92543bf8a622b640af852d23be32ec6518c8f048a32740c88c47093600ec28c880b106d02fe0b783bf0a622b6405480a10a5a2f1c4da81531292251c2978bc3198e109c9138505243211ec5bd8239005e323c05f821d15f50efe046816f0a6214b45e387d902a605c44a489470a5e2f0c0d581b9136a0284054856315b20efc2138525244e141490c847b16f608e4319863b005e569c05f8b9125b62bea1dfc16f1b5e0efc1f78e0e877f15e4297853117862ea4a0783cd0f82371c38783be82e314c40b78949128e14bc5e1852d178e15dc2b9817107be100c225843b082a0f047078e091b5e331cadd940f018e1f043e3870f101a57fc6e383cf259e057c0548519005e123c23d8dee8783100c0b785310a5a2f1c2b985770896105421d817107be0f042ff8e03198236a4add940f018e1f1c406852d0a62146c56c92a30b72320424d85168a37057c28d85b915b10f06201816f0a6214b45e385730aee112c20a843b02e20f7c4a489470a5e2f0c5e4845f0fc61c3c30580a90d2e4f0423d802f00960f3c1e08d8d2b7a32a234bc6d30dbe353a305c5730aee11e6a0b843a889705bc298852d178e1b240d586c30a1a148c2908a7b08962f345c883452b01112e0b785310a5a2f1c22585211799112e0b785310ae615dc0b883df080610942258a7b08f22f242968bc709ee143456c86c9036206ac361834d0b72525c6f791871b5d11e613b93eb1359112e6208c3b180a4c5460f44038ae615dc0b785310a5a2f1c36481b103561b0c21884350a461434290808d14f62f34b1483d3a5521a6a0b8c5770a8e05bc2988ba9284634320b7c1b10d8605c4369860b08f20f4cad184030aee15cc4ae816f0e021c245c5844b255e1434924843514ee55ec0468d1888971034305416f8c16103423c840312ba05c41e995a3176e15cc2bb860b0dae1b4c36481b103561b0c95787710a1a1ab45d7844b01722eec92484351bfa1a5c6d78843011a215c24c874f02dd100e23c817107a6568c30584030dae1b4c958840d24921ab43b886330c761b3c0e480b90e0e211c41a8beb177611744dd4847975e2f5422e89ae906b11e40b883d32b46210c36986c9036206ac361883501e60b2c1669499063e2e2241ac47902e20f4cad18843106a1a22421ca77107b2a1422e8988906b11e40b883d32b461b240d881ab0d86218c07b957b18ee0fcc6404689943628ac22e898487a7182c20181710da61b240d881ab0d8614bc34492b124921ab4540863317c22f3c3838b9907a62892367c7050e0218ca344c52f02e215cc2bb86c3035606c4364860b0da64ac420692490a1a1ab421a8a8117c202346e88bdd0e1256545cc44798c1605c436b86d30cda103422684790956138220bc4e709c20f1c20b460b8a5a14bc5ed860b106a2d948bf862322e5182e0b8860b0d121b3c9ba48358a5a05c430586890cb6100c17882ed17361c0c5f38633106a15dc2b98bf28d9f14b42978bdb0dae1b541e384171452188cb0346898c16196c20181710dae1b3429681ab036a1b0c2978bdb0d122ecc1e395a308a6130c05e80c10cce358442386330f7a0e343818b9a8d13182c0b8852d0d9e20f45f387030e022e6c3448be2907b1b3c3058c4f108e1ef441d879702e21b4c29681ab036a20d45cd8b452a1120d60b8852d0e122f8c2dc8ae28d9f182c6278843106a05c436786c90a5a06ac0da86c3107a54ac5f1483d8e021c245f3883d1735313e36686c30cce0fcc332483d8da620ec41e88470f2e20bc3de8699168b4c841928345065a2cd45418b83225252f413d93c316c91a2636681ab0d8617fc5a2460b82e2580c20186d70a5a259c4b28be50cda1c14ad28be31766257422e89b30172345cb0f87708807182c30b85610abe152c0b886db0dae1b54296852f17b6105c1e38bb3080612f40e381bf039e04945148771082214b42958bd309a6378c99292971b3e124c63b44038c1614b40b886d50dae185c2978bdb0806105a305c61702e21b5c369840d08f31134b128770880719b42014417ac36114a201c3c709cd05c636481ab02e2182c344850d082e152c30a86170c2632b4228961d078e5774627873f19d6589425e877108f217945d78a7d16fa2f5419c845d080626bc2ff925304e22e4a656c1710a5a10345e94bfb81ea2cc220bc60b02e22fec656841712a634b4677840d2c2134b60b8868917f615cc4308bd5081a15cc2bb850d0d9206c40d585230a4210d453e8bd9011a370c1a68adc882f182c0b884170aee25749428bae882f182c5fd8cad02e214ac4a98416995b0e8c1d0839f2935105e677962d2c4e1a142b184170ee2075465686ee97f705c4aee468982e214b43448bd292bb15dc6ee46898c1605c420692ab2542)) (q (ReplayFast.packedGroup 6 0x1b2457741618ebe1e24650803527360dec1bf86cf154e234c1c08a8d0d9a34ac15685f715de07d45fb8371051a1c3429e85410cf2183405a804f1a92369c2c88d0b060605846b482cd18c51646650803506fa477c9ad8d911af236b20b0c7610e221d943cf830504b6058465c859102621bf443241618df64e5440c916f02c21c7a367caab0d9b1b341658c628d9b0dfc1be936f1b2e328411282ad06f603649c98d490d9a4d7c8b7816526551b361bf82ad0d9a0dec55385f7059218b46b4832d15611b361bf837d26de365c1cd8ca115de089401a939b01b207d41c0837b04021d7c386820b151e352417789cc8bef17dc1be85bf06f62acc6a482ef13a516fe57786c3044a16fc69545f786fa0dfc55286c3044a04bc2fb8d2a8d873284046824d27724d6c6d645f786fe0df455285f71ad20b3436146c9a79a085a361c37f06fa32845838697856235222fbcca1049608f46d6935b1a1515ee30688648a6300cc0b2809a89e715bc9de93c488970e0ca184405819e266a1e0c3c11e7e43f4249911287833ce424c848d21ed0ebe0f281e713090b0e2bf82d30b2a206c8a28789042e003414641b1836232f20dac1f700e21c320d8c2c31b4a37140d882c31b4a10846ea81b50a6e10fc56c42c38ae200f40da83bb22561d9c3e483ab07be0f945ac8dbe836330dc1618da527fa36fc0d88dd5083e382c9e287610e224eec1dd41b1836215ac1dd41b1986e01cc1618da5006a06d40f9912b0ece4ff46df8397012a06c438a805104090b0e61b8035036a15c489587670f920ebc9c48de7092602520dac4051b7e0eec8dc85790aa638446fa83c1036a36942b8803d05864dec67682ad0f86196c38885930bfe382c23a91d1058235f2202c3c1036a369401e83bb040a01442258d1b048208fc7058c37084e1012225c20500a20eec1e081b51b4a00f49fb84059baa10fc9bd919910210f060da8da505bb0fbc1dd41b5836a0eec1f993331be906d60da8e0b049609341208d7d186e346c03e82dc87130b3408642dd884237549c48de70a6a14dc9fe9333282e36fc6fa8191087e128463e848d177906d69c48de7073607cc2168c37006a08fc1248d1b1afa4fdc2d484651baa17d41dd8205012a01cc2b589510b2606c440d81b50e190b1681e940e858714d429b8ab907be0f8497a8dbe836b01446e241b181b2035c69d93e31bcd069e01e803b1d71051e176827d0c8619d437983890f2a20ec42682c5058650e4332869b0d32125c2b381a70f4e4c3418583090362051c120879d0bee15ec01c912b0ece1d8439c871101fe135c2c941a78cea1bcc13e82ed0712213434c869b0c8620ec3328795058a50e424b82dd034e20e43cd9477278606d43ce85f7172609cc51541a785da09f40d343898f2e1e8ca91434b8d321b1c30141b98a2213ca0d5c35523e105c632584b88273533c09c416f870217bc37740bf8bde09e2051c53102de02fc0518a7b0d9206c40d586c3177e05c43128627179a2cb41a58a1e82e314c40b78bbf080a14bc5e180bf09b6192c0dc83cd014629ec0b88949128e1b2429581b103561b0c2b18a1f01ee0e245f78c8107822f348dd867f0b462f242ff8c84878358a44314389943e2efc53d810d0c5a2f3433788630e0e0d145c840bf8a5e14c40b78bc3080a028c53d81710d9a06ac0da86c317962efc05f8389143e14c45df8bcb0a5e2f0c36681ab036a1b0c07b844b09aa0f0463b8b5b162e45fa05fc619143e02fc225460b8a424aca28dc15b2c55145e01f95da880b05bc2028531175214bc5e192d91862287c5ad82ef172209c4139931c880b05c41da41b982e214c40b781b9175236e40b7853103722ea49998d0c837305bc29880a314f614bc5e186cd035606d436181b90c2e184c61184b9177e2d6c50f84db17960bcc22541b982de14c40518a7b02e206e41c485310a5e2f0c5df92b916b629ec36681ab036a1b0c50f840507822f2c225c0f709aa4e3a202c5310a5e2f0c50f83df14f6251c2968bc70c96565c0928bbf01ee112c6348c81008646fca5487d100da10543ee840518d9112e024810a87830bcc1778bcb1722192c383866e871314bc2988bc30d9a06ac0da86c30986136c5df86330c722f2c50f80f7271e0bcc17d8b5b1722195c8bf94e306be2c5c5bd8c5f066a2b620dcc16f0a62028c53d852f17861b340d581b50d860ff426184db177e2f2c50f80f7271e0bcc96c8b5a817f0bcc8bf8b5a814705bc298852d178e148c0b785310a5a2f1c2978bc3128e25240b880bf07821f644da85630ca6054c36686c9036206ac0da86c30712453402480a3263a480c36791a516f606e43044389928e25241e087d9136a158c32983b3079a112ca5484bf2b2210549bf8389086d112e4a387d91292287c1e084c309b618cc5e586390d0214941b1841f0342471407995d117210f064da87d90842011c05085252282453431984db240102fe05f816f0a6214b45e387d902e225244a3852f178614ac21d83c116f6145c0d086b50895145e346837d0fb226d42b1865302a60e2418f82cb0c761aac3778b2324710f06297853102de2f0c4a3852d178e1f640b88949136a158c32985b702a61b2429581b103561b0c0dc8389033e070c0f58b9107822f3435586810ba61bbc5e48ad9164606a457d43c18d9206ac361832d077f) (q (ReplayFast.packedGroup 6 0x2ef62c3865727012d661969318969f021c20d4b458b0e192c9c04b3f8bca55b2590c5a30b4a1bba588d4f129452c262b8931a960f185c31d4afb8dfe19ba578c4f70a51284e2a4938a9407280c50982ef05d62c82558cfa91f7e124c7634aab857e12641a74aa7824a1d6a552c61709092a3e37286d70cdd0dc605e8370951b501ca198faf0ace3eb2545c6250c56158a3d3c7070f4d284e4f982e91425296609284bc94072c4450182f5169d27e611b8233139b16c418f4865874e15fc8a547af806e0eaa3cfc1fb00b20e7c01f95d88ecb00dc94f475b8c9612f239bcce7059d1c9601d83aa8cef15a42bf941c8833185c82444099f360b34763437188321dc21a7c57118a90c1e42e917e860b02e4b07428389ee188a140c33304fa4af498492b484b715fc9db422784ae36f210cc0890b6608da108c61b0909083e30b84f70909083619591f282ef144c0bb41618e060d84a474131846602f4ae440fd8a92156431d404d85de49d2007c00f185e32d407e8dfb26b6345411f804c81fb32d40078c2f049a0132007c00f009b07440ea86db0386072c1bf86e906f63564337844a801f4d8468a8cb5001e0034120842d1bf5003e1d2804d001e30bc09782cd01f9003e0078dfb009a1ad409882ad269904c60078dfb009a4d6c68a8cb5047e1ad401e857104121d9c39381611be64fbc9ab8c7502be04c20b0ccb5001e37ec9ad8d15047e15c401e82090ece1f24393875f0f9a058466c8cf508b20eaa026ccb5009a34d401e8571001e37ec6bb8211041e083415a824904121d7c3c4915700e20c0c1148b3f238e150c6f08dcf051e185c27b80d50909084665a804d1a6a35dc15a800f1bf600f457781d103aa070c0e58381185e4bbc68a8303047a2bc46ac420f9be632d40268d35056a00f42b886e30396092410495cd27de1d9c6f08c750e4e4c8c5e8850919d23452106d35b1a2905862118dce81fb0df41bd9358809b4dc46f083a5044a15c41be837f181a186463a82a5273e124c1648c7b1aed003e1d2837d06fe003c69a9371044a303430c8cb51bc231d4152824d092627e2007ccb5001e455c3af804d1a2a15b401e824101fa0822007ccb5001e02340268d150ada0e9401e8241025e03f410487650f5e05840af8191032635dc6f98303069d05860268d15048215b401e80fd04121d8c414800f011a0e940978d1304821a440988d7706061a5459f91c71be637845ff8dce82630df41bd821881fb003c04683a5025e013468a8241007a15b41be837b055a0ad46bb819106d21a44027d21d2255003e0268d150b3e15b41ca8aef185e00dc1238071196a003c0af93570e421c9c8ab87671626089c0988208801f013468a8c2f196a013c6bb8071048e00dc2cf856d072a2fe457781d103aa0dc40e181cb01fa455c5898227060a0c1c12d8131232a487c3b3872701363564169800e826307d414182810eb6083c38640fd86fa0dec3af88250412344c156869106d1013e9a882b522ae1d7c8ca404d809a00dc9b08c2e809b01346bb838106fa33946e7856d009e4d846178cb500e6093c2ce82b5232a487c3af87670f9a1c9c204809b09d20ce49918b3f1bc1013e0268d7707020df46728dcf18ea0adc9b0856d185e093c039816501361c9c3b38209196901361c0837d19ca16dc1d29361009a296435b8438809b0e041be8ce51b9e2bbc9b08c2f041a31d41088bf903a207541b881c30396057c6ac82d3139a01341268cb4809b0acc16980d700e600dc2ce856d072a07d404d87210e4a1ca43c487cd0eb61c3439b879f105a0a242048c270cee1834027804d01fa504c0a585df02620584432421187020df4672820d18ea035c9b08c2f15de160c6db8a8b0422083c4e64a8b87020df46728dcf00e600dc2ce856d072a2bbc0fa80130f961f8499c83ab0812309c6f083df09d210f4ac68234939b0dfc1c08af2841b373c37181cb161214246f993231bc213ac247820c92bb09f482948d38a6a499a30ec61d0555233625b83dc90c745640874843891e210a42ccb6d1461210e2b8941490770104ae94839838e0c7a41bc6f7028a144c68c48358b724bca405c68323891f8e2a385530c75051e19981468fbb1c1c66f47d984660204a7447a78c9a19ba2dfc56f0b7d1e563118c228eb33a94822823f1f811ce606e95ce8e3f15ac10146cfa1820fa485c41118222300a366d47103b11b26722823d1ccd1b0e219958b08751a5e1278e348897112caa146798ae215ac84945f7a11e429c2498f048b7f00d4126923c8b23431c21f90ce8b0307ec134457b849a0f02149c29305c1082e93b819881b7396c81d8faf047e3a6a007c03504021d7c8ab822704b2167c2b7876310521e248a2876903ea4b149ec81df0dea036c10b800f009e15ec3ac40db8a821604146881501b606ea0b0c6f70de60bf2006cca10bee05840068591273600d433c8c6326a62bbc1bf82b90b7e082c54946799942164401a939b02c200342fb8aef06fa0dfc95d8d2b0b7e082c34b8a92841707d4142827d0416233460445bf86fe0e04545827d151916460b0800d0bee0df41bd8c1d044a04bc9b08d2b1a160c0c9ac8d6882c317dc1bf83810d8630749b085bf1a160874579400d8bee1b34695800d183a04bc9b08d0b06060b346b4400d855a328401a82010ebe45140b0800d0d9e) (ReplayFast.packedGroup 6 0x5dc1d08f00873b05dc1ce839f299115362a68177073a0e7ca6489428a9b157c2a6855b0aaa25bc034888710fa09bc3cb88e690fb32144b74875821603dc0488e1a8f2f079c0bb889b18ee229444e88f5129231a409e873d0e861d043bf87310f6e4f440648243070919163228a9a82ef22940bb8755819e09d42a6855b073a0e8463685d70d6610ca0bbc1770272157c016875512620bbc4898cbd0f2e0aa241ac93502711e5e09c8719197a073c09c862d04f6157c2a6855b0aaa0e7c1d0844f11ce248c41a826f127e0794194838b0f661e8c4bb8797292920d6443896f102b116c4a4475582ee04e42af802d0e0e1d5438c8cbd037e347c154475582ee00b42af82ab0eaa240c17589128eab09cc09c8707005a156c00e959f02160b3c23287548f2f087447a475580520e7400e83a1086250f421a41b98e0e1c1413c417782ee0bbc489817705ea06e4481474786e6051457541b9983a04e20bbc931037204e438388010f2e05dc1d183a10e7e310445f839303da157c2a6855b0aaa221c139883511cd1c6632682e682ef24c409c870710021e5c45f83a307421cfc1cf887d126206e409c870710021e5c1a881771846256c00e8029005a042419281dd0eaa03d413880ab10ea051440a891b11ee23b44488379015e024438c874702d921d6014855b046e153444188e30122384c70b82730482175c716481583ba051428992c70e8e302440a887f113e1c623aac1dd07460e8439f839f1846256c4988351037221f448588ff11de342c46788fb0a26051408c875504e221d23aac0af0eaa56da0bbc8b1121e077417588cf04e209cc43a8907012205da458c8b105d622d2400c35319bd1e5e0dc813907460e8439f865b005a0e7400e839f02161e5c15688f10a52231407b8f251e5a30c49ae8ec88f2f06e42af854d0c7506e649883550e0621f434180290ab60e4c0de8237064104e64528801037225cc44d8955124624a46348c4712ce31f444381e3113a1e5c498870306aa318c09c82f305f20e4c4898903037a51ea631c79710fa06e449188010052156c64088c48f2f31f4443889d114a078c4008c4712ce06e4491868318d225cc631892912aa226c37d82fb2966240c09c88c5297a244c3cb92d4827314b409c4c7d9002311c4b388a50372248c4aa89731136157c2a6855b0aaa47944628c7d0df6515c4734c7d900206e449189310e060d5463dc1ed0725313e17b92ec91e323142888966827303dc09c41ad88d2129c0d69162902b0dcc1bc88f09003157c2a686328ccf190c17886668ffb16dc30446d1834a44e20dcc55f0a9a18cc62381b88bb71904400884884ef0794a1441b992ce06e44b985d302960c041ce83a1086210d42868d1b0a4e023413b86fb0ffa346213bc3a1073a174c2188527086a00a400e893104ee02aa0dcc96f12ce313c1ba8973073e0e8c296867b18c625542ed88150da21ec43c18c7b18fa244c611895f08d206e263ec52d189e176c4b98c630eba1cf44aa889b18fa22941798117247506e60dc8c7d918a252463e845b110d2a6e2348a9a98f7157c2a6855b0aaa30ec63d88f5110e470c10e88e69a7716dc9294797910e227429689290f2e1c6469d93c3029609ec3c989229a7723144948887028a227438c4d3586a632e2696c7092b3d318e1cf83a30c82190c631495b8a5e14b44ad489d816202bc44e491b873e0e8c08c8117123534ae13985d6993b06f4190494d891a43d24a2c4891e4124fe37b89768ffb54a446244d989b21ff41d4493b87e643aa494c37306f221f447a489f815a25122edc5db0bba22764a48c3b11e9226e44f89291276226c262889c92771324266893a9253130c64e489f92522534261855f0a9a156c2aa889f09a6327449f4d1b8a4e231268bc55f0a9a156c2aa88e69a2b123424c90ba92533454261892912e5345645284d512a9343633986f70d35342e1b9837910fa23ba675d2f1261933a60488d18998f09347cd440b807a15c42054c3d849a39f2205c40b1879330635a8191059a0dba65ec64d05c532ee8a2896291e321f4478478d81ba0c0c147878d238d32e60a8831a996b431c1f290de995b0f841f79104995343a41f490fa99473ea41f08fb2994343e488183e5223132761ce839f07f920e614882e305c21b7441c4c8f89d64e0a4b1c5832419246e48d8c2312c532161398930990308dc9384c7d988e00a41ce8527014e1b0a623c521188d31ee1cf83a12a0131de1cf83a1184d3106620897698eb137c61a84c090fb09b443e4c6d873a0e8421a4177921623fc37a85b9069a05da41ac96f12ee259c37a883498d30e7c1d181170232318e4898c2312bd317e2dc931898ab06f41c94c4f92e61be44b7487d84d621f2623c3a1074633ea620c8c50a26259a49ac4db1253192ca56487d84de21f461d892908b624d261dc5f1073e0e840618454986f071c0df819c986344542498f40985f30bc872903104823e72617cc2f22a23f32617c23d0496413a613c5e5089925161cf83a1015e02c44a24c1f859646f2604c39f0746045c08c8c08983b193414882e29813243c611894c928b25148af88f0980b09bc11b4c03a5e246a25ffcf111e2e13ac7894bf9a7e621740758112829b0534082819c97ef07ac1ae819c84231bbc27f821097e72ca426b89f097df108c3b84bd185ce)))) (q (q (ReplayFast.packedGroup 6 0x9660fd8f5d03fa4044015801b202e0ac44d488ae835f009c00d80ab035e230c0fe81fb066a3f548088e59012221ec47d887705a609f441a8872835f006c01380ab03fa07ec0d291ed0b02095c1c188a72a1606a62e98278834b009c0fd801b066621f412c889f106e069438b80ab2ae624bc49086f7116219d49f341a58a9e15740d285d704ea0ccc497889f060a06942db82590cea1bdc9f38840834b0ccc497858110fa0c1410e81fb113e542c053903504b206a4349808d0cea21043dd87b30e661e8c18681af034a03244424305906e24820d4c837124206a444f825910fa16042a7855d03f608744598f5d20620c1481a85d7085217d48138571206615fc1f7914b281d0c160fd889f0b0221f410e8f5d03fa40440af82590ac200acab985bb03263b7406b82b9085647e48139453205906a641b889f04b221f41998581004e07ec00d8305117222dc10e86750352231c27a88832ae513d633a86f716b21b449294305860a20dc44f825910fa0ccc2c088bb123a08740a1925b0f561ea43d1874f0f062134adb883110f624cc27a88f0917720dc12c887d0b0248a43d987a324b6248238bc89f10fa153c2ae81fb04ea175c067950a89eb02e490a4305866621f412c889f106e1c5c2c088b9118222dc339821d246a052c0d487ab0f521e8c46387b10f061ecc27a93d111620ffc18288ba8e2f20dc44f825910fa0ccc2c081fb11ba24b448f86f7043a537438b824d1eb9237641b889f04b221f419985810ce6051446e891d043a496c3d587a90f461d3c3d88783109a56dc27a883110f60ffc499830511e34f4449348dd828a227c12c887d03f61bdc0f08d192a92494241bc1fd03f60c6c0a8802d04b220dc449c8f3118520de0fe81fb0636054446e808d120623c412c86f702820c74338802d113e34644498275106d224e92981e51125237646e890390fa23c412c86f703fa07ec18d831d0ce20544016889f004e006c05588b12ae61ed441788c30d3a23ce289896491e30ccc49748dd913e21f42a7855d03f6289ca85489f84b221f419981fd03f60d0c1a6889f197222e212cc87d066607f40fd893904b20ca41a089251972232212cc87d0b020ccc49c81fd03f6237410e8925005a0c6c479815112d6050448c88c90a5a0784478890905d209643dd838491e307f40fd858110fa237410e89250636054447848dd866624e40fe81fb1faa404480b82d3123223fc4bd82fb1155235633886730cea537a12cc58106f207f40fd82e920a63f8c80b82d904b206ea420d58311090b6e3d9877f0f760de405781e710820b6c0dd48b18dee560c914886e90fb0ccc0fe88d711d61bdc4588907115a078491487b5105e240c46582cf01e621f4470802d11aa19d40a1949911b9240e19988d711d622c448388ad24521ed441781fd120632f443e88d111c2242c01688d4920f241c46a833311d622c446b81fd121a232c481890b197a2342486c33311d622c446b86f703fa0b3c07988951a6e079465e838b11a21edc17781172599242e174895c920f07f40fd8cb89163235c0fe81fb11620d1418d81511159240e2b0854f055a18d2458c8b111ad23fe0fe8cbc91e707f40fd831d06361b74a3c48b38b0207ec10e83371fa90cce138858103fa153c2ae81fb11f625d41998273122a22cc69a890d0bae23442dc8337043a40d2459c975066623ec13988b30a9e009c2ae81fb0036175c05588d1069a542a199c33311e634da199c90104e615840fe802b0a9e009c2ae81fb003618d43838cdf072604240de831b0bae02ac199950b14ba0bac44a48fb83fa0b8c17088f98daa23de0df839291eb45fc48848f3ab4e07f4478d605059d23be47788f111aa0d1c45b48f1865e0cc445648ef919623e419a88ae86670ccc46588f9066e2422199c8ef06660d2446a48ef91d60cbc49248ed9d9a0acc7bf48e38056006c087458191e609bc4b6826d0b01233eada8364918b1bdcad848bf8e024a322c0c88511e6160445ac45b128d22c619688d4906f22c44638979106e25a2458c6fd116223244b581451a3122c62dc88ad106e2382453c8a7115a0cac46a48a786520d0445b4887ac0a158401591e9118e255c4538961110e25a2452c1e72851227e46b8939066e247244ec94f117a23744958959012220da44dc1cf04d1224619695828b03030c2f88580910f03dc67c488384ea02aa43fc5610a9e18ea43ec5131a1920d60fe854f0aba07ec16782731f02405c41a82410bae422243ac6f50b721a6241ad2e52c0920c637a8c5e805b0574016481583fa07ec1ac91ec8d4317ac134469f8d421af434f4603843a177441886028f2f1b7436a835118aa0c7a3aac31f063616c4635455f803a1c14904455b86e61bec3208ce109491556335866d0ddd153629f8df887472eec53b851317650e8624d849321510e762bf856b0b290e1e324858882ef1bdc9a283868273144428a8be6805b07f40fd868d064500a6ad18860803b345c4528755110e04e41d089310eaa0e740bb802d0052007448189552b4e02ac43a88c4874315341c187550bea221c13c8c3b10290e7e7c590b10482407a1cec39d055a05dc016801d073e0e841d188a50aaa250c4a48835089e11344af810f12aa072436f80f90a16259c2348f028aab0ab40bb802d003a0e7c087895501f2155421f8efe8aab) (q (ReplayFast.packedGroup 6 0x3242b0802b0036023420692490a461c84ac342598b0202bc18280a30b020de40fe81bb022a09641708918860b160410e81a5064a1e143d582db84ba1b1c9264259822e22aa0dbc8850442069412c81b706ba24020dbc2730442069416d830506a206dc37a896c836f23944b681a5064a16042ee85b9036e2482182c691034a2414465836d115e1bd42dc802d129e23f216dc027003602ac34881f90a9e15742868893081a34ac21b42598d2208840fc81a504b20c1416d836b005a224a16dc1a505b60d5c48042db8a1a0694192858111ca24bc49082db03ce1bdc1c592b10f6655044b247218e8e1412182c25903f20c14390852325624924338892f03f2069419281e70f4a494a3a3d1cb23d11c86497896503ce1bdc0d2832507161ecc3d185810ac2153c2ae855724a216dc3908357124248d447347218e422182182c1f911860694348836b005a0c940fe81fb060a1af433888d50ce60c8c470814119d10c160d2869106d61d1c4978305034a0c940fe81fb0dee494c67485b702820c8c36988608ffb19c419147a58b6e21823a3c5610a9e15742ab88e68e431c2436987011081177e39093568bb304649884309900209e2182c1df118509f679d91211e4908860d2827d0b02095c110855d08ca0c2435b827911fe07e40d283250b021584015854f004e006c1aa83610156586421d8437081a0c1424283f72662588c44388e512ca16ec4904309855a21fa182c1fb111221c443b886d05d6556a13ec221055a07e40d285610e0a31444304221855a15842a7863883f307e445a896d04e624ba0fcc8b512da251c11081a5110a07e4182835b0b02079c19285610a9e15742ab88e7124208743a393d10d7a1bec3c0888d0f4a23fc184827d12210c161c182ad034a0d9c420802d0da61b7c0f381a5064a25d44b289530a1e1ff4928422183f2009c00d80ab07060ab40d2836f06ca009c2ae802d0836174c35b843683f3240445681a503f220541b18947110a0694192858111ca248410e93d10f0a1d3c11083051172077c2ef889902d9088644281e7034a0c942c08747043a1af49e887810f4a49340a188c283f322b40d281f906ae25d4110894685b7160410e80af11061ecc3bf825d0bb2069419287b5105e19d437b86090b6e1a62110c885125e239449081e70dee1d1a0fcc8ad034a0c940fc88b911921bdc45887b506d620bc45e802d118219cc287869a83f322b444281a50b0215840fe802b004e07ec00d88db10d60dac05582db115625640858301005a024407b84851c2e389470a8e191c2638ac11080dd0c2215fc2b581f891b7221445681a5064a236c016895f0f7622c444288ad0b0202bc46b892d0a260514adb874d0e6218f24afc7330b0202bc31e82da91b70dac0d248ad916a09cc4b64747834a0c942c0821d23620e2a2efc09111c90b6e0d2836b005a1604057837911c222b447588db11ae14b4339814503be48a42ef86f70e8e1ecc08a875d0c7e0b6c17388d092bb0f8c74f495b84e60dba45ac8b5110924fe2918153127d255e56e89dd09922b7a4aac52301421054219405b80ba016a4a7c51325e5252648f819a92871b4c940493f83d2458249ad0111ede09048344933818200ba498c6b70c2e519c8f8492ba7320f0a494d30f084a1cfa450c2bb04051f5607c82f50992046445083848b33012499745978faa258a29cc5990a72165a493c5852b11248e8ae8dbc803b0074545483b803a20ea28bc01d0a2d1a1600e86848a37007428d420b803a082a48fc01d24ed173e00e85ce8c8f0074323491d803a56b248dc01d247d245600e95c6922700744c1490f803a49e2486c01d29f9242e00e8cee921300749824907803a2c8a481c01d252d23ee00e920290b7007442d48f5803a46ea479c01d2365068e00e81a291e300748d748ef803a44fa474c01d2281237e00e8a04805f00740174563803a158a46ecb3d1671226644c88b901ee24aa466c3ef0f5d231e1ca87af006e468245dc241049a391a45bce2f048e3d12459cfdb047e394a453c1e52ac5227e0fd8ada861b0c3421a48918c96136c8c148838dee2242205c48f081521f605c8bee853f158414f4841a806069241bc2cd242520d62c388cc90631a04a5047a98ad624f238bc7072c250a4e091829286e317a41b846d1803a095c2c0920a8d270ce4a9344f587062702199c1dd1b390a7e328829e861b10ec291841a835f15b42de41a5834a0c3438081af0a4e4a0a186c8e50b0213d410e81fb061a07f48088fd50666405c169891086670ccc0d780a7035e06940fe852722620b822ddc14b25a10c3618684f504e22394194892e864f02e43b8430d89ea1a4c2dd8329064e1b44296814b03ce1604057837903fa232c186889511d21bec17d838d0f7606ec08b811911a245fc46f46d189ea16ec19383290d26079c0d281af0ac207f401588e1227a232c18688e923d2529c59788f48b7716ec49746938b7613d443d832910e116ee139833289eb07f40fd81a523da2482199c1a5035e4b9412c430d8c5a0692182c91d028622e20d7c1af11c907b60f691ea835f06bc0fe81fb034a47b42c0821d124106be0d788e484b3160412b8278835f07f40fd81a523da24840fd81af066a3d740fe90110056006c80b82b1135224020d7c1af03fa07ec0d291ed04b20ca4477946b1171) (ReplayFast.packedGroup 6 0x2f4c5ec851f06b620345be882b0cf6052c22d811b195e33249f084210b3606bc65240ff8a1a07340e282d903360b5c015812108ea0c9434880fd27c232bc6ef824116623444a1b852e805700ac08f853301fe2f4a08fc5fd09224eca07fc02b07fe4e241c5402b8bfa048429980ff0056143c59a80f9145100ae2fe80ff024214340e681c505b2066c053808d05ae00ac08f8b3b01f228ba08fc361163e03e4508402b864a14cc29b811f03ce00ac5e38bcd165a0d6c15f82b916f6300c1c2402b892e1bac29a853308b600ac5ed8be7166a2f8c62785d32bda2f92015c441087e02c424b84910dd614d429584ed05022cec599802b0ab6174caf68b388503079c15f838508061eea08fc99901f2261207fc53317a603fc2fe81210a1a07340e282d90336029c16b84ed09de046e19289af16622f6415f82b906b60d845be8b930616079c978838481ff17f401c81f30732048428681cd038a0b640cd80a70152028423a82d702be14d429585330a6e26bc5988bbf17a62f3c15f84eb080213bc1408b930d8e046408f811b0e6a03fa140c535179e14cc5e9835316fa0a045ae829f23de355a2fec2d904fd048616c93890e4204849228c79091231ca090c5330bfa04845e945fd85ae0d8c5ec412185ae074c0e286e705920b941ab835d0a1a073416c819b014e0c9429a852b0a6e26bc5c98b7d177e2f3c5ae8a2103c60dcc37b9583029602c409085fc8e430b6416b82c927120ab429a83bb04fe08144a891f70cb61c849fd85d88e43074c37382e5192a32cc64c849105a62d722ecc039199511ce00b8025021d0b662ec82d70a662f4c0c88475090211cc079871509d6143404a82d9083e30a2363c373016223140f385fc8bb3120416b819101e611d429987210bb20d6c04a86b508e6305c3b78b348bb3120416b819101e6176436387148bb31c8416b819101e614cc2878b350bb20d4c3a3876f81e6025460382b1181a304a2ecc5330e42143c16b8191064a2e6c37b85330a1e2cd424080f30bb2122438a45d98a6a14cc5ed80f30bb228a23a3c095182d1c8624080f305ae0c940e985350dce14cc1b1835d058e0b94390850f17b62e6c5148b650dee0794264811923e91c863638ba1145e2dac1778d5688eb11d456e87210a1e143437581c5039a14dc0cd80a713222b64574845b117e2b9223ac2d701e6064424084750e291c862998ae28e2b025461645d983ca176223ac5350a662b7c571846915b90b5e16b850d038a07340ce848101e64c4c36c87151aea1c8423a8add0e8e2f62390c6d90a662b8c5f3834906862ed459a44758a6e143c5e689bb08b6116423a8bea8e2b14d429985370e2a2f1c6d98bc28e2b0b5c0e6850d26261b1c0e2819f01420674299872117a626bc27581b70e2a2b7436c8d710e8f0cdc1a18b7d10022e4a390c6c701e614cc29b850f13664efc22d8be308eb11d470247158dd614cc29b8427083657b45f846c78a6a14cc5f08be708d22f6216bc50d038a07340ce93130dc21b6429b86bb0ba64d3c16b46c1847a1e3229ec45b177d11ce239853d27ee33fc6648247192114f6522824d071514be6b88d3103220ae463744739886301c616824109d64db21c5ccaf09d632ca182cdd309d6379216cc1c5039a066c3b980f301290b5e079847485ab34ec30442a381624992142c5ed0bd206a20d6c8570f62214c3fb81ac84b31e5c4cf82e50da623da110c6072bf107e62e585d10ac507c62e685d50c8d06de22d8bd4835318bc313856282e7079437d916c828313545e540b58316171a059c0e30596043a049c0d9092611ca016c2ab054e0b2493f402b88b62cda00dc221034a0c942c081b70056223c439835f102a0d8c43d887910de21c40f0814300361eac3dd91a72499006e2c0802d016602d4015822110e606940db888f06c621bc40a8879028621c410e835f10f60784013801b015621a419281fd03e207ec3a787f9028205cc049828501ba21dc8bf88ff110221b4985888a82e700ac0db888f034a0884439887106be160440a8879043a095c0fe81fb1eb209e412685d32029024e0f8802b036e223c0d2822110e621c41b1886f03f607f41928869004e006c055835f10f607842c0881510f208740a1802d016a02cc0a080930e2a1e443b7870d0ebe05cc0fc82070a7a0a340d4955d05a63f6a0d4c221005621cc0d281b7111e0d7c2c08257035107e6110802b10e606940db888f06be21c42c0881510f2087412b81fb03523daa0b9c1fb0b6e09347a2889f05a60a8c10b41419c6239540b680f30072035cabc870d1cce1d7caa7402d8056088443981a5036e223c1b1886f102a21e40a1835f10e20c142c0821d10f607841bc81fd03f600b443b81411fa233f480782d7037505062c0837903f605040dd82d905aa3f4a0a0c1fb199a0b4c681402d8056088443981a5036e223c1b1886f102a21e40a1835f10e20c1443d81e10b020de40fe917f05c2220408a852f037500ae1108901005606941af858103f2095c96e8278805706dc0d2802b03ce077c49c835d119100ae0db81a500562494016835706a223244758581015e18f44b588c9028a23ac04881a5064a1cb43a481730a222272015c1b711d6160405781f9034a087412c81410286052c464896b06ba24e4015872b0e621dfc3dc825d0d8256aa015c581015e))) (q (ReplayFast.packedGroup 6 0x1c560158926844300ac110455580561552377c02b2b811bae0158b108dcf00ac590421180560842366c02b0d991b8601588628db300ac3ec461d805618720b7c02b02dd1b1e01595be8d8300ac6c5467f805653c230dc02b0c3517f601595b88ab700acae245418056314a29bc02b25ed14d601592d28a6700ac975452f8056240a295c02b10cd13b6015884e890300ac33f4475805623d21ddc02b22b10ea60158850873700ac37741d9805607621c5c6f30d3509fe07b84d514c108167bc82d31ea5074e228929483630044002809681ff00d40198eba812b54fc1d3402b840a025410280ff03a614d4240802b18024d0c61991f709be196c1ef83bb12a246b4603402b8752081407f8395005606c429a83bb04fe15a40c9842f2962038c23a8caf0716332464a84ed0c22384426f839b195513b610280ff0716122c65b448181fe074c276848117ea0eea240c0ff090215a41dd4481991603fc1dd83ef074e1f0c38887c10e1e0ea46578951090113be8cc8d6289db301c102802b09da313462144ed81fe0e940e985b705fe090460793f708690b762a18541080e002c1e1420581fe00ec102937b077508163e187110f821c3c23a82dd01fe00ac0d883bb12a215a42c985ff199208142118caf0903358c6558e11196e4edc64c42dd85ba03fa23ac0ff05ba074c55c80fe88d71864615440397ba115c5e14401832e505a1cdc59d087e1bac36c853707be0eec30489510bfe252c3ab892b0fbe002c2034389806a4d9a07fc40101fe30841d48d95005606c429a83891b4210bc8fb8e1109be36c432d8d8f077608141ef856712a2165414fd15b1ac503fe07f84011b4214d414f89ea81ff100407f809500660e6a07fc07300e203fa1cdd3890802366c06c8e111b1e08140288d4d077607d41cd870d0ebe1ea46524401805606c49c4853726664ff4021842b0aee10a48a6841d07be0eec1028e0512a207d42008095006611d42018dbb1bfe374c028859d0ace17fc039843f08d62f0223acddb1b9a37c4236cd63087e50143e84403805606c49c4933327fa10ac214841d077638142008095091a100c8bc8dc8880700ac0d8938926664ff42158043085215dc20e83bb229a3814200809501b20e6c019820503ea0f7c0e9811b00a21f5c009873b00e64d546aa44018a6a14dc6198c43185230b45e28c24875300ac21281b087331d8438893b0851f1844147438b9966120462443898db214d437384c30cde27aa1c2c5530c710c2e66b8962860b093452f42d784d608ca0ebc0250471074e16b83051a4a0ab401581b103a614d437385370c320eec1739133054a0a9c01081d719321adc1878d0527a6151c2bb857307ba35346b38d5104820f9452f4305855a0c1415b82b5005606c413f80951a52301a182c30505ae0ae464c4305860a09fc01581b1032a57da182c2ad18c200ac0d880951a52306a16cc041228d0b5e37381d305ce0b5c0eb802b03621adc9c482ad0a6614a413f815f032e0afc1598c071966325401986190c760a1c152857719920c3c6528c910926091c23642d78dce074c173802b036244cca05878f192a0abc64f42818f9a1fac5d641d783ae0a0462d82bb18c10a0615f82c11a8d075e64c8c49057a327a080c133007604043df41cd8942046c3e99336838b32ec3af41b78ae20afc66a414b85d62d32090c0410211040e01d8103239a0ea208dc4a1233d03fe6ca93f71a1d00ae0a586e703a60b9c090811b01fe00ac29a84e1036e18b4598810d05d6292c13f414b82420eec4a8814b023614d46a6856909c2137c32d83df1a11048614f82d703a6075c0e281cd1ab206dc14f8281023603fc36c81c502410b5e29a89ea853f1b64373866e8503046c5eb41b7823628820d7c1b7177d052e37580ff0aee0ed445f93330236075c0e986d90a6a07140e686e70a6e19bc4f58d59144201a4980812185f60be45c996131661046e0a581210912124408d93890a660eec04a8e05266637fc6198421060a4e5a0a5c121091e124437080ff0db2143408d86bb00560e2463241218dc203fc36c850d02361aec9c4802b0242366c24d814a82434e2407f802b02421b8436c850d02361aec0a5c38918e504869c493332489046e015811b271215cc090814b1b36107c6e6843f264a36d20a5c0ff0d6a4e240908d7500561b640e281cd093631cc1c9814b16e2307c891871482971b640e280ff0d6a4e24090849b18e60e4c6ba802b0dc20734071831f16e1048607f85cd0d6a1b840e684910912123c090814b004a09fc071831f047206bc6b68d95194a34bc687878f0c221b020a5c4910912052c0d7c42d012a4ccc619414b8922123c09080ff0d6a00ac36c81c5039a14cc6b68d9518ca13ac1c98ca5029630848918c1f16e1052e124816b1481048607f86b500561b840e693f7084e107c1908d0f1ada31946108c0d048605ac51c8d2e823f2efc5ea81b708ae26bc0348bae81ff00ac08f80ff17b1047e2998139023e143c544411f8a6604e4541411b823614445d3411b8a6e29ea07fc02b14fa14cc690402b805617f428681cd038a0b640cd938901fe124424d8dcd0842366a07fc50d039a071416c819b05ae00ac090832501fe109c35a8287195e18642978b3081ff03fc01585fd024214340e681c505b2066c05382d702be14cc29b89af177e) (q (ReplayFast.packedGroup 6 0x2c0c576814715e9324647484bc9917019446f88e90a661302642c64b15f5320ea4989e1298e2b0a640c4e7001d31f64ee8ae705f62b02562c3e52165234e469839a868b2a8c1a28a9693a7274c4ea4a47948e52d45624c798e021aea63bc61701e131be6378ac098e7191c351839a937b26f44ea4a3595ba27742698acc868b0d1451a49e38dbe1aea4e9c9e3065a274a637d49115d131b60828107005d26f64f183451379291e19f833d148d233e467836e97e7247c5f94c698bc2178c0d447d583ca1f52632c6f70d32493c96f4927879a0f3c4934c638a361412630ce4104863d9a62fc249047a398a62dd0831f16092473e4a5794e6293c1a18a56987b4d6c61e4087804a021c4564c55866a293a629cd451a0208f464b4a4d86520d045264c519ce63e0411f9016989f40c4747823f1f3931362b98632822304440974c498d1a5272623d4b7188e398411e8e3e988f090c1248f6498870fe41c34c418ae630aa61ecc9b183208fc6834c3b9d3e08fc81f4c33822e229a618c3bb021522b629588ac985b007c1ee4c2b8bfa18ca49dc93b195a32a249dc3ed07ce24ea363c6c72b86158a614c03b1c25309681c823f1d3130861f69176983f194c2c449598ca6256260ed0191cea08fc7c14c039806092c6018241206525d60c8897506dd306e80b8f8104824222459c8b31ead305e36a8d5c98270dac1b782910645303e01e8676981309041268e64980f27ac9194c03aa423da2600c2ad0c6d25d616389748d93542c364824304923daa5fac24d049e3e5240ace3f102a3a325f9c7b906d52fbe2a385530c652f9e043851b08352f96aaa904a88c7358c21f846297b73fbc84e90a5178b168403a843f2752358a5e0d025047a42225dad2d909c52eb61f080da8fbf43843ef8fc8974f09247414b9b849609347394b71849a42525b6c24d1f8d2da672182471ed104b6119812d0db10f5e01583d703b12d96273923296b355745ac82472ae92d6671a82411cad2cf68588c3d1f151dae3b5896285e32cf450e89fd05e2283a539c33b068e0d245394b5785360d9a59ed3a105de0bec5ab4b2f828e2802591c1e313112c862d3877096230124ac24085810a50b2583c30f054a15646714af185d62da2575c2f305f22c3a56dc9e72a3a2c0a379c6f317d52a6e2fe863892970c8c343894a95170a441b54a6180fe16d2525c6e903a212fa513c6dd144d0c5618a86d8948b1ad42b98a418dce175a51ccb4508a50c5e2d88316944f16d43284a058d1a51024e0d40d29023eda4d8d4c91252357c1f7800c9353171c03e83530465260e2bf857d1fcd25ee2b98a130bad25e6383872092ef17542e686508abb17f4965454f8aba153c2eb412d803e04b218bc317046925d6191836a8d6310443b84307860e45ca354c6a90d6125cea3a847e92df19441cd496d8aa647a2490cf9112423c2a4b5c4c329f125a67c2843f1f0d052e58f814b1421259e2d286870ac5234e46986530ac525964f882f3161d25764ae8e9507d63a624aec3f112b925864b08fa307d63eb24b0c3f107c63eda4a8c9511725257e26489b0919323245d24959879a16224a8ca1109922e62480cb4d12022e7a4a5c68b0ac50a8615083230d1a11fa4a3c4f727e924e629991e88d631ac41cd492f832e171a496d2ff27e924ae578843492531c541ec46518caa19442b149278d0a249628d85088b5f16bc1cd49218572416a475c8eb1d0124662d48562825b009409649119f063e3424d8eba8ddf1bbc07849058a6e061c0bd88ac862b0c540ec490396920bb45c6490185e6284247ec34d142d027604e94be896f017425b48f78102031247ad07b07e2420a475c3ef1ce9239e47390c107d642e2473c3e307e24322367d5670d9d239680c83ef204523866c1881e91b7185caef48d580fa1d5411948cb80f602aa464d36b16a5227e44f85d6918742c47858497216923060e481c1033922f60c6818103b122e623d8528916b3ed47d1848f1f6122c603e85b323be24a420d4463abf6118a457c2bf268d22b609681d8915715f444c489f8c8e11d244ec6ab0bf912c67cb843f1f290f5e25883d6913315a4a0e48938ad2452c3d7488f9d1210fc743488d8ad210fc8a983aa9117460c2b986469113038c01740d181a2032c0ec43d3828a19cc1e9488780aa520a442c577160d21ce439899091072fcc59c488191d2130243fc51b0a0d121e010848690f7035c43cc2d30ed921de996820090b32db49b1885890e74a7456644719af24f12008c4a109d61f343f58c83002211c2436c0351ae621b2438c8e9097521be2758ad690db00d462b486b849a1674279486988ae2faa433c45714f5218e5948b2d08ae2cda3ecc7d910c63a8411f904090c709041268e5c90a316bc20d484f8d2a170a415cbcd08b226ea40ac24b0fbf092475647d99c763ee41238f608fa73d9c72082471f991efe1208f848f7305643d8c155005d1eae3888538896f12dc94947a586aa086493f425985220d4412c4791a3f616a421a438b8a2a0e2a3c7c5150d3d1e36368826889db10fc22f406180ae018402a84ec8ee7034c0ec476f82f207623abc4bd024a043a3a3c5e50ee21144a4f41e1810a076209ac1e105ea04d239dc1eb02a20d4c0cc47358ae60a1c07e86130c2a08842eb47218c96136c337405b8ade080a015c02b00b5) (ReplayFast.packedGroup 6 0x272ea4f831491fb23f44e589c291fb0d0447e4b498c3232f244dc89b0e312c2e1b88c2c941f137c49484c093fb2c2c4fe8a0f05d62d226edcc97056a348a6ecc275003617842f1801c9bab0f241e884de98d331a4304498b931625f21dfc6f7077d32ae6558ba0931b26344ee4dd3843210ca4e5c3431395374613a801b18d257b24c6cac105de2ab24c5c98b1319373ea5789d6956b28f419c8ab4930f167c30d4971930e53cc4b88b38939f27444f082ed139d248e49183bc971b53dc5c54a5b812213d627a8a5b13860bcc5384987930e2e326e4d181075523261a683411191371e6e48dcf1b8e28426e7c2f905ea2e7a6e6c26f0431372e96c84e09b932ce458f82fb13e1371e17b8a2c974b285c17c8ba48a9b0eac2a688989b8b077c4c24d9daa8a425260dd09115723e325d3cba71b3a306a506cab920f528265068a17066e282252cc2ab26de29626e1d01720fe3f8c5e2907c8c3715bc9de820888ff186c23f4997932e2eba6dfcb3909aa27c26ddd08f14be3e2a6dcc0c5077536dea9d8e809b6b15dc9bb4db38bca09d4aeb92a29b63167c2794daf858e4f6a6d6cf631c7a091c7e24231846209a26d5c5ff0a710f5696c83d5276a161c1734da9a5c2311a02ec2e300ba0b826d2c5f11b49369e06b8288896f0b8c25b82e09b17362c6d3904b048643826d3c24f048e40ba6c5ce611d5a09147464be59b162f941258241205d362e6c58fc89b4b030c1344a0d86860ca450648f9897223e425d4da187361c5432c4d9f802a57a2328c65105c5341e96c89ea993b16a438383931a0e327430e4d9d848a092c7ad4d758ad215b485b4bc1a962475c07080df01a24a8a5d3cbc11f211a5e34b8d75174e3e426cdc92723a92e6e5ec84d517d91a5e6ba8b9b0d2d366603f8430898b1314510494f8b721bd44a743a9878e27aa065c0cb0751365e972810c9b2b07e4af64d9399462a3c38385fd0c7536465b782869b1f01f46c6c26329d9362e7b282451f35360e48583269afb144c4d94d7b8c96460a075c0eb064135de65282a89aeb39cc7c0824d21113386485844c8f630c7418f822d0f610cae53e8b9306562df24a6c007295525167918fa9057241aa13ed12104fa125c4a2427da242253413e4369a61e0da25b6c2491d6521467558b6d22351406a9290e689f713ec280843289fb10ec21a84fd10a130961f983ed172f3a647d6824d22012dfe74a823f206d0f861f483e118492dbe2ac8ce0865b2dfc1968b6f172d205640a9570998f22a419e8866902b0fb489647df8fbe331c40a492b861a24aa2cbc4a10b2d35ce87085ff21bd35c67e48f3f057241da5bfcb7f0659333e2b5857f199d35b627083fc9ad72fac4dd845b179935a65f084c9145d359e5218143156d2a0654084c9138d358626d9596998f093c6634d5d9f7e18447bc46c9aae61b226adc70f077935662ff8fac9aaf3c8c7ff85d921f5355675e84991f25354635586a312dd291e1e4840f0ac5063e0e38a468307063c0c181d89a9b146c2854d49834a0644b024d47858211ba69dc18b02fe0762513c6e5144d34de2a3920e8f2b1e542704d3591d212f41fc84c0994b039c6524d31896a12b41fe4c23a2e60fe46114d2f83f234162f1858899471ba436d866e92c3258465149379a0a24da695cf091f1e0ae482c4d298ae61b9c35185d697bb2f745ea4b278ad6498c8954369a7820da253ac6e50dae4d0250cca19164e03d453a4d25803a14a2639cc73281d3486a6685fc8b5f16ac2d74d1f90a248442ad4d1b966e572c4cc4d1787c23cba633c39d0ad6319a3b2c7650f5d344617d94c6964b0d341a08b249a1f13245994d0b8d6625ea683c37f0c9a1b9a363d2070d8d3416682909307c6426a682c3eb07e2422a672c03d19c925be1bf896e9a0751f44f54cff9d52059479d47918aa215242ac879099fb13dca694cef881e30425eeca2b09922f72614c0371851339601a80391c3d29b60d2808914da477a65dc35703dd24ae495843a98e746641de4a7f99ca10d24a3c435128e10ea433ca7710ce2a12536ccbb005d299e37f8c72865b299c53f832d14d933a6316957e99c3152c2eb4b7b88b62dea66dd0490865193e31993770c9d335e48584528d27077407b85150d253356328891a952b475ca004a73aa2e00cc71f4a4d9f7641cc15c8f32948f06fc0cc488d87d22232449c3ef1125018600f806084ff077413f417385f605ca0d6c50f0359082e0d2820a8d0f1a1c54a46fb94e6291a343c33b1499027613a809c8ccf1bec333402d8c3200b214cc68705311bce37c86f2999b048c9174835807a4c1a0fccccd03f1017602e8834999b09d400d4cc980ce018c034801b005d32ee0aa8d5a89e709342794909a976242265cc1a5122517662bf85d8996f23ec2c44cb3a08e440c8048bc5221514d69a582190a6a06342184caf995e3bf4246908c995f122c24c8f0298ef186463b4b9585ca52ec477491ba976246a511c2f91729287617b82f5144525c617a8a1c9207240c17494d0914725c4a8788a2965f27c45168a0b165e28ba327c64f0971240666d89008297052c656ccad13e20ba45004cad85de0bd458749fd96160ba417a89fc995728bc1778b6a99532d5450d82ef1715329607581d8993f41ec1f0907c85330a6418e4c5798ae49a48c74c99852e0c6a64acb0515e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30b2391c0cd0ee50ce603887750e4620a4589809b0672344a87cc5670b26491c8c5471b8afe1f5c387871b0ed2206c10b820705da0e72511c39b0aaa4a1c0d14a1d944243e450e8a22a1f32ce417d8b1ca1ef3aec7c184931f1143d63808608875f0ebc1c650e589a2544280dc9eb09c245d23dfd01b0f7e4272854c68328b93a3e74781a09faf3f5c12090028ddf11fc37750a7920e09e22d6c239046615442d6838108e9424601a93731985423696482670735422e11f90229f4f068467f8a429ecf3e9c24c8f669f4f3e9c2468ebe9b9317fc1f78dc8a0d7468c98792c2a0b354dc2ff905918111a162068433255a3aa41d88684a0b3092ca9b4da99b521f7a5b8cb711f0504261dd81090d992dc65b88e749e4b4b247924e17886a08645ac4e139c2e38b41208e12985333946144ceb99d648a25d6cbad0fb1412e48c808aa08f003460a8c972a9634027edc275115209d4a8982ef112e3f6c5aa48818c9622024e7c2ad139d4116a4289dca08344d484890a9091642b24f1c6d713c51d1e24d8d26841f14cc10745c58d2a171235cc7470d72410422885a9293e1dc2820c5f1297210ca3a3c5a90e8e37b281ec527034140ee02a80c49b8b07246e2503797524f4457c41d783ae27e281ac237046616c4a154cffa06a4bf467f50359e2a3a340b390dc9c5308fc714414182822efa818cb8b068229da55ad57f1bda259a54bd5471f6d252eabf85750a9e37b44a54a63956a4472343cfb71eaa3da45e28fba86631a1c5318331152d40be2568938890f121c1ee502da28a409e2bf8216a04344dc62846c58d8a1992657c2570b020e1c11881a88bef32bc2fb49cda93e273436c50119f8e17fc7e4500f95f618ea804c71507b52f9e5f3843496ef159c2ff88e127752b4e574851514852ad67e5824120992ace2bb960a92cf06944b34a79a1220e8478343858a8e0e12535c2c9129528f634094748df737bc26043458df60d1219dc33b147a0cf455e433b86760d1c5354a57962a37b21a2ca57068929965598b7714f20cdc5324ab3956a2b4a51dc7d924660f8c06d433195660cc451d4d298dba1b4c6944a6394c62a5a7f5cb671fb7115c5ad4c09849e390a5b4d55916d23024aac41e3875e3f6c0f189a69b8b073c078893283bb07746e24fe784321b227edc3af14213f560d980c89fa709048134fd194862ba419c8ab68bc7178c4ac4b258ad20e9a52bcb2514ad3f161e38ce09c07269c7018b9c83b7076c0cd94f48fab0cec3ea4fbf8686494a084c17b02113ed603c80c49f6328fca584f8da98a3e4a0b7c65502dd1246248908c8117022cacb4b5385d62d4a5bdcb7b170933b63308cec9ecf122c7624dfb8daa37ea7b2d08720f639cc7f1857f11253d8e33a94da9ec3079c8e980c8949f293c59c4d439a861eba62ec0d909223172708c56b2a3616526dcd1d71b72042a6f2c45b16b50fb65988b3b0a1e2cd204ac3ed0129376e0d28e1096e737946ed427d898609f2076c48301d92aee5b98aba818303049474df986a64782632c5ed1bf126c637b95ae846302ec11842678b5a099a444c1fd111124660fd89188a6b4bbc29a451387be26c21e9c51307a5025624a8094820312640804c4982ba3122619c33f18c90a861778c3281db03b41504a83950629f20ebcd8d03ad3d7662f890118b506be0d789ae9b130f2c35848c9a04e08fc74244f5919213d2630d0a1213240845e28fea87970f2c72c4c5f95ca36244c84c4f98be3184627408b838e073c0454f459e4205ac0b48e1a9e831ac41ee4877806a21da79dc91f033d3ce6134827894c70d1c343832f14c53cb600b91549e4b36341cd4b7386760cbc1a48b7281d70a9c07582a49e433bec84281671ce5315606f84c0962b16a4a61925683af075c1cd4a978d0e2c5462a8a969e2f39d41a78e3484cf099ca4f4dbf84ca09e262fcc5f189d080e6df8b30838b07141014def8daa37ba6a1c0371a853c4e1e4858892cf259c1904a4f949e0bec4df4ea9879217b42264ea58ee2113c2f683da9c8f391c5944887910e01aa74fc90b0ee13a3e188819a9ccf03944384cb591ce32d485e4e61830e05ec2954d1787de345a72ec01928c134262b48d089cb324cc2294e558c86045c8b54e47966e11744cc4cb98a3632e2720d1d713ca3242358c02f12661ac2718c297199138562c293809c1f383c0d04e11923a3822105c1eb041526ce4d789bb0a1e26ca0a3c9bb133a051c4d04e0f821e03840cf4e0b82fa367a704c1c903820662702c4d513cd0b96239810f11de038c1724e0388b62e426ffc985143e116c5154dfd80a206d2499c0bd126537ee36b85889bf30f4460f418980e214c20bec18902fa0762045c08b11d1187e36a8df8863b45cc4f5431ba4fe188c18e831b0c3e519a541ca890a1e2a0a6fcc6dd0dca234a6fbc62324fe21726facf9719b23d726f9d15d12c537c6542898908b629ea6f7c6dd0dca1ba44694deb801a0fb40074de79662343e68789f09b9337242e049cf939e0bac17c8aae96ef0cd41a68b769bcb0abc15d8c929bc729f404889ae83af16c418c81d70c3932e6342850a98df1c0465c8608974306b4ad94a6f98de378c5d0834d14dd378e1a18341151137864da93650ac5377e1378c6a83c302040f04ddd801a2ae403b4c2d947e448a02dc5c32336016a51fc019147d) (ReplayFast.packedGroup 6 0x90c521425f8bba097a35ec6bd0d89292e2be8a0f164e206c000942e941f15f41f5859491ff158c47886e70d7522f616493f28ebb063481788bc8c0723fc3ae44038d6a100a0eac1a50c05009e0138fc08103075404049cb8392448a4dec6ed1a2525262b495188797008c1e540618dda0182405c355101524fe1d28c288bd7055464c42318bd608c225ec275097924a602280ab0edf0614376876e81971bb406548fd986a283a475c5a5193915362b3854c91cb130c68148c98d222e22454d6051c810b9647182e4914715dc54d46c794961b1a1e5c0150795227e0d28f3a90d31bb45e047b1834a1ec2433c8fd13791ff62b98d508feb37cc1de475d8c9a24323a2ca3f0d851b8ead49568890f12ac24341659e8a3c8473f81651e0d144e6f7864709c913ee2d4935b139512f603485730b52033c6f686b304da08dc10c80172b0d100e9ad889d0c32098c58a43d78d9230f403b824319190ee61dc8f8d07de0e321dcc3b9298a08f412483ef1cc90ee6ab583ef11910e367218f69048655aa09ecfe7086904a603483b9097a100c09481c7022a033406980cf0e8a0e3422b82752a26031c032827104da22a47ed81e509f60f5ca64894117621edc3a0813d098632140b885732afe2dbc20c904a87af0f641eb8c852afd13ee70b8435159a086469188eb11ca51bc69b44bd819e1d1422b827500d2031c1bd86db0dc63f6c02f81111abe411c2898c97159e4d6c6b24403819a034c0678745071a115c1dc827500d21c8c02f806504e209b47ed84030a6613ec25e94c9090a250456685530ab2152ca66889f1c2d12f65c783d909561544642957f17cd100e3a280691fb609d41dc8457071a019402f864b097a13042618b8f07b2243c2a8840319d22f9a3a2d2d907710e361dc8069071a0f54aa892b88de3422c7c7438d80d209d4a36951300be0194138826d115253fc7ed837303ca0e343db87b30e821e6c378813d022e3fac5aa46f18efe09d4a36951301464c0c451947f09ae2be481b85dd16aa087410d864328ee2dd43ae827b0f721ff222bc0692691100e13a88a910c6544c4338cc722fa1bc437e86f712523d943538bea87730ee403482711fb609d4a8988a905f651b417a88630c5a21a422b8867080604643fa874524521edc3a0891701ee1934171827b052233ac5be47f5877201a41388fdb04ea544c45482fb28da193417a88630c5a115c4338bbb05c609ec1488ceb16e91a76317914c88af01a413a845704e222a222bc27500d2115c1dc9513080604641c181e505ea0bec7ed886328da21a43168bbb04da2b3465e89b105221edc3d987410f46245c079893f2a5d115e03482752a2609c445481e500d209d42019513099a029c0f483b902320e0c17a82fb1fb6218ca3688ff0c5a1d143fa89b10f6e1ecc3da87410f4620bc48b80f325c609d449f83430dee115c5c28be304da54e222bc93f014e07a422b85b916f21a7402f80650a1a25223fac7f508ae2b623fac27515c90ee613a80692a26100c13888a9179a0794266922b0e821edc13b827500d2544c201827111522f340f284cd24561d043db873d0fea04645e4959d07712f36034827504e222a4a8981e5080621a491587410f6e2ec613b8bb68807100c5d84869aa26265c26684028e8b21a45e6413583ca0cf43a281349c13010c1fd806a95a72b4c56e4deb9e1a37761f78f189a9309047714bc7918210bc70449b38ae6175a287c1af1ad6143c4d98bc708b62f8a22fc7e508bd2b3e2ff824d159d35162b585ff22ca13ca38dc56b00a21c6c6b145418bca1502691cf8307de3e3a660c4931a4d32de9fa807d086511664cc84591659066e0e481c10335328e47486fa97b7174465b81f896e71b7c9e09210865f0cbc2dd4b4797b64092504ce031ad60d0c62f49d39412274a597cb2f15e32bac578451da10a420483d90530a3a41fa481d26b13c611d225fc1d10dd2003c4f584d107ee12fa376d36106fe44cc1bd86ed001e328c48182cd294e24046294903a6c20df41bf837b211a27a46918d451a02314c5b98b468ddb2bbc3768069267617d41ef837f22660dec0469333001a01dc99e803d1982240c5b986771afd240e0468ddc8ddb1bb437480451206003c0678f671a923974035810f00b2162426f84e7288e18bc6f093229207130c5598deb06fe44cc559808d00ee00349b08a5f1bba0ab4846837f06f6328c4818c52a11b4d840e5837b0322233a6f5c4c31bd5375e6eb8e0c9ecf0114af54f63966e09d44cc4149807605222e2c56d0b892ac67b38ab082ef3d8c0bb4081810242328a0c44707f9099e2268267089d44fea258434a273009497080eca25b103439f5123838e072c18a4e539ca609341258e4aa243146c2424e539ff609247294cf5806a08fc67a41418282287a88cca8f14cd44562ff8f8ea21700d412693672789441684d8d632145440e01a8c669a6f408c7408f8f29c242da32fc5510a8e354469b46038f72478a296c0a30b721be42ee83370cea14b432f86028a5b19d437c931f109a1a621bac3750a593f062b189070461310e7e0848d1d91176e36f8c4323b514b633d852d0bb5344e0c98bc0841315bc11f803505760ce43b182088c3f187c25c4c2d804a005c116878c9627010c02c83f700d51dd62ba93308ee7095c10c43998ad60e6409f40cb8196)) (q (ReplayFast.packedGroup 6 0x15060068540927300346184087801a021a482c00d2231240e006890291fb003473041e1801a0782377c00d0ddd23ce0068a22821300340844723801a1c8a30fc00d0c3d23ae0068f2483af00340eb48d3801a4022107c00d041d22b600689cc91470034817489d801a3102096c00d0259210e0068db88fe30034705417d801a05f223fc00d08fd1fb600688fc8fd30034451476d801a36823a6c00d1aed1d2e00688ea8e7300346524183801a060a39ac00d14811c560068d288ddb003449c46eb801a34ea2d7c00d0b5d1ba60068d208dcf003452246e1801a322a36dc00d11a51b660068a66862b003418a46cd801a30aa360c00d11591aa600686a88abb00342ae46bd801a241234cc00d1139034600680d08cff003439a402b801a00aa30ec00d0e29088600682208aab00342aa461b801a1baa308c00d0dcd084600682108c1f0034366460d801a1b822fec00d0db1177e006861c8a6f00343604533801a19fa297c00d0bf914ae006853689f7003429944f9801a14ba276c00d0a551206006848088eb003423a44d3801a23ca1ddc00d07750e6e006839a83b300340ec44cd8d92317a262c997098a134c2668bce898b1314512443989f210e2271c00d02f231b40c2802a897f14a42128d4c82732a0c4fa813917a511be4f0858d13bd0f6615882bf1dee3bac1f28eec87af0ac415f8ef687032b4417c89d6809f15bc027437f958e2b2467c8aca86fb0fc4555404d83ca01321bdc00d270e0314370433b84c6295a19cc6290c62158a196c1b50bbd0c0e00c829b17290abe5238e9e851b0c04a10428b89160d3a144ca6b06d5093e97f821904cd072e78c823b1e1a093c1fb8f0f07be072c78d85ff1d7a34e49dd8e1d104210843f484ed1e21093e11d93491e1908ee6ee8ebd1da6072c78d8f19042b17fc60741d184824f620e5c00d1e323af42b581cb1c3a00d410a83df049e3c3411d83ab14be2ae477d87c1047e0ac48a28edd0ae634a47748ded0c321aac0e88918849f08541ef8ebd0396387401a8f1907ee107c7878f111df61c6c7694215aaca085411dcf0d1d7a072c70e80351e3217d46f586771da5085677d800d1e1a3af40e58e1d006a3c642b581a51bd60eac52f8ab90f8208fc8a28edd0ae634a42d48ded0806158c35581d18af23b4c38a82251e1e0bb44b141cb885e109c7888f191d7a15ac2168f0d1bd600f41d587c1228a1f340e581d11dba4e0c66c8bff087a10fc787805907b24bd42bc84ab1df633b478a41d1819e3c649778ed304ae266c0258214839710b46f58f191d7a15ac786803d07561f0c38887cb0ed21f043e69145084e00fc77d823b055a0ac42b98ee90c32072c97789191da6095c2bc93e90739072e78881a51dba4e0c66c84e917fe10fc42e91b51e1e0f3c1e687b912cd070e22d8cd883330cec54c8b1b06822942097c2bb055e0af475c411183be05d43a5874d0e821cc47ea8136812f1af434c4093a17a43841828f9a801b003436d86e92682024c2688c80812700341fd86db0dd24d0425f407780b24b02007c571006e44ac182876310522ec4962400d801e003409786ed1871003603b800f197e2bbc0498c7f171e34f46af82d305620034706824d06fe0b34549400d801e2bbc0498c7f1abe01dc5c78d3d05a6003465f82b1146e1d7c8a289631b8201643b387c90e4e00dc9c981d103860e0427d8d1d00e208fc3d7809707be031c9604093801e01dc65f800d03a20df40e1838106f6024c27d8d5f1a3a0afc038823f27de21dc700815f232d024e0068037001e01dc65f8bfd064a2bbc7068dd7049a024c69e82b901ae11bc30d93ef24421d7c37a87890c1e357c8ec82d3109a1db414682890bba183498f400f801e072c0078c97001a04445e68d648223003c64b8077001a07440e1838109f6340411f951e81270df41bf93d4801f0664127800d055a044401b8aef0afe33b4007856900ee0b341648c4519260b4c1458093194e0f94a0d8962812700341fc809309c50a2e577857f001a196c1f782248127127c2558cb10e7218443f88092849f00340cc82ad0fd908962b4929a83330dfc1bd814a80ef01dc9ad8199001a357c64b8c53007a33dc3b387c9119a072e09786ed182906669c98077001a0df40e181cb06f6093c6bf8d1d197e08f401e912b0ebe1d9c3c487c905164dc46f48225108602347008c0d0d6631fc0cc849306590a2e15d8d1d15de34f479b82d30606150c145424f849e031c006811115de15fc99d85f51125093e03b85b70222093c006833906fe0dec4c5433986fe0dec03483ef1b9d093e0468bc107ad01de19c8077011a093c5e08cc4849f093c1268c9a80ef01dc09786ed1832092c61f43398222003401b833914fe331467b87670f9223362b488cc94ff0ce4006837d070229fc2cd859f046a32345e6c3ef060929fe0068037067215a46e44339801a0df41c08d7f1c1a15b465f803d049644ac3b18111011a0ce453f8d1c82230444376812e9783092461e8d84976311748c54b8f86fa0dfc16392ba96f315cc44588fb0aa92c9e25593a695b3503c1d585691f1d0916122824b047a3b92122cecd048a3ada2f3c7050bcd2a6e54d9556926724cc22747778b42471c3bb8da290cb15a44324acfa3be0864496cd4b12592a6e54d824b1fa52a6e7af82451f2505a60b48a508d8b) (q (ReplayFast.packedGroup 6 0x305447d85770a4b145c21844558c320b240628a3f05510f0635786a70ab6245468f40c58c3200ac1e0836106c61adc1ad8bf905520a9401280210246115429286eb018a305460b95a10b1114961e0835b08aa18641b182a9004a1adc5fc802b0a4a1626943841a8a4b0f041b0835b181a18641b186b71d1e07045fc82a9004a115428e91df04d209e435788608a3b18640fe843b242215dc48540c584ca03146df44558c320f041b1835b054a0aa409182e707820d6c30c836305520094152812308aa1bac26086b703fa289c2bb8430898309841194455878218641b186b7005649ba1e0c619067618c41e082a9054a048c293926b05cd0c76261831c818b179406243c1a4e20cec2bb86310a9200ac30c81fd25ca4a2c22a822d07820a9c8d189e90032397480d89031a690f062a38ccd25b233248f484e1178243946418971143a32d44b0824b078111569388c6b20790cee30c81fd067623ec87a433b8a4e00ac4d1833b162e068219dc0a924d600ac30c8279067610842928451162e45343118c3705ce0fdc47284c109c206bc4808c5f2106230c1258f8a867709e405480a113c649ac015861903fa10c419d82cb121a230422a91df0bde158c2078901174e317a22ac1fd24e20a5c8fd802f00b2162219dc02b25ad07c635986ab0d461ad42b98153073608840f881a10676186460689071bf2479413c433b86761ad43599313034a243a19dc6a30d56054c35a822108aa1a8c355815307361ad42b9822106761e4c35981f1225e44c401589070be218a492e826b13d2346c8108c5e83e31a8c3558153073608842b986b50d6600ac348815f084e029c21680a10152363493881f10c1e4b945ca82792b42241c31489e90a3a44dc68d460f8c32241c22accdf04f107c635186ab02a60e6c1108573084e149405386b50d66185c9918907118209e40f5945882a707c435986b50ca644bc2e986130dca06942b986a3005617345688def09c2054c20f84530c1d054e01586b50d66194c2b981a50b9a37bc27086130d462b444bb81f1225e054c2e986e508aa4b947ae41f18d661ad432981a103e2184c37281a50d4607a40cf85cd15a258340348b4f156610ca329c0a7085a109c2e986130dca1ad40d285730d4600ac2e68ad11bde1134270860f87fa4c720f8c6130d6a06943598525227a41243299273084e06820a9c02b0d6a06942b985cd1bde27aa015c62b00561a8c35a81a502a61724323822082a700ac35a81a50d461bfc0a9818b83e20e6a0a9c02b0d6a069435986250c5618b4483891525ce07a4053903d2626383c0a7815300921b0a0bfc275003623ea015c62b0c4a00ac3728bcd0c5a403a015c62d0b5a1a9c0c5818702f64e1c37f8c150ab60d6c315802b0c96238c3078647039e16d413085fc805716b41b0835b0d4e1adc0bf8c1503161bfc3168c170ab6477c015843b156601a4223cc5f02962d62015c17b030e192c2c0844700561af22c0d60d14fd062e0c5862d0b5a305460b835b06c2160403495a11a3516067238863017228e20c5c17f179a16b435386ff0c5a305460b835b0ab64c9c32583610316255c5ee814b1b6e17fc490418b86b64c9c1b090751ae217fc50187ac82ff2f342d686b70d4e0d6c1b083250c4a18ac31686ff0d2206440c5817f1832095c4838581182a156c323864b0c922ec4993859b04da00fc2768027005e078c03589b50dde23cc08a91df08622c4cad08d1b1c0630a483a8d710bfe2ddc5019096985306bc5ee91e7195a37fc3db80f9259930665d892e8979b16b435386250c5615546ec890725ce033c5e6490784ae16044834bcd8b5a1adc999843a829f005c0a7471d84c653622d6c6ff0b5a149c85445ad8e3a40f4481871d25ca0694315862d08e616b429389e3225e10ec55980692bda3ce2481c52724d51c760d2862b0dfe1c740c986bb120605e431685db17991c7638e80cf0a4e278c460826917624b9a38ec1a50c56338c2a885271205028e051871c8f3b028c3ce48138146204a3a9c0a30ea506ee05181ba9033028c40c48178146205a60ac6af0d4e0e6a479c01b0aa2152494385b511e61c842108cee946b28d4390895697ff3f3424d8ecc97fb18a4318890a97f72644566845d15c92f9e02b92c097b742d42ff90b2979b4e1c020928900d6037c3914bc199924e02304c41f0c112ec6308870504ea006c312862b11f618224b3c6a312cd184613a801b0c222e3e2e5888a8c232e3c13a801b0e0a19ac308896703f22f6c2ed9600971f19ac5bcc61504412c6e1a1918c89a7134c26f4b0d86be4712577c24b1a8d2b462b986ab0b9a18742b142118c9619b410884c0959752fc2aa8b6095931acc2aa8c4c95571ad46c84a9387e215a41d6476f80ae01543b749498e222522404c6911bd91466404851895070afc9f74a7fa5fe09e2535c24b047a517a533cf1d07d63c9a52dca2117f629f252bc02f08f621fa2a6c5ff0a9927fe52b89ff05d227ba52bc2f505de2c32522ce531c5d290656786c89447310c24484971d89003693585890019260652d8980848f384c123824d1d6d27d679f8e27049a3b1a4f0c5ef04f1277e07a8145012249f23bbcedb1e0e3c0c70d87771e01273676d823f1c3517be2f7826893170d1c07a81ca91ff3b2c01d8fac801b003447f4967801a2de23aec00d0eb9) (ReplayFast.packedGroup 6 0x1ddc80f938309d21eb42fa86010426095c13c8cf7047a08742179083134242b41a983550a75084e8bb803d15b21f043e68cd9088242bc2d0938300ea1f0c388914522ae2074115823d0cf63fa41ce857f15721e7410947ada2ee42bc3c3cc0f1fd11dde3a68e7d0ecb124416f917522ee42bc7f48c0f0bea07c46f6474da2ee00f456c87cb0ed21ca48578569011a33d480f85a91fd2303c66185f508ca316a248d0af018e033c7c58e7d092215ac25e901f047e01c422b908f22ee1d92248cf8b019e39f401a80c7215e42c42b385ff167a315c84f826d258a124239cc711105245942e044918432407a1d0ca79074212420bdc17b030e076229bc22f04f1091e1238e131d9a08fc772438987124f12189c39b062614da38ec4b11be919962a393808caf09044c34653a78a49846a2453f8e2a1aac2978ad0898355fc5b78cda87cb06bc26a9300813f027c03e807913c10c6651f85c70f190c4645d88b2856b0c6411c42158f0e20620fdc3e50ced03460688e1b056a3bf421682b51dfa15dc15a8efd1e12034470d8421085608548ee40d19d760ad477e80d11e163c242b385ff278a13cc3b0853f03f633c215acf0901a23c2c75d81231da108567858f01086208541fb8efe842b17fc2ce83df087e1f9c3e88811001657cc20341fb9e120fcc9998f0482470fbc10a40ff8d560e6a068cf0902463b6c07f8efd1d760fbc52f823f047a386c77d80cf0a3a0344768412381fe3bf475d81fb097a16a40918efb1e120fbc55c8a5f055a0ad412485731dce386c01f807d19aa3b44a8180d11cb9048e7688ebb01fe3bf4091803d1e1219dc2fa8b5082470fbc78440ff808603fc1ef958481ff3aec784856b0622559403483f707f6048c7828eff1d7610a4216841f1e0e386c78080ff047e10fc1038edb055a093c4d68bbf0122122453d8f0303e22212188d5651d763c242b58123198610b470d412387ee3bfc3af870f083e3c046b18ed081a33c2475d803d0afe0f7ca0788991572297c11287c10f8e17d43879145101a034478283f91dfe358c6de8f0104ae109c10c89cc81a3196c1568d0b0f1625ec7838efb0d2212541a3851e816b0c3c671807d160e156426082a906221d3400c812301a202d230dc61b0ca6271232ad17f07ba161c171415385d22742011c02b0cca149c01180a90142029c00d88ef02a61954935812b05c1195605480a11235054e00d89771235008e332871d0dca195c32a815312ee008c00d806907b61c8eb06812882a719940a9871d0a4e1b9436a87e908751c7633281530a4e1c7417381bf029d1c76332852705ce246c020937e82a7149c1b1958f02a6049c48480a122620b9a0a9c15324d51b2e35286ad07351996972890085b7050c10e82da8b9f173c2e4855312cd0d2e2dc8fbe812f1bd41a5883f012e199442a86cb2a690d2e37a883310a60d2a377cbab23211af62e6801c8d5f09ac10c465381ee03ec4f6461b81ee03e4528460f80aa015c3f8417182e2185ca3e4609a84e2f9c9608055125115ee13a801b0d6114ee4c48d7d13751476a13803f133650d440384ec88b3247c30d438187022a6222ac459165101ce039909119a214ec9d5437f8e3a14dc01284c10e710cf634b8ba705bf01f4967429b8c4624c213ec0f5067a072a095c609025507f614d863882571864164812b03fa18ac13e829b8c9a403a13ec1fd0c5600ac35b86a70d6a04ac30c82c906221abc8999425264e0a9c8d1906b0eb60c3c00c802111a6453413e8e5d0536290c334914906fd0a6e068923284fb07f431586b70d4e1ad430c82c9054e00648a693270d5e008409591a3284a1d6c469830f22660c4413e89db0536265c0688a3a85370b2430c8e5d054d07f609582c90c3207f4993835509a253ec31c41fd8256186416483110d6e1ad428e81fd182a0b7c1e085770906044c39180c508aa2f4416c84cb090615248ba829b0af6290c5638a9901f60dfa2bdd233061e4f6c8ff838f0e990a6e4b08e9d1942452415f816714a615ec52141fd8d6a07f414d45258ed64eea0fec2710a4a04ac164861903fa04a4485857721ca24ec4b845259c2a147609582c90d6e1abc35386190cae45cc95c8c1501de217430e9287090a4864222851d04ea09b42f9451d85921adc30c86b50c7215dc292412b8c12139c304851d0256137a304c0690d6a0a6a292c4550875147635a829b0a3a0b2430c85250d6a1adc31c85ef8aee10ea28ec2c9264e186415385250d6a0c3c2f78b59004a0d6c18086b720d6468c89986a70aaa19a428e87768bdf0b2499383550d5e186415380212346509435381fd13d218ac2aa890b00d21fb2292c6190592509418886b501a2115214dc29b08aa1adc21d43c18c320b2431c429b88aa0b2435b861903fa15dc14d82a9054a2fe40128639078210da223c9c913860bdc4df429b8aee186416481fd053623ec2bb95ed0c710a6e164852505360d54187857708aa1a9c0fe85ef182a068c2da840f088d17be30c83550aee07f485345258c3215dc22a86b70d5e07f421b852511f61822292c61906aa15dc0fe90a70c320b2415385770d5e1a9c0fe855b250e25ba0b7c16f004d115616486af0d4e031430c845506aa28fc153858904f205bc2928577004e53ba292c0c5147e4fb435b81fd0a49162630c80c5147e4fb435b81fd182e)))) (q (q (ReplayFast.packedGroup 6 0x1f34387857d072e159c744888f0b3a0b742a240618f56209a006c0eb2692018421086850a0a010c1fb806907be00340c286ef048207f2377c4b10e3a17fcaf941fda05240ac2ff843f03f906160d291fd00fa05e40c28889005e235413083ba8d0b16b4282853726920fdc1ef8fa12112432c749856b0cc2283c210881b21a61c3c6b18ffa8b5b141429b80eb26920fdc1ef80430b5a3e8484490cb006a19842be8ccb056202cc83445ad811a141429b934907ee0f7c2b385ff001a1b2434b824d17ea19842be858f103645147a5846d1b7a1dcc7cb4505a1ce1414a92800c8a0b4d248438f9f008603ac034842b0842018c7d890e3034a02840118179111220ec636850520ce0ac41f641cd8912073229bd34907ee0fec1ef90df21c235cc863953d084216440fed3bb0fce207a075c1cb26920fdc1fd8069008606940fe85770b5a03ac29084290856107422786850a6e1bbc30c86392a7a123463781ae8ddf4d241fb80eb08520fec2bb841d085607f42d685210d0a14dc0e582cf0eca2cc424687df00191a162bb94a50c460b3a075d34907f60fdc02181fd0aee16b40d280eb089e107c210926b0dde53044f5953c889f338422786170c323712075c043269207f41fd868507ee072c2bb85ad00d21dac216926b0dde03ac19d82cf0eca346a377c5770b5a0694a5282cf0c46120c34092b329511a162bb92910b5b1cdc31b41fda6920fdc1fd81a5151e07f42d6842d083e11345c7876a8b5b4d241fb81cb07f607f4021857723b62a3c03495ed0d0a108422686ef0b5a489c6ff850f210a04cc86e4685951e57b432d83df034a068421b876b25fe114c72c8685081e07240e7864718ee2bec807856302720ab410c857921c63e746178e108ed706840e586ef80d21e1a0fed34907f62a3c0e583f700d210a4215841d2bda11340fe8523031e3584a698537035e1234a9e41fd8852072c006934907ee0fec547841d089a10a4af68069067a1bbc0fe46d98db2175a0fec42b0fbd03ae0348df1217e06ba006d34907ee0fec0348043076203ac2a981c50ed62fbc00686e513c6149c290878b11ca072c05981fc801b37ec2a981a5183e00344f5842b2a791e2e0d2891312161e1e0d787779be203dc6ff476b870a0716547838681d703ac059876b1f3e421c8738ff92192419c2b782b105a607123b5c1fd07be1ddc7d08f811e963e547b7856704b60b4c3b5477783fa0f7c3bb8ff31fc63f742be8661056238423bbc1fd07be06943bb82ad265e11cc43889568eef15fc38f8e110ec219843889089277641f20fec2131fee431c86f90e11f3641940fe93bb18e20ac41698543103600148a140eb876206940e580eb055a0b3c30c85630b3607f415294a707be196c54795ed0f0e1bbe0998dfe8a6f1bbc74542a5881e33820fed0c721be4eb487040eb83960ec41ef81a50eee196c54791db2bda07f43c5879d0eca186415285630a6e03aa3cec14b0f0d1e2e3ee866883fb2d240fe47879f02421c2ec8fe28eef18e430c876515411bbe86d90d9218a3e64866824d0ddd0e667498e911ce615ac1ef877707f60fdc7468e870cc217fc1cc8a4b0396127c25092731d151dde1ef8a5f1d091d960e58a5d057e0acc7b745018a021d945b68fce8ecb092c604475385921864095863a8e9b04cc457467b809202ca20cc24d168509763a9878304b900769e792ff0d6a07c435586b30baa173400d8a7f23d606fc0e08453089e335c2f6801d17fa107c2138419021a19ecb0484e1099624ec67f8a768cf734fc0f8810d037a06fc63b8cc88c37259459c40ff8d4603fa300c3f104b64a645494491837e073c89889388553009461682a888c711745d744419a8211744ce89a705de26121cfc61b14310d066f88c5f0682380a1c4c21318420fcc84942678cd20434068422b821a19a464180d0842742bc133908f045642bc7f4857f0712099c847917704263e2c6dd803d181e2ae4112845b055a196c1cf878b18b50e7e133908f22ee503c3e087cd084e1d9484f8cd9203d0e262fa8267211e42bc8bb87871f15099e7c582670bea45d41c48421213e477499283df0882425a1c4d0af22ea39f41c490b1076a0fdc69c90968713010c8ba914d04ce00d4857856b07120fdc84b857d072e0f7c2fa8cc904de164c06a92e11fd2206c6fe901e8713099c2fa8491215e509c58983df212e15f47c5856b0b26206c387839f07123fa46b1841f213d0e7e7c58fe909222c4c84b942707be099c2fa90af0ad6502440d88230e1e1da46b18cc322f50e2659e807d073d099e8ba8043229a124485783df07ee425c1338c5f071242c459e85ff0842427c220c43f0fce3fa43e88d62871312441338c5f1f1610b473e8c5b047e2d4480f426787ee093c80f82671f160e7c11f842d1cf9099e1fb824f203e425c1ef82672162107c84f8bc51fd1099e9d790ae842742bc109908f07123e2c2b5841f213e10b473e886d0426423c0219175229a0e247c584910426423c2168e7d047e407c20f909f07ee425c133843f13590e26109908f0712108484f90af216217fc8ba8fe923ba4c941ef8463212d0e267c590af216217fc2b384911cfa2cf44c984f307124b142cd806d180a407a109d0af042608ae8588f8b02463fa2109cf8b007a45dc24890af15b21f043e587cd0ed21d3473e8427213e) (ReplayFast.packedGroup 6 0x27040a6887307c214621dcc3b911a209e2367c3df00e5146661d83ef16fd0ee6139814d11a20f7c9a78bfb049e2eb41dc839112760f7c61a86e6829b23441ef860911ae14641ef88d1029a09e497f8072829b0f7c49d88d10a32509c01f80ab003607ac5fd934f049e270447e8e472b3e0d7436b86cf1cb229ac3c3814c8a330f7c468860911ae23f428c87050c2221846e8845491af345c46b48fd91a20f7c47e851d0d9d23f616089c091af3c741f48f2691a30f7c13a807304ea58342f685e911a214642b984650d7b175c0d286bc91a3583437280cf29920f7c138824f175a0e644c6489591ae234417788948a330f7c273893a8503036427582810a3123ee3ef8ce317c9048672e92c111fa04820ecc1d909f6448238dc3e90e3523ce067892891cb0d1c0e548e393d6084a3fec5730ffa175a46ac3571071230e1798e54917709ac57e48af8c8e19ba456c371048e126c06d478b8ad61e2a451d22928b64892447c6a50a512216023876b11960c8a438c0ef059d204e41f881288b3006c22c486f8aa22c2a436c4d515f91f4e0128e6686e31f4c1b88241049a398a431c88b1b21205e417881690bb1f6445580da9087104421a409381263a32419c3ef0ced207613a801b0e0a184463447f1824e24223f6c32524962aea282c505250d15ee2f2857a83a315bc0e846498c9219ba25ac0e909691c7600b871c8a0724fc28140c583e20312181c02506051f9e2bb94a48fa306f44e547a3839e1e8a1e5c02107951eb664f8dc288bf0fa422f47ab9b3e210a3a5c56922e1197e45681d88b47168c3a540878aae197a041c083010d04d617a81348f4706fc451479d85220b82309c61316f114ee29d83a308ba55f23c5ccdd0f511e1e3598b6f0e2a2b223b9d1151f2112d625a896d2b311dbe297904887b30f644b041d791d6075a3b5c07d29dd1c76012807d0f190bde6888a3305ee27da38bc60116111a3e34a800c8c03084c24c80d08bdf0344160908884770afc15d823a830b00fc16f8cd30ede06122d7c5690c0116464ae8e9c8a8b2e8c68889f305ee28c21c3c9c905ea29c21b8ceb1047e413a184c52f050d0abe1d883fc850b192468241e9aa02006c499418b8dfe062a0dcc37103d206e41fd83c5006201a400d83f9050a0c2408292ff055e114c0e095ed223e1c5c13c437183d206e41fc806907f60abc22683090b4e01a400d838703510c261e281e9037204341fc806907f6006c157844d0cda00ac2aa85050a5e1f8c2b18d4f081a01a408683f925fe0c2434742af878a00c400d82850bca17a42f68915136606a408682af089210d2157c0df02fa10ea142c4a1021d06e60f4806300d2006c1e28031055e0a1408693d7021e00ac48f8a8f23b619fcaf68371242614ac06181b90cde17bc0d143718fba0c7cad04285855e07a4034801b0c5e06a414286471e250abe0f48063078a00c41b88cc91112038428282cd23b60c7c2f485590aa201a41578d952b410abe2f485590a9201a400d87070726070415784528a0b043401580fc83d30f1401881e90a0914de2a385530c92403a0f4c537078a00c405c81e90a8a2a3c02c8771059a164406989388b2306942088c6c8a6f0f140188537017216440f4c10d03d218322c8c537078a15145a2866d0c4e18bc16681a51b0616bc6ea81a88a8b02e4313862f059a069466b4537878a00c4282c01b00d6397402c938709430a1472c43c5927e140c1e293330ddd0f16261893f0a061dcc01883c5085201a42bb91db0ed60fdc282801b083e14dc2af8545144612845e7455f8c2e25ca29bc891190a37b404543c5927e140c3b985770ed614dc1fb85050afa01a400d83df0002196c2c8871d0ace17fc30b858f0abe206c38783c5093e2f723b5c76b0ee724fc9a485028ed700e401a84c3127e140c000865b07be01a41fb801b1c422a3c715857d0aee15ac2ca881b0e1e0f148a9849f094210fc7128e230c2e534c20983870ac51c7600085370a8a164428284a10ace17fc2be939107891bbea8b803914e51a161a2836f001916c61fb93808b5b15dc30c817e8b2339140198ecc8a8b3b140198e3c8a6f3b2c0198e428a0b38ec0198ec08a07339471c80331d7d0b6e3bf87a305b512c61a88cba803f193448d4015803e005440380cf286a13b21ccc0b9024e019496c891b08223a9215ac5b105690e36273821285bb1bdc5ef8d0c83fb55ac1c6823d04923992075cc17230501ce094931c801b03ac006841f269210a421683f707f60f7c021807303fa107c21683df05ba3a4471b8e731d0e3a24725856b1ac6456c12d42dd885a124420f83df05ba4324ab590d1087e093c50f8141177e13246b08bc285bb107c16e8f811f2a12c47a587f505a20b4c8998f6e85bb107c216856b006a0b7483e907f18a23f8c21f8d63049e1c3c50f8bbf1036135450742dd883e198416e839d2956206c15682b10e1e4f5c82f8d6320c10b767f99473056219ec7ee41fd8426431c86f8e8d219e3e6c01a871b1fed01ce0398a8f23b611342488d6112ae49cc86e90cf0b224354281886e80e701a40d28073294e27946cf90dd219e164486a8c6315a613ac2e9801d15ad01ce0af94a71d1a433c2c88f9b006a01ca006c53701d64d241fb83df008614142d68685001a38dc73981f30cc20e640fe80b3148107f674393bb1036)) (q (ReplayFast.packedGroup 6 0x14bc05385cf050d029e3038605014d03962e7867e814f0ab43f440339efa03940538f71085a38cc0198f6d097a008c7ac86b513a21b147b740e5814e3dc42168e330066107c2bc81f10d6a27447b78a431be2090c2288b151eb1029e01986b31ef617542e6856901ca0f7c034801b02d2158c30b8f77091e0e9c05384030f82109c7ac87cd191e3dd20b4c1690cb600cc35581f10d46039403485790c3a007405388692af20eba0b4c03303e2039403483df1e8e24cc01b81a71f6238ca072c033014e0fbc0f886b51ede21a401986b31ef63db475c9579139605a2053c3a500661ad471980330d663dec0d28f6f02d61a8c0f88a4304863d6420186e3162a10cc568892c806715e47b68573006638cc2168427085e37b47b88f751ef63d641f7854f16de55fc05380e5191e33649c18f77087a10fc2748f732646121c75c81a71ef2126c330813309b103961f785691ef63dd43ed87cd0f9e1f041d5888d164a00c40d38f73091e03947bb40a78af200cc719842d1ee20fbcabf85690ae637b47ac84271eea029c14087cd0f820eac64381a68503336421e843f28463dca053c5790ae600cc719842d1ee20fbc2eb8ded1ede459c53280a70c120b3c6c84033806610a47b888cd0f861c441f785690ae615e47b694bf0f0e3de412d8f4680670a040198eb9011a15cc2bc8433156601245b08d91297e37b43cc82cd1eb215542488f6f1ef20a3c3ad824312ad0a062b98579050100ce2b9857900660a062d385d680670a041f4808d08663dc41f780330ae615e47b694bf0f0e3de43308133093213621f4c57326490a067b983e90afa0e5c01985730af20a049998f71119a08943e0865b26ee37b47bb8f591e8e03646fe4281806615cc2bc8f7913be10a420f89cd1ef63dd424b82811eee4ddc9a4806902d9277e7b68f791ee212642d78f4693a31acc35a8f7b02d63dba2bcc5790eea09d400d85d10b963db43288273111624022bcc9d11c66181c3028f710ad223341f787c30e2217d42c9857913b714bc0fc49d18ba6181430386111139273621684291c66059c7bd49cb825e1ad47b749c98f220c32132c63b04ca14ba4e2cfb71ed22f147aa46a9ac1a29d40a641838d52060c29449c3821a03444e0c78114b526fe26584e5042526b655082f513b922de10d8252887313fc21c48b39ad22f620b8c64b02e10c464598311116d268e06282cb0c6d266e08589e518aa1382309c5750c66184c5b040e581ca366c8f4428f834a4c8c9398d4b2566249ca00808a837709c40dd40dd81ba0a3a0c2c0cf0309265e65184e0930f0b344c34993858e4f5a4c3c6b5088e18da4bbc5ad2bd925ce6c58fa685af0b5c1b549158d2e19842804909958a4262476c7150ae62b2a45dd2ef1ba5218e4768f90908f0afc1588ef88fc71ad433f463980362ff429f801c888f03f44314387949e111c17c83868c3f18e494386170c3d1e962ac86150c325062305c6810c151e169808dff05e62d9c5ad845b13391e06a7280f701f229522f9cff71fe2122c7fa45eb97ca31ac3ef45ab97ca4d2c3ef453d8ab2103c7e24471965e186a231c6ad0c6d091612281ca875f4c0468d8df11bfe03d448443a187420342195c24f116109ee9bb84e117e2328a106c03508e105b60dd827b135e2f5422d95a1177d050e53e8bd5037609ec5be832b08c60ebc5988b93041a1eec3a78143135e079c0b680f51441118e0dd8462875f378c56e427b837609ec1d7846388c618b45ec446394fa26bc5ea8add129e116c5e98973177d0ebe0dd8b9300562f641d7834315b90ebe0dd89af1726079c5ea91e704f6211c0d789af00362b743d9877f03ce0ebc10d824f23860f2457e822f03510ebe1ab92712b2617ac5ec86710dbe36241a5850d2b1d09ee0dd8279035e09ec42380c30be209a41168303999a332213dc84704f62f3cacd81ae84f728845ae8bd503762e4c37e8b3105ea0ebc3db879b256a09ec5ea8b930dfa26bc29e8451081a2f4c56e830314fa1e4c5ec85b90ce630ca181c2f513bd06ee45d878114fa06ec4d78bd506062f643838add129e2f4c29e845d081a2ebc2318b7d06a20e4c62c81bf10bd118e56e834d028619d44bb43038c5a06ee4d78a210f022454231810d14421c1c5ea8a7d166203d406882eb16ba09ac57e81bb23861c6465e81bf09060e4c56e821d16fa0d545ec894f17a644b429e41bb9662043453e8a2101ea03441758b5d04d62bf405783790c9a2f3c08c87070f0a06ec0a1814516fa2f4c18191a5274e1cfc3d285ab0fc610342f94463935e2f544bc84628f0326bc5ea8add0e0e09ac3ee880125ca2bf41928b7d17b219d410e91c30f0220bc43a4977935e4a9c56e4973a31209e24b7c681161925b61e3840d2541241e317890685ab0b548c649679d5638fc6678e4e92cb4fb44cd495d834603fa49fc7b9064124ce2bf822491a701644694931989e311c288912492531a4431b491583ba2c8a081c0d50205242617c80d092071c2443048fd8a2e535a443c043110d235e17c8212915f1c1c457460f8592473a16fc0cf05bd028e08b80a28a331454048948c87c34da422e89868773183c96042118a9215642d38ce0829b0f7c49d88d1029a4bfc72e83b90bca114c0e78c2709be0844273414d8d9e09bc0a688d107be0f8410c942725c210d21f0c3df11a2) (q (ReplayFast.packedGroup 6 0x446c4a490fc868309d4139803105e22404a13802d0086305c48d42f180620e340eb8275038e1474018826f284e00b4441930316b208cc10c87d1096213b4a24843483af09d40e3851d006209cc72e9427005a0ab40eb82f126062d646c68c0521ea284a178c275006200b472e8273038e14741c681d7855a27a464192d909ca132c91989f5057e0acc2358f78838f00c413a826f04e63974a13802d038e075c156950325b2139426589bf19061f7c2f5803f0156008c50941d78062134413a827300620bc45c694271cba071c0eb826f003600b460b8901121a4b6441c82e7007e010c2728233031e053440a8973167e1b2c5c442f180620bc4981838c85e300c413a9427005a2e9c6c68c0521ea2fc20ebc273005a371c4df8aa125b22e9c15385591809071e0188273059e05a46e3827504de509c0168aa1067a40d45d3403184ea3974a13802d0e0a00c401f8609103a147460b886112361154a818168806300b40758031167e57b2075c02d01d500c626f82750e0a09bc72e94270036192c96c819905e2220463a8031038e075c0fd83090a8221ca184c02d128507ee01681fb16d10bc60168aa5087200b42aa85410bc2376449542d5864a2e241a28867133e13d49af428f81b60fbc5b441fb805a17d406d87d903f60c42144c02d10c10a165b4923307d61f62140c0db07e22da212ec0db16d248cc1888247093216ba121c02d04ea36649bc42218036249491393ec83db15dc1e041998e0a4d02089c29106b20b3a05fc37904b902762b9802d0d6a2d44abf82888117022cab2808b013a1ad40f886ab005a053405f801d263902fe63d952d021a0e7c0cc81ca81171ad40d286a303e21acc0168069003a022c033806303da02fc3168c5f1bfe37c40d78d1b01ee239205fc6b303e21a8c35a81a5013a01a4016801d01161734033806303da02fc2a983852af2018c03381a50442182c28d811301de3322110c06300ce1e541108cc9055632dc0ea4221804a1d120f6c9e523ae21a443f86c2817f01a435a81a503e200b419c810d075d027604e83fd011701a4016808a813b02749a4814c813b1ad40d285cd0d4600b43558905044202fc04e87fd0db60bc44df40bf805a07b498e409d8d6a06940168243013a02fc19c4243834a187c4b889be84431ad40d285cd005a1aac482801d2c1a31ec268809d12e2084a016c28100590806239837a805b00b413a82010442080413a801b0b96222c268402d805a05342e883b48443006c2e5888b042609cc5c642018c0a080401684e70e0a14bc69742018b96174413a801b0a2504be2be857f1ff9039662582010e3e00d474c402d850a0c24a1185870682088433882730c0e151c99885d30aa255b402c82752bce03945f794271cba3014016850d04ea078c121828f025d090e13a82d5025d00b6184827304ea18441ea85d30d8600b4167832504850c26184834107f2137a184cc650c0e0d042f283e904ea174c2d2801b113a06a418443e987f20e6c25788d286830a0413a801b0c0a181c1a086650ba6172c44586cc868315cc1a043bf9b52112a1a0c6050c0e174c6bd86cc851f2c6c439428785262d5c95f428185020a1614386070c3a176c30285d30ba21b32140c287050218144ac82851ad9088e1118a11173e54548b54223914e088c51642878c0e18144ed40e584ea006c07286070c0a174c2ae42818b9609d400d828107f6222a140c5d30c25066eab2808b8aea0a0404593250039022e04586d70dca10a4216841f0502317c1fb83fb26824c046ff83e50426008c17d82f90336380c68d91d704d60d7c6d4408b85021734214842d083e006c2ba808b01fe14fc33d895d003a1a6435a81f10c5a37bc0d78c5f147a00346f883fb068224c43cb8a9481170a0420f808b0ee2317c2e68429085a006c2ba83f707f61b640f8819b9be24c040d78dff0eee0ebc1f280d11e62389c7958cff05f6024421f835f1349022e04582810b9a10a4216841f003615d40e481cf033646dc31183f707f6113425d86d91be227ac3a98cfe850307e498e8b11011610a4140842d083e15d4a5f87991bda2fec956853b0ea6313a140c4290aea52fc0fc842d083e2c440cd8771263907e60fc957f0aea175ca5f841f00360a0429e85b108990a0621684290aea37b43cc94bf003606bc6b58c5f1be214545b08555189e1d4c4c3808a83f3107c2ba87990852489c6f685b71b222d84ad39593050e078c6b58a09056d076e27088e2814f11cc4cb408b8aea55941ef806903f2107c38a828f014e2d845b794bf1bda1554214842d011651d41fb855f0a1e317c0d78cb30eb2288c2468e291dc1022e0fc9565051e029c6c882cf064a01a41d9842d08521c542ba94bf16c215546f68281083e006c2db872101161c1c1e7892717e6252c0ed82b78a1e380c16e83bf0cea2e0a147d56503f201a414383f700390a1e034801b13660fdc10840a7aaca07e403480a7050d0a060fc956500d2029c1408287aaf2346a140d56503f201a46b541f9aaca01a400d85750c0a181c297828107ea0a1c309828503f10a1eabc85c912b90a06ab280690036172c2e9888b0c25090e2db918d025e078c1df412f90562eea053c243055a029c0978aab0ec9090e05382ad1b2207c408641698eca04be09780d105820adc7b640a784ea006c15686050c0e) (ReplayFast.packedGroup 6 0x2f40268ae4817b01dc1f78b71097a3072026c90108ae0e24261804d01790456094806902032ef41cc404d8b1a2b0c13a846f04ee1edc3a081e50b1a0fcc026922b155e4b6457040bd955a2b044ee817315cd01de74086f1097a36da03ac0cf12c9003e08090e7001a43047cf80751d220c1484380ab00ea003c03b81a102021404873800d21823a447cf823b0b7e02f2080c00d21823e7c84381150202072a08ac00d218201d47cf800f00ee049452f40bda1a200348608f9f001e20540a680770396421c15f82ff092643642558cfc815700348608f9f0156072c05e9087020308ec55c802d001a43047cf8815029a349c249849b21b2438c9c285850f0d02f600690c100ea3a4405581cb1f3e00f48738501087610d452180bd07be20540a680590832124c07d90d907c22c9c2558283096a40cc00c8a6c817b01d4873800d21823a441828f9e8157003486080751d223e7c007807701560c148734077801a01da055c075024a07ea03acf9f001a4304007803f054602f4873842721a201d4055842f0b8e01b48719033026e16841ef82c5087a10fc86483f921be12540d74075817a439c21390d1022a40cc2d08075001a4304843803f1f3e00f42b8800f034a10bc05090e3026e0f7c1d582c50f8210fc3e690c9191e01641fc90d9005e437c41d80d5039608ec0804115817a439c21382a3001a43047cf800f022a4bbc228934f033502f6107803f001a43047cf800f1806171c0c281cb017a124c24d849921b2438c86f86170a4606340c0875d0f46188c130865e8547083c01f800f005a439c60180150b8d083e01f800d001e07ec1ef93cb029907ee7cf800d14be43020cdd087027708ec55c40cd805a066a007c00d2182031c0678e91001e12f4819954b1f3d003e0678e9101a6033409d90c121ce10ec7cf8419001e072c249820f21b104ee7cf90c10ae2031c0678e91086a4b1425e9032826f109c016931d21a20034860843d08a24bbc81985a100ea04dcb009566826f0b147cf4125822a07f2007cf9f21ce140474881252066003c00690c0824b06147488f9f21ce4f142b78501006a35e48688219001a430421d830507be09b41dc41159f3e061401684bd0336430408a8ab900ef0f7c03b814c822b010401684bd033616a484381a5055a0ac48338d33226615cc2608cd500463cb205ec1b7210d023e00d803f0b8e24fa00ac08f002a03ac05e82731b8d02f6018808f01d6084c4f583d5294e00540168275182e045458987e70971023e139833b006200540168c1707f20fec1ef85f5011e10f42f295ef25fe114c12780bd00ce246c4f48e17174e1efc216819101a200ec1f488ab0f82356c7f6408f802a023c6e3808f09c200c419d83fb022b00b413a826f022a385ca4381250dd614d45d3408f84ea078c19d8031002a0fe41fd84c3005a1c1439085e7027628445cc8b930232023c09b80f9163d023e13a873d0e861dfc3988b91134e2bdc05893d10192086c046808f03f504ee018802d2bda376438287210676005409d8b3b145e2f843ea8bd8827700c4033802d0bce1c14390833b182e0fe41fd84c3002a09d41a189b10dee1edc3d987410efe0cfc09d8cad05ca0dec17a898513ce0a8c50f437b8bea2bb45968f63054702c4151922d043602341bd413b806200b42f387050e420fec2618275088604ec07c922b1665110e4c289e71c2e02bc0468f60867f2cc45108bcf05ea48aa19dc03109860054016833b0e0a1c84af68dd915d209cc5608443067e2a82221c6f7135a2b7c92089dc867709cc00a82751b96078c64184c306750f560168028802b00541d78d2d07aa10e6a53820687ab130c696827503c600541d784e125b2112c19dcac115ce110c3db883f0cce2ab200acd2d002a0ebc1ea8223a5b224020bbc50303f50056018843904260fec00a8105022b00c4016826f1992028470b401581a200c421c821307f20fec1ef82ad005a17d400a824f08d61efa00ac02d022a152400a8ba71bbe1a5a00ac02d006210e4109894307f60f541ab8015032e2d648ef8434802b0fec13a801b005a535c21d807f007e005452b841a822b00c421c8213005a305c1ea83f90bc64b641d78d2d04ea006c6f0833b059e0c941b1835717e24ddc31986fb288e188408a81770a1a23f49bf417783c6088c35f8455114e05dc517445583c628445cf88c316990cee016827519ce0b2419d443987aa4b641d78d2d120209bc018806309860f54016802904ea10e47da845488d710b401d8ab911563e3a22ac03100ce018c1ea8275003600b40508c17199231b44748c910dd621c221cc26f005a2d6434b8357046a0d8c1d78bf0885b00b46ce43e99aea1c921eac3af09c227ac6968213120223540168c1705c60a4c13788bd0b550ebe3828275003600b4634439f84262d649ee438d9efa39bc126907886f70f140fd41e183c240ec18a43599c5609347a14285850a4ccc5d64341861e0dfa178c12b0c6d075e01695ec838f00b45ac4031806213440188273038e075c103cc7d0425075e01884e6838f09d40e38609006200b45b28275038e18245f3803104de09cca13802d0466139c10987df02421e7448041c7806209d41399427005a17d40e3851d03ae0bc45c6890125b20d0427284cb151a140c63e9233180a15449c089610b22081c1268761220e))))) (q (q (q (ReplayFast.packedGroup 6 0x150602692c08a7f006c482453d809a53ba29dc01b1945146e0268b128a2f013481d41e3809a078a0eec04d03b913e60268e0289eb01346df44ed80362492275c01b1b1113a600d865089cb013472344df809a257a26cc04d1cb9051e026814689a7013441e44c58036396225ec01b0d6112ee00d8cb8897301346ff44b5803637ba258c04d11ed12ae0268a3e8923006c6f0448d8036291a243c01b19c111d602693ec88df01346b5446b80363492230c04d1a35115e0268df088ab006c66a444380361b1a216c01b1921107e00d86da8833006c5f9440b809a24ba201c04d13510fc602688ca8353006c0d443e9809a317a1f1c01b10750f8600d851687ab006c28d43ad803641221ccc01b123d0e2600d864686fb006c48e437b809a56821bbc01b12250d6e0268c88867f01344bf433b803652a2193c01b12150bfe026943485cb0134a1342dd809a4a8a162c04d26010a8e00d84f8854301348fe428b803611d20d1c01b03450a0e00d88f084f301342e34277803623ba13ac01b11d109c6026827883df01340f7426d809a2662035c04d00d500be00d802e84b701344c74249809a2642115c04d12f9083e02689a083f7006c2b141f7809a26520f2c04d1371070e02689aa837301344db41af809a26720d2c04d135d06860268984833f01344c4419b809a269a0c6c04d1375006e026801a827304e4630418386a644a44004181a14617fc8524173a5b21bb424185590a96158432841659242211c4314137809a01043d5411ba292299c1f183f11e5d036624c803b0b5d02565dd8b8b05ba2eca025c4c301b20254006804d001e012c1ef88e707e223d45f382b117a20592025c2ad0082003409b802d0ae6012c840907b1fc6122c41a87c10f861c5438787eb0e22046c1ce907d0cb60164685897b210a1aac30e817320a61864606891903a905ce0d293370816127c83f83dd088a1dba025c2ad00820034158804b007a4a2c8318fdd091616ba025c573005a15ac0d290bb1fe2417412d91330c32303440d82d1228a165c81390b900961ee455a871515a104de00690c321b63fec01e848b0b5e422206cc09501b2003c00683f3026e4204145907a826f15ac33081371fe2096ca55881b0002451481382d105a60596899905c826f00f48c294ab0be50366007800d1f263e647a583f1091615fc7c086611a11025604a9335055a010400780b307e615ac0068ab920f63fc482e866104b60b4ca55881b000240b204ac041001e00347c08f930ad20fc47a580b31c0e3dbc40d882105a645143e4902700020eaa043c00f001a072c04a80871f0235540b940878396003c006856b01b2021c83d87a90ec21c447f883f304b5021e0e5800f07e20df424c81cb0072003c2b583ad0f861c442b98617001a3f8c1a7839d055a05a432d8d531bee468c48c88bb04c6021a06cd0c306fa422204ac1cb001a003c09b8095001e072c0068d1501b205940b9cf93007616bc7a541658ad61d3204ac00d001e072c09b8d151f02422447a867920f600b42b988350f821f2c3e6872917aa059483f8173085e421464784eb202e202404a4173a0fe15cc0168e7308661acc6f69017038633d20b2c427084606840b28a7c826f42ec7cc837d210104d638a840315a104962dc810080f70b4c028902680bb00c403d80150a424fc45d88135002a09d403d801b005a250c7d883df085628fc9f68701051243d41fe8913011e4fcc139805d02d208ac19889e9024904d603d801504ea28fc290801b005a250c552842b084a4fb427090f51226363c04783f9184609cc4f483310f5901ee016870104ea006c4a190f504e61aec6c7858912260054467807b259d04c605081ef0a6504a601c80d0824b00b413a8ba71f021dac5064117805a305a08ac1f303ee0942080c031176d034e10c88ce819f03143c940c78496092474d40bd9f4a08647af40a386ee028a05cc5ff0a72159c470406993fe28845a582eb163901962ff883280bf4d2421a404d825202f4193840f009a01a43918b45019e09d402f841f08ca21f407f81a50981017e0948069009a02f43918b45073209b41938219082202e489d80d3019e09c402f8065018e237c27d81010cde4d041cd843b09a6223a080c66d19221314919898d0425031e0948069009a02f43918b45073209b41938219017244ec06781b904e201940d28c15018e1b4c33688410d3a0b34a7389530bee097444a40c78aae06945a2866f268250ec0c1843a817b034c09480b9019e013403482750dca1b5c54785e90bda4d0405e84352ac2104435484df12821b8205ec6e70ae61af203bd06d0bfe41ba026c129009a040403b8527009a09c406980cf00d202f44df92d9020201dc063826d00be019444f835b026207c45ac40c780d2275c46c8abd26062aa4150890f0a4e0c940cf407788ae02f40678069137e4b641368271022a049403b843d00d209d40638bb717162ee45aa846114ee40c42c581171c2e1f941508135097a1f0c26a8f170f5e3072092c069143504560348acc820302f422b806909ce0e2205ec27108ae01a45c688d102520404480404d825202e422b806904ea01340a68723049e540437280d3019e09c45c689bf159a2d642a784110dc1013603480cf04e204540268acd04e201a450d8b8b17762d541a184d105410136480845704ea) (ReplayFast.packedGroup 6 0x22c0168b6f01161794045802d003a55fc00981110ae626cc31983ad2b4e14a408a83f710de152a08ac02d03f20ff2088c02d04e20074045802d16de044448385730e2a15546f68da5011600b4abf81f918210446045802d0e1600745b7957f0ae61c5439a8659052605bc664409d966e09b457685bb1669022e045802d085a13842e48130811707c4029c02d0e2a014a009c013011600b4abf8b6f0e2a0eb4a3a408b8116361c0f8408b8d02014e2ea86290ac2022a010cb7b041d004e0098433013a46240f840138a42111c00985230a422b9c7e885230026290c0168ae50a4216dc029802115d22adc4ee86f50d25014e52181dd005a2b948f387bb15d2359c0a189dd0e9e0cca010c1bb157d004e290802d16de056c01090d7085210bc281801d07be120c23380d52afe148c211850d0b6e354c5b085e50ae60ff460882ad013a0b3c32d86b9076e10f42bd832506d602b41c181bb02221a7c429885710aa20bc3f987330efa004c0aa8c1d093a04cc0d0863d138d004e2db8115072a2ae4300803304aa0944038823f0fc21e8400982fd023a0b4c029415b88ca056c664801c88cb14840168b6f23d2108c38a850a8043108c290802d2afe0064010857309750276291842302ba31641a8809c886714840168b6f0a46108c21991390e7d044629085230a1a22cc544818d145e024407b8110888f196c0168b6088671a340ae91e90866141a0cdc45d033507c633f802d08c207c435a8447021a05a2223c4430c321a8c2b04443826208b62b9808b0bc9062e1f284b882ab3ea44a28d5682631f8c00e867f02aa00b438a857302621c0c2e691eb0a7e06fc13582e1031605a411688dd0c36084a116c443283e107a0c5cd9702ab15cc09885b70cfe07c435a85cd0a7e055419884e913d2084c7c0804b010d055633f801d005a09c435186b5026247b418f822d02aa3322098c02d02621c54547818b088d08fe11f8cd91ea224cc7dd42e7944207265eb82f9166104c62b992d6803b00b403981312afe2dbc00e857308ca0eb4152845104e20e443738b4516c104c635a801c819b00b46d28072803b00b4066801d04e207246d2813125fd07260168072803b03342e6801d05ca09ac11b92e5282e175401685a709a2311c2ae40cd805a2dbc2b980cd0c7505f63508270819b05f42b980cd005a2dbc00e82ad059e13040e481c1039e015455a85a109b20aac173871917a225ac36a814d2ade0e4cabd44c1819a0b3c0168573297e175c6f6826904e213642d18b6082fb00b42b994bf1bda03345e3817d04d209c20bec02d0fba2d82066c02d0ae216142f480cd0a8201540be84c0803b00742f244338846515200ec5d50b9a144c17286b30eea00b40f880ff282e10ccab0801d00e517a66cf85408bcf0b1417d84b88bcb00b44764211842226ca2f1c19b035e0bbc0d0457b805a175ca5f8b208a97505c219442d805a189435185610039105e0068f9287970fe497f43bf8c960cea1cfc3cf085a22e401740e38c2a1a2c0fd4029877e00b40148903182e179487a80e32bde0f7c1cf83fd002a0f241e5821307ea140c20c8843082d10661098015005a17d43ef836f05920ab4171856912cd105e2258c8305262f021fad5d7282d0f2e01695ef077e00a44f5439f877e00b40148903182e179487a95ef008600541fb8685098a12ac1278025073e1fc4603844a877f00b4af783bf079613841e38425184d0f2e1e583bf07ea107461343cb802a00b42f290f5223d0efe01685e50796019c1fc854b002a1314255843a81c7106414487090daa00b4af785e50796105cad189eb008215ec1378015004a038c1098b951b660efa20bc2890daa00b4af785e50796138420b83c7279e0f8a20cc2890e121c04369802d0bca0f2c0208419002a09bc1b7836b1b660b1c1918219049e0fdc21a45e182f6337a2ecd11b1f923cfc2ec900a894300dc01e8e44834715dc0d1431186a60d842db80150c6e03f40dd826b0e0e08d418884a1032a148c1e282470bc216dc5b4865b07be24cc72d83b10347068c9a045e18b6e4d2426c80db154a124c6d6824d0482397a250c35306c218dc13580fd046a16dc00a81bb094204849a488ac894316dc1b0843b076218dc9998d92865f279c514832f141504d601592868037006c2504131803604d2026c04d0261174e0268884819f013406740cd809a0332047c04d011d078602681e083f301340fc45d1809a1a2215bc04d056d08860268220813b006c04e45cf809a1dda053c01b014d080602682008b9701344d145c9809a18e22e3c04d0f0916fe00d861e8b630134a2244478036111a108c01b042116a602695e6877301341dc45a7803622ba0b6c04d02d9169600d88fc8b430134a244597809a221a0a1c04d028509ee00d827a8983006c2604121809a04822c5c01b0fa5076600d81d88673006c19c4459809a11622c4c04d1411133602684cc8317006c0c5458780363d02227c01b089d0a9600d82a48883013422043e5809a0f9218cc04d06310076026801c867b013419e4585809a182228ec04d0a3915e60268fb4818b01340624571809a2f9a2b4c04d1301158e00d8a568ac3006c568455f80362ff22aec04d17f512fe00d84be8aaf006c63644e38036138a2a9c01b1f89144e00d85128a9f006c3dc450f809a143a2a5c04d1c11)) (q (ReplayFast.packedGroup 6 0x2c0378421269201bc10983df07ee018c20e80b71f1e3e1403093ba816f02dc7408e771cfe17fc9dd8129103d02de9e286530ebe426c3878fed233e133c2638a2080df01bc009805f002601bc21b865b04260fdc1d889eb0b7e193c2908629090e51f408b818a80df010c215806f0612005402e8279044200c41ef83f7027101be0e6865b0426010c00983f7076227aca1f85ff0302426c21f814103d2154c23e8476801700d400582130086004c05c806f0302428c1f98dab0ca6040440f8e7900c620a405b801504f2074480e40b787ee004c0c082130086510c0348a8f23b610ac22684ed0a1e4282037c035084201bc05c8213083a02dc0808063017e36ac329881f1cfe04a641481d11cae02242d98129180a2f52094c497091203441f18e7a817f004c6db8e8109e6166c2cf8129204502de10983f3016d01be05c8213002617fc6db841d00de02de1f3851b213501be109801317b617fc7f68e81278a1d7c38787670e4e45142fc856f0a36426c8cf8dbd077a128c05b845b19ea442c04c806f02c602fa05cc00b04263e1c7c783f31b56018640d914500261dcc7c783f302020fdc7c280610b3e3d6c2cd80b8825302246028ae48173022411b82571b7a3d22030cf8f00264eb42108b591e92089c10c400b8426004c2ce80610ee63e3c2b383f302520fcc1ff89691f0a15f422f858f0fb6206c203870f00162042030c2130026018412680b91b6e17fc1f98dab103639243878d631cee04a61fb810081730184125800d0482084c02182ff0aee10ac92a93250172408c8598c8704f2093c0688015092e047a05cc3df0b3a0ffc10985ff017236ac34888230ed205c431b82ad059a04a44074171951e476c0eb850902e22f72030c21300c20834740856f03f245a421590b3047e034424b8adc841b15bc106423f8856321c34790b283f315bc412882d0f9a1da409f912b01a200249e3843f213501862ff83f300c246420e6c59700e500d6999934900c6004c1fb909d216e084c1f98035214a3e440218fef0aee07e40688039039a10f41de87d70e1e1da440d880f073a17bc0b2865b078107367c880d1007215dc7f7909d216e084c1f9856b083a108485a8e8302ce08fc85581cd18ba416c3a985ee847f1084741909d1fde01441cb82130c2e08fc9fa8485204a2d6406a832c847f185c2bb841d082a104c27f81fb0ac607144f541f980263fbc021841d016642d482d81cd21564c8c20a83e2806b004c7c8933303f24ccc28d80131fde42dc10983f307fe3e4484e8d630fae1c3c3b4881b073a196c2bb80351566203c2f783c102c907e600990b71fde084c1f983ff07ee42746b187d70e1e1da440d839d0cb615dc01a880f055a16fc4f54035802600e401a80d11d0606145a341f182be350a0eec5ff1e7904c62f880c304d211441bd8089060503fe0fc8ec2809f3cfc763804f1dbd01a631580690cd607c414585550bb601a401581f10cd603fc99981dd026107c6316802b03ba18ac312832700d208fc0f8933304a310ec25584750b4908fe316802b03ba18ac312832703e201a4999813185ca11e2034ca8f0c5a04c4312862b201e0e248ed802b00d2083e01f941704f22982034c8bf03ba18b409886250c56403c1c4864d0a6e01a4015820f264a043421b810723f612e42e7846101a2091c108c2eb1559083e31681dd026210ea0eec1dd0d6e01a4316802b021a1e040e541f98b3a02e20eec1f90c4a18ac0ee817f064e00ac22b41f983f2189431581dd02fe0c9c1a383e883f3189431581dd02fe0c9c316846083bb1a94034862d00561bfc1cd85550c9604340ee821301a2343c07d8a8083bb148435286ff0c5a00ac086839b0c96155403494d303ba07e46878b350f023cd459941f9857a0aec1a38a811d8d0776316802b021a1bfc352839b0c9615540ee82bd0576255c76341dda9a618b40158069021a2a7c33489571e6a2a72034c1dd0dfe07e431681bb0ab600ac03489c283f318ac312832702fe047a0eec62d16621a9c0dd862d005607720ddc273037507765c98a7d021a09f45104135826a03f20ecc66d08c5006600c858a820f1524083416f805a31e20b0c01302c100ce0198f7e82b701642d44155855a04c20a1c01306c21c0c8d5411d8026447a08ad3a512e9044619a82da820f156415240cd9a923b2a05dc34506de003a009c1150025022e53b80910385014e0ef8248803b0d342374013803a15cc009808b00a600b40e78ded297e09a405d82708117004c029802d01161d6c5b0408b80260074029808b005a02ee4bc8b608117033400e83f7002612cc1e783c700a600b45b7808b04e207bc03381d909ea02ec3688319073e11ec36140cd80a600b400e80131ac22d82045c053011600b4066835702a215cc55a40cd811600b406682712b4e014c5b040cd84d6033421780530116041c6ed802d0ae637b4a5f8268820f0334291842308a20c9408e40cd84d6004c0458053022203340168573297e55fc2488115020e2dbc96c8143059e1cdc3258a5882870c94009959b023b078c029802d0b6e0adc2374107820a041c3c6411580a61792066c053019a04460168ded0aea1b8a029c0530117004c04585cd0baa07c422183d103f60444098862509cd04460f88131078e08b2045c1f1005a00741e382108027004c045867e8027) (q (ReplayFast.packedGroup 6 0x413208ac09b0092003c05f824b04e617d402e81151b9a108403f810306120b742cf87ed26f90456024800f017e092c2b790a311421d8c41481388137012400780bf049615bc2fa809b21463ccc15d88a100724df43b387630cae166c3938829208604e40078ea3027e14c205fc049001e00b485b911105763734828823d017e3d0c98b87670e4e04540c48eb2822b4c5c3b18829005a1084212813527de447205fc02d017e3acc03f801505b902fe0168dcd20a208f485b82bb00e221dc0b5911d083a440405f8ab8809300b402491111b9a0454210811701e609cc01690b7033231f208ac02d0092444485b9101022a3d0c15f81b71572126c24c8493223a446c88b84f711b6053208ac049005a44048888dcd022a03cc52f843b017f0f7c1dc40498bea01246e6809b017e0454079810303a2167c41684f30ed2312c74c4115884a090a081c09b1b9a40e452f83df002a17a205fc09b04e637342fa8421022e0c2407980bf0b3e39949e28763105219ec16685c30d224ffa05fc2730bea13cc9be8e81055a0664641409b9b9a17d404d841d084203cc05f859f09e64df474082bf1c5502fe079904d1dc639940b380151485026e6e6856f0bea026c21280f30a0644ac3b1882927b240e405f8a5e813700b42fa809b0482298c8118ee320720afc3a3409b8ade026c0e8882d0ed2312c081409ba04641347718a83207101262b790a3009209341208ea3208609bc9a593a506020c3c7998a4d20e624f43af87891b4e0b4c8034049a14615bc2fa80491e660afc01c893d26fa195c3af85430b36410c3c4826f291208d414690728093012488785f5032a0c2413980451d4613cc2cd859f2086475c602404580ba01141f88114809300b4286843101363ccc139850d005a0124184843700ba0bfc08a409ba14615bc2fa82bf007224f49be86570ece166c82187271bbe3a8c0b3809b027f01b460241398bea4f648c785c1109e166c09c84251bbe410a09ccddf209904d60169101151a17d49ec918f207237348784103827e3c9a079c02d16d102fe1ef803081733e3c85b83051d0102a6054811f01e600bc06840a98152118425c807305ea0be427c82c50e0e25e43248c11026a068a054c4b90152028405f81032b4e13e408f8603017203ce079810f8c0201ba081c2c5017e0ab425c80a102be01cc367810f0426135403781031991043e2f384f906ba007205fc4b90152028405f810f0bce13e41ae8cdf0daa1fc42e34129814201cc0828cc8821f0f9410940bfab4e02fcad384f9097202a40508c8701a2180c05cc2ef112e02de6f285e2814f2d64281825c803b02dc009802f07d2029c03984b901c20864138806300ce02e421a87df04160f94006845700d20072070cbe5048a04cc5d340b980fa38c49a540b7814e0ab41f48013097209ac05f80e1016e02e4099869681c302fc08f85cf018a162400640b7805e01cc05f801307d212e405b80b989f21b3c10980b92add02fe27c802f01a2072c05cc5e700d2162205bca8d07fa04cc5d3833d00c21e7c0af860101aa0522053c02f059d029643480a10aad00be0398063014a0fec02084b9002602dc01780a701be152405c8461021a0c341f488f3233a47fc28b8ba704d60bd427c40b980e602dc05380630082222408f84b90c620b34317855708de0b1422b94cb09f209ac05c40b7814a01cc1fd801308e6475c4aa82cd014210d49fa84cc814f02940ad807307f6018c020801307c600bc06f80a7059a155c05b84e1133609ec29d86dd0dca49ac05f82a1084a16d205fc0130f22133205bc07300c6155c16680a507f6004c313886909fa10d42668555120e0862053c15b0082004c0868505061a029c47980690cda099428b40a5808201cc00980a50a8e15242bb8c11016e4cd40868473021e1d5c1868aa70daa1b740c9919d0d7618da05bc073014a0abc03184b9059618bc05f865507ca084c1358900814b0104009812900d2476c0a080a5029e02dc8eb810b01c20c7c4348233099902de0208073014a053c09480690282476c05b8063023e0e643ee8138829f0b340868187040102960948069028209ac052414185964f4a052c0a500e6010409491db016e01a4009814103220654166818706d2053c21b85050835050602080a500e6018c1cc812923b602dc034811f02730c7c23784f90dee078c039858907d200344d883fd00421ed432a8675105e1a6c43a88972269029603980410252476c05b806908de004c0868d9f014a042c16687b1154e09ac0f788c9127200346088551142a21a4266412989720f941628b1704260bec27c826b017f12e41f28213058a0be423082cd05f613e400980b9030616ac1f440b98082004c8eb810b01c221a44fc84cc816f49cc99189e50922148c1e692b3077d026606883a50c020e8424d8b27121101be005809900c201bc02c840500262dc2037c06121260534037409980160184018800b00c23e0c33c80b7029a01642a0840501a239d4572845d0456026407b825a816f002c849806100df04042ff8013212901860099093212a17fc1ef8f830cf2194c73a803f00c23674125818504f241ec068913f1ade00e482a8fe50572333a030c5ff07be0184068813f0ec61ce43b0406187be194c73a85ff030a40640e888270e2250247f24035896a0cea005c0352666) (ReplayFast.packedGroup 6 0x443405580092235075e85e90ef21fa0026125800883ab0fbc52f8ab9055a4a1c2f540539f523f1c80883ef0201002621e856f22d2209441687cd0ed20024895404f8d6e1acc0348208805b1a9435686b70d6601a420e8425009e0ab4318802d00a6103c2af8339083e187426e84cb029a1f7c080901124863a5c87490fb1a7243f2029c073005b1acc35b86ad0d4a1094027841d0a4201a4029861d07fa00b436484e118ca058a029c6290c620ce48fd840f03ad013e0349287070a109429086b70d66014c02781d50d96081c1ed84af04131344104420780b2014a0eac44527be464a027c0530a4e109420e85210d6e1acc034805907f2013c10387df03d235cc105826b0662019c0ea420b884a1adc02986b300d21ab43528521083a149c027808927ea3634acd852f0eda09ac0984207a94e1b249fa959b13d5013e1fc8069043204f4348810d0cd2529c281804e80a7107429384250a421a9435b86b30a1a053403483ff005a1b245218053159a0ff456e8aa115c6075c97f820b156e0c6c3d2820720ad082e91887ff239108263ef8198840f308c27040a9a606084a00ac015015104a600a8128803b005400e402f802a00ba0bec01502f9008600a8020813b005404e4201802a179a098c015026107ee00a85d083f300545ea416d802a05b20f4c01515c9075e00a84cc839b00542a241c7802a110204fc015013d06e600a83e4836f00542c04199802a15720cac0150a1d062e00a84f8831300542724187802a134a0c0c015097105fe00a846e82ef00542304173802a1ba20b8c01508ad047e00a811e82df0054379416b802a21620b3c0151405058e00a83e882bb00541bd4159802a2f720a7c015112d052600a950482830054a3f413f802a513209cc015287d04de00a944e826b00543674073802a01ca08bc0150589045600a8270820700545e440f3802a2a12075c01517c5037600a8b6681a7005451540bf802a06e205ec015166d02ee00a8b9c813700545c2405d802a2c0202dc01517d1013600a8bea80930a0c2da81fa808b09dc170403181122222016c24f27e900a613093fe802b09cc022805b0612045c00a91830052002c342890105aa0b8c545800c805309bc02d8031008a005402681ef022e460c01483df005a04dc281805d294e27ac0248e1680bb460c20c8206809b00c400a81ef00c6019c014805b061200b4137941709560fc42bc807f0a6610c425f8d3100b90116018802900b60c24016826f008a0054033806307f6505c25581ef07e215e4128804d097e12b402ec1730d810116018802907be00b413780450bea00541fd83f903de017404d857d112601bc05d8faf1e9a43e423680bc817717d4022857d112600b43c58653026e3ca204dc045005a026c7d1865321d9026e022802d0bea224c2bf8f4f060a401202ec03107f20fec022802d00ba38ec7268ea102463a5202ec02d00620fec54683df008a17d49d88435006200540f783f907f600a41ef826f0432208c3b488210f9200b4546801504de011409b850302ee0eac67b8e3880b722fc6ec8117117e0c24380828909020174016826f0136016c21b843b02de16b400a80d306ca05745a7405b8136016c380828900ba00b429080bb27ea002c21a40bb8a4e01740e3826681370ddc45f405b917e0ddc6e34045808a045c18482731f1e005402d890105c6371c14a829101360b541b5800e813722fc318817e80b70ebc03480ba809322441114045808a0124079805b005a026c01883fb223603aca534049808a01241ff802d086a00c400a802d00b6011475990b70052018c1fd826f223603ac2588273294e15a418e81ef02e5026e022802d00920ffc21a4045802a0b7c1398015095600b402d809b00ba0dbc1b582ad008a3d0c1648a05017e10ac55291011982445a05fc01500920ffc01683090ba610c2022c3090089026e00a805d005a016c85b8049001e09cc04d9051047a0d145c4881d06020a648e391570ebe22842b286328137005416f405b802a02fc02e85f50092167402d937d0482026c0078031007e0b7c1ef82ff20462ae408b830904e640e40cc8c13120102fe2fa80490b3a016c9be809b001e21ac2b7802d1d0209cc05f8e2b127a1d7c3b18789105216f4348801506de0dac1648301071a03746d340bf809217d404d800f059a02fa06ec2d31ca102fe2fa80490b3a016c9be802d0136003c079886b1d0209cc05f838d04de0c5c2b783ff02061a4401185bd06ca209441683010f121da406e8a371d4e16645cb410386de0654a4583ed1d5d02fe6d7830f058e008c1b3405b8bea012404d800f10d615bc02d82bf056202fc8c7882d0ed2312c0818e2b1cde19ec74c410385620afc156802d00ba040c77b8f270c3215dc4bb863482070ab40c8805d12b502fe2fa804900b60ac415f82ad0136003c435802d048202cc80980f31dc609cc0959328816702cc1ac8c0b1cdd02ce9d280b51ded016e156809b001e21ac740805b0482408c05a93a51a55016e2b7918f00b620b204dc59d0ade092c8c7937d105a0aec02dc769189601ba024c5f50092003c05f809b022a016c8518ea309e60824137859b208608d411b801702b202cc184831e80b7045405f8049001e17d46e6805b05763a046d8902280b73734024800f017e092c2fa937d00b6167c34a8103083a)))) (q (q (ReplayFast.packedGroup 6 0x109c1ef940f15721f0c15681650e22047c32d8daa800f045497f82570ad60f7c0378fd7025e070432d84db000e332c07682ad06cd00ce03f9417084a109c0ce88c103d601840778acf02d20b3c019406180fe505c195811525fe2dcc1344051806201fca0b80c500c60fe405281910c6e1f7408a8037a5fe00ba019cab915362a82018c03310d2064c0184033800a000c018842f07f20f7c019806f1306034401e8ab91132089415c82c1224e17fc32d860f20b500ce217806707f20fec1ef803315720ab411d91cf03b21adc200819705fe102ca2884db0cd6009403c836d071e14a48d286c1053a3122019c12f006617fc3c58f1f1daa3c743f7871a806743cc79490ed200600e438d40318026535a002c01300060fe41fd83df151a0014a6b89bd0062503c55c87c1006e1c3c01982bf220900ce7998d631e5d00c603790f121d610fc8008f27077a49ec49e400587f62a34001806300ce0fe41ef807f084a0f84a0b8399018a00c4002806114be440487590ff200200cc0078c871e4e0afc49e875f04462fdc55040338576228434a875f1546088c0528bf6800b035403f8033157200149d18185001e0aec5d34005957200dc002909b057e3cba01bcfed057e3b5a018c0d5011a07a4018803380fe4404120824b2072003c10c824f1162201c13084fa806307a4a078ab90f8a0ab44148033000a442484d81d104960afc1588031207d00ce156900d1fda074412582bf05623f64018c0b3001d0016a0787c1228a2ae401e839503e631cc0288dbd12c610f43868257043e086481182eb0301000e03183f907f60f7c00181e9002600147d68fb71f1e3d542c18051006208ac6649417046a10947e5822703f100c67d68a8d1c8610d45b487af00660862002c013000607a4031806707f20fec1ef8005086a10ec0fc80310a06217410c824f0112477c4a38d8d04d613f46648ccd21ee15540b54031906e1b240188a40800b004c001806300ce0fe41fd83df006e535c4de8004806f2a3403f83e1282e00dc0378faf1f4608240978f4d0a4a206c02882d30e1e45147b883c31b7a039c21e8257022a07ac22c403780fe0f8421280370afa4ec4455874b1036000401d870f228a0f0c21e802f1f56244475a80ef00f6069a01bcfb91e9e0194432803b116a0f8c7604005951a00147d182091e9a0a7c7d24005800a1c943e1803b0e2219dc10640059d9a3ad47608ec30fde0192001c00307f20fec1ef85ff000a004c54694d7086a082c7dc8fbd137a3b347ab84ef0e49001600280130ee500ce12b93c8800b000c2ff806300ce0fe41fd83df010607d40098fb91eae0014722807f084a0f84a0b8023006e088c13581eb006500de3e0881b074e4cfc5ff865b014a18da019c70f228a0ef403d843d0066039c22c400587f2000c2ff80131f723d5c02883fb01060e540028037119a1f0411181b504d608647b5400580060fe41fd83df000a03540388cc88107004c1054071882217fc009820b1eae3ee42be88cd044a1f048a2896305e60602001c3f907f60f7c7d68fb71f1e000c72181f50f5e1f043e5870f228a1ca47aa8223233e0ef44b1826b093e116c54b82d1043201c406a81b1199207f41c7808280e30fe41fd8fad03ea000c7218f8f1f6e01c47aa41f5845a50ca038c05103ea0f7c3d788c70f8201c411186af1ed1000e7c783f907f63eb403183df000608ac664941702be08d42138425151a3f3c7e585b9044e0e9c3e3880d0a3d08d67aa8fb7152e3eec3fa8923138a0b4c12b824f1efa15e40738534845701fc03e868680070fe4001807f01424f3c54b88691486276456a8eca8007000c0098fce80070fe47db83fb1f5a018c03383df0b6e15b47aa80031f96089c1d387c10e1e0ef4114c43d02c5000e7d684010006093c0b142278936123c76583e31f85000e001800e84470f7c11140039f9e27147b48fbb0b3e10947e586950b8a212c412800311fe455c11488892a61039689580e51986228428182ad24263a12111c70f228a01442c183bd042e116c16885e2844355342ff90eb077a4002106cf4f1eae4eec7aa420b9ab23eba104c12f0b25081e0f4806103b72a8455682eb13b9047e062863680c30f7c0308a5f0ee50316972820103b6058c062820103b600bc08f8363059d047e10081db005e047c06280690842004c34883df02ee371c0688d9d02ca34ac01d854c823f08040ed8013040e1b2408f802f06c6091c0bb80f90301081e10081db02c5080606791de83b7369408a4011941e004440d41d780b210120eac4510229011e1fd804724a9061e0c3834d0275044e089811e8393062c0c082ef035e379406e4125824a2eea0e0c201031505c612b81148277063422e804c822705c428a817e81571b543f84049801200b435286ad00d24a14024813b015618a4089413b80d218c4089c10d0046076a055d28500d22c5c19384870ee21db40e782e080930024055804907f902ae00486b700d218a430c861702d22374109802302260f7c0554113839227ba024c00907be1adc03480490abe148429389eb03b6534c17380ab95621e0409d8f2280931ab401687710382073c35280690eda002475484510d6e1acc1c981db1b8e18c408985fd0091013e22e81e4801301a4273806909a2013c2158069005a114435b86b30d22149c02981d703aa) (q (ReplayFast.packedGroup 6 0x103c1d180d529ea55ec04a40d5802609ac38382190c9211ac1b84075977201a403a9333023a01ca063cda500e5031610e825302221de2060c24105620afc76c40bd859e05a403f40b9802610c205ac40d00e502ce05982b3057e3dea059cef505623b22050c0a1233a032c3ee92e50c6d028643481eb06ba337c0bc81050dae028403c82a2814302842718453025101d60018074811f023c1a98351095611d405980b523b602e416f83230f4e540a05cc03f0a9d02d604780030a3902ce047835106aa18da047c08f04d6054440086d3064231ac3ee80b517e1023e13584ab01661c1c1c981bd037e1d5404787192a05023e05984750c5e023c20285db01c502ce25580b501661b7ca0b80170c6e0b9400184eb003902d6067868306aa02ce23a808e814710341e393cf2c3a11ec664409d8cc23aca046d41100fd02260c0840d2446148467d815712da4e9a041d3870a8101fe05e81890006020c03f8b390f4e062400289f08107020c0448a5500fe2ce458f817707fe103459a88a30119020e03f8b3902da02243c089f1013a1edc3a08b1f02ee06240418b331bce046448b409d8112295458f807f167248a4046c069167502260bb81d504da05dc2068b35163e079c0c48aa1018a2cec1f686730695020e42f81cf242d01fe136865b031205dc03f840d018202241d983d51062020a044c01302ee10342188521010724a459d407f82ee062403f959b15da17741bc8b3500261be432d8089163e27c4101808d01062cec339809d15d62c3c3218813287102760c4807f02ee0f1c6c0408d8cb601fc10189f102ee0624acd8aed015e0f1c59a8a5503be05144e08d8115d6028c587408982ee062403f959b010b0e0c08a407f966a05dc0c4845b08ba196c599807f070623745988469010a2a8408a92ff08a20edc1ff84a509e21fec52a87bd018a231459d408588d2190440188050fee1e0c2538645094a06cc1db92ff0fea097c576407f9662196c46e8b1f1666190459a818900261be403f8083167606b4ad985b91541020e0b085270cfa0314936843080ff2cc432d88dd1666190459a86f914aa144403f8b3b010602144248375100617eca31408596662cd459884690cb6237458f80131632202c14d84e12225020e59a8b330cb6237459884690c821be42ff8663108a1fe498589f080ff196c494406d894251947d7400580c6019c01d800302962bac002870700d22a3c8ed806d02ee12f407e81a300e249243ee835304d60c940ed809d163101b601d82eb00d901de01d82eb03020bb400180d302960684002806700c61c1c0348a8f23b612f407e81a300e249243ee835304d60cbc0ed407189560472036c03b0006004c0a58a01035e2bc422d8b5b00ce018c4bc8b63151e12f403681bb01f213240ee8f3e80db01a438380030026037c07e810d034617843ee9141227d0186127923315cd00ee1ef806100de00ec41a87c30e2201b40098071216e01dc15685ef02ca04ac7f7839d00f7196c31b40778076018403783df069d01c61ef801300e201dc05c806e80ef01c4037803b07be018441a87cb0ed201b40688aef00ee0d3c00782ad016a34aa03bc07100760f7c036800300de557c38b407180c217fc0fc403b80de01b4068803b00263e447a480651f1d01b6030801303f21dcc03081f900da01bc00983df16120d3c12582ad0bfe449c8ce8db680db0104030806f00260f7c7c888350f861c441a782ad216e3fbc1ce865b27ae043431b92e50f260574017406180de000c109848b092a043c00983df00c20ab4031806d15723e42036c2cd055a01bc1d2806d18362ae45af8f8880db01bc2b68697248601040378f891c6a0f8c4f2806d03e10186001810f00de084c24583a500260f7c99a90ab20823e2499a806f021a064c1828e7a80a3153c191403382ee060417a818a805b073465e8166800f2bb44f382eb15e5001659c8af11459000e1fd80050006004c21a4003800a000c1fc83fb07be001c009802d14be2ae43648697055a093c04489c9021a08ea016c06f07f6001400183f9087600b45cb80c71d0a42e469c90c2805b2a341ef81e901ca1d7c38782290441001e00283fb000e004c41b843a800f001400183df000e00b452f8ab9002600c65ac82bf048d00b60038003000a0fec03780130876036c0f4803100ee0ac401683fb02c62a841e5811d06ba0452018c3fb000a10ec037806707f20b24307816303b64f3c00f400787f6001403383f9049e02242d98d6f259202146648013128e03c413a84e11b1a1552002c03100fe0f7c1fd83f90006001403183e100ce505c1cc80510066031421284270ad6001c195806117ee16c4038806f025e020c10384711fae196c2ca881b104645143b493270f523bac03d8f1c810701fc00f8dca80e30314212807f084e0f7c01e8ab900e20afc1588083003e047a041c471264e196c4998ece80e32ae401e8a5f130603441d087130f7e2264112830b18e60b4422d814680c3031421283df050e045497f81c900de260c1d08ab91a120ab432d811e800f0014018842700fe0f7c1fd83f90006018c1f08067282e0e640288033100e031407784fb00c201bc038811504c2001a038c07f00ce018c1f080ef008a13ec0748399084a09ac5fb83910b621164238840d0892136c23f4007822a001c97f816280c3) (ReplayFast.packedGroup 6 0x9ac003402b82221caa004c02b00e60024009815f269202e421d84ab08ea0f82015c02b000e02bc00b865b023e0244009807300f604045dd8125069a253c0628b751766023c90d807706a2473a03dc02b000e02bc00b815f08ba061c09d808500f6044433a884d071607e2042c45d0122077c08f808f0276057c0c38073002e05bc32d811d07a603ac05a8db50e7d01ee5ba845d013501d608a805f80a6034c4ee8075138e01a402f40758342004ca0881430a4e01fc405832e80bf000c3488013000e02245058355011e202c290829b00ea287c23b89eb0fbd014e02989dd000e034c2ee81a106f228bc51686f50b72017c96c8a010c8603a4505808f00f6271c4a78181014628a203dcdf90a4628845148673102e56ca02fc0d3145e16e437a81a10026289432080e91416023c02f8077138e37e42918a21240a2e8451440778122497a02fc35100f5014e00380d303421c1c02989dd000619bc3d3863f145e28040748a0b06a2017603b807e80a727743838cdf138e1c1c001866f0c7e034c0d08013000e024451785b9069a03a4749808f1415001e042805d15ee001c57e805301162c1458186f913ce033c26a8a4904fe2bcc12c815680a703ec0428af7000e2a44029834d14921f7402f85cb0305014e07d8afd010a2bdc00381f700ba004c2dc808f1d26024452480530fba43847028b0281f72bf40428af7000e07dc02e832506a60d541a88a49160a01fc54880910a2a03ec0ba875125f1001e4f38007160a2a4402e81f702b6117457c415b800e022c581815b06be01fc0b0c2f90075056e57a92e514920cd4001800701162c0c02e886d002635ca045c0691609001e57a8a91066e017433a808b0cb6005c4bc80030f4e2bfc579887510a61e6c0ad8a492b4e01fc00394ea82b716e437a869315f9022e0fb8a9100ba16e40ad8a4901162bf20adc69116062bd4548833700ba16e4009805302b60d74870908915b60bcc96c8af282b72c0c03f815b05f25474109415b860e32520abc14700fd05461ae807e828f0be40978212828b569c03f41358a4225ba097c0030253139c093c65b002e0662090c199023f00ac08a41198262112a07ecb8b033602ea07cd39d017903c653e84d5150d03b6a6a89d4811328bc19a81a101a616ec0448a2881d317741bc86f50cea085495b40d783ca01a40c6408b869a1e3c3a8851880eb034c22d81a080d7189c4834053800601d2016c115005607040988900805701ac03a826b002e196c0458257002603a401588510b1a084c076802d002e196c00988510b1a084c0768055055a0b344fa86ef01ae014c7e488792015014e00989f50dde084c078934900a503c6126808081db0b240e6405580aa3de2015c0e901164d2401540e98a3a01ae03a801701ca00fc035805925fe01ca072c013122a1f7a071c0131df23ae41268e18811709ac045409786be01fa045c08b17160d0c5dd83292062033c5ba408b9716070c07180170cb62e3408088a50f6a1dec04b8bbb00e6369404588b6812f005c32d8b8d00ea084c08080970bf6005c0e1865b171a22943de845b06e61be432e88190ce62ea48c48bb2812f038c08080170cb62e3404b40e3824a038c045c08b019e057403940e380e62e2c6d28451231204040928201002e1be45d9903114ee051468c8511175d01d69ba801680ab004c83b824d1cd9011e009906f1cd609347b8402b8026309200bc0470056004c00b851d2692309200bc04700ea00ac26c82e500aa005c18782390aa2156415592d90c9a049c9c085a10299005e03a8017197a011c172805525920454131802b0aaa071c10940819cda21ec7274057831a16e405f4055802e04540158da50269005e01580550142015c00b801305020a140ad9232802f015c02a80a1008e0e3c03a870700560b3403f8341002e476c33780810c96234a040c013126e25842c882b1049a0e3483b83eb20e1005e166866b11d6020400b860c818f0d4403f405795660156023838f018e00ac00985a10a36147402b805504d60c5414240c781ca031c03f8047071e01d4383802b0682038c17288ea81cb011c01580130a3a0a3a071c66b168a0f6449b40c780ea569c034804706a200ac00982e50a3a0b5c14740478056031c071804703ae0532071c0c70b0a01d405e803f00562a3c30c80e3022a1c7400f84d9080a0a9c02c869d1275038e383808f0f4e13642ef40c7802600ac06387df07e61402063c0130d9201d401582e51b1a031c020815b09b2131409a40c7817a0ad42aa4095801a004c20b8e85049a430a03ac02b009f013c02d405f811e1cea015cbb900be01d408a8013012a00ac2b8858506fa1c640bd8ca90d2d00ae5dc805f00ea00ac04a82ad022a2eec0928013018e18bc1da80e31f420d0c5c540e380262a3412b80e3129a2ae480140e38026038a063c0c700be2ee403a802b012a0d5c1568125002614741e280e528e6203ca558767200a1f2428d940f2005039617282ad00262da411c8549076a038e55c9100818f017c5dc80750056025409280131f220b2465e8ca8812b04540158125002601fc595809502ca038c9f280c681c73e8484480d5857e072a04ac0130ae2161438c812113fa1a5a03ac7dd0026569c01581250e0e200403f812109b24fcc0b2405f9772004c0348075151e01cc1fa805f016a))) (q (ReplayFast.packedGroup 6 0x319a018c0350076002c03f805904d6017c17c8391071e0afc158801307be00e4018834101c5016601a803b001601fc02782bf0562000c1ef8c8303fe0bc400c8eeb1de63b3c3308932809f002c01a8003009e46740208a8f00d2476c03f803b0562004c031802912f20e3c3d3826b226604240038053039e0bac02c810d06a60c442fe8b41043a405202cc00b03b500a60318041022a0dbc1b38c2d19922224014852a809f00d40018a8f001601fc01d82bf0562004c1ef8067009e016404787a704d6100c99381651dd6030452f4059822a1c7400fc01f0295013e01a80690cb6002c03f803b057e0ac400983df007200c407193e5061e1c1c1c7837e8093002c03f803b057e0ac400983df03da059400c86531c31010e8368e6b22063f7a01cca5f1c3e3c9c8818ed4806b00d42c2800b002601fc021801b01a201bc2f780390582003c0328fe28087147401ac0350016020a01ad3490016004c03f803500361a5c068804303d100d60058013024e01fc172804f072209ac02c8031009200d426c800b00fe0e0415f89cf02364b645de8e15062612da02cc38f07220d0411b82330fa206ac50940498016049c26c807f00922ed44e7404f89b2002c08f8c83009301bc00591cf14be02645a140438582449a01fc00b00fe01bc15d82b120b900d6037810f1685006e15d80d480330f5c6954015805a00ea005c00b0076000c0098015003609ac02f80350a360ec401f801919924f3c01740198142037c149801913d6411491987df049e0e3c0f0403f8142004c2d38075059a041c3ef8162806b005400d80a104d6002c0098063006a155c1ae8843027a058a01ac00b003600540508003005e004c21d80490239006e00a8035003500de5478cae806b045428d80368037002c0318015014a0054005803b0026018c020801b0aae210c0e0803b00c6000c038401b802a002c15683df1572045401d80130082042c0f782930776098406d898c801700545598013002a150402c8585055a00fc00584350d5e00d2005c0150a82016426c82ad007e01bc00a8041001601cc07e814d003653da01fc3a5009d005601f805d0aee0fdc0018013002a09ac02f804300ea27ac327835f026a02f431188f880eb1c1c03a4043807e0054135805f000601742bb83f70086004c01d807901020bcc042801d06be0e440b98632810b15dc00993cf020e093c2278455084248cc5564081822e15dc227842100c101e600a826b007e000c02e857707ee004c1ef82ad0cb62a3c8ed85a712f21e9cad385d9020e058c125800d071e0d44107812d2465005602e803f0076045400a802d00ef0fdc97f8043000601a454781c5195e06a41df81e312ae22cc0ac895113620d0c3da882f25f206544da8112802b00fc08a803b005a00fc02e83f700062a3c65782ad00260f7c32d85d925fe095c01d81630496093400682c900ee005429e4077878a0204713405d80ee00fc1ef82ad1572000c009803b07fa00b4135805f00ba0224a8690fd1ffe17fc667402d805a045408c81c080ef00fc001806700c601c401d4075ab4e06ec4bc84df146a00245404071951e18bc03483fd00da569c2d389790aa2161c03883dc80db189c08a806d00ea06040c5808505de02da03ac48d08a101b665e813100f1017687d81331e4d013e0a68ab8807f4d2426c82e5009e00fca0b851d0242023cacf80ab01f1013e093812104d6004c21a84e70432029c0cc40358026036c0cc400b80160ab407e805d006a013c17d81fa80bb010c34e4035957253dc037402b84d601d2010c26b00a5002604380510012000c0158035004201b402e8351003901b6043802b006a0084047805102fe002400180910026116c2dc80771c8a3ab41a8803b00fe027415882bf179639c471687a7226500d6028802b02fe02440ef815f006a16e437a8113246d00d6028802b0122077c0af810301620324396874902264702015c09103be00d418092fb000e02bc01580c8806b00240af8087012201440458035078e0fdc1db800307be004c0ef826b00a6001c01d80af01921cbc39587f70efe470c12f821b00da023c1fa8b81151e12a45c3406d96d2036c91986610bfe01b449940358006004c1fe824f00860abc9e78107006a14f42d38c068117004c026809b069a023c02e8351012a291471b8e930246140202ec00300fe017402d826b02c2014a02ec7a700ba0372043c1150012019c0af8003007600b4547831900a202440ef8a6f010e062c50880bb018636940ae81312c42001411781a8810f000c547803b00ce045404291e70dfa1ed4916877b015a09a410d82530b724164655817f050e13aa042c0d3029e0bd465e813100fe01e6164801c80a301a4004803b005a00240288013010a1adc405835f00f2477c21b407980fe057c135805f01ea04341234051810a04ac348800907be004c0af84ab08ea321c1f082df00760144135835f00be01fc07a82f902ca030407f80cc80a31a9c01f847502560b7c028941700f20d9404f817d0671021604280090006004c0af808b0302034c051807f01960d1c0078d730bfe021a045c00302be022c051807f0196262a051c55f07e9022e00e802f131601fa042c0690012000c00986c90fbe0214045824f0371022e03480130d92000c3ef8085011327ac1e381b8810b06041d4824e80f7) (q (ReplayFast.packedGroup 6 0x6004803b0002002c0d082eb000e0024001800103ca1e9c0d740098252003400b80010012084c0d084d7038500260068017000b000400582f90341000600380050002003c005800905f2004497280988023000c109865b002100260158006800b001c007800b00f6017c00282eb00750016003800d001200040028bed25ca2a1a002c007001e000400187a700d22daa000c00f000a0004001800b01a60be409c82128003001400780d30006002c01d82eb0002004c0a492d9027d004e00387a701b900061ef804f008a14e42bf881b228a085c4b18001006a24cc1fb8040800b001c006800f000616e434880190026002c00287a71a0d003e003801b002a003c972804c8037001c00a800f25ca11745dd4015825e003400b865b00160054069814111ad005600680170cb6134400685b9025e004e0098030801f003c006c249000e0074006801500f6006c02f401d800e003400a807b00be002c261814715cd0036006806915d1006ea53800b04260be4573400d8d220034600800a80330084003400d800e0664348800d0f4e001c03d80530016084401d4011973628ba005c00700f604bc005801100321a4406b81a1003613540d2401b800e025c009801a8033001c009818d00ae00640f2801d0386017c018835b25b206bc179803e803b02fc009858d2236135c0d04019800e196c0a28017034206ec03a819f01ee0d3403c4011800e002c097807b00220074003801f00be002400c808d01e10066003801f00be002401d80670266008c012806f0dae009c00c80a101c9009e009805b17da16e408b804900b213aa012c01301e62a2454385b90cc2011a011c00702a2031c0798a89150e14b4534401f8012001c009801f012e006a00fc007002600c400d8151151216e4079401d80221344003800b00f604bc0038013001e054400dc00700360252008c00700160024097865b00d21c1c0a280170e420044544401b811e1f7a008c007001206ec540801301e616e4018400b8016529c0084019803200ea008c12f03d2004c008400b800e01ec0cc805f07be04bc009865b028a25e40dd8075148603dc10980430062554c005401583d21174566400f801229dc22e80f2801b000c0cc4007800e00340aa800f0036005421c803b00da024400f801d00460144045401d81262e9200dc007023e0204054400f800e00340aa8069151e048400a801d007601dc007801b003f16e41a4801e803b05c465e87190c3202240338276801b000c006400f81da01940a94007800e048401d89010242000c0098015000e05c496c807100e63324041800f13d623ea007c013000607a49ee8010800f05c40908067000600ec00980150052015404d806b0cb6018c1ef800f005a001c546801d0016009401b8027079200ba012c171010e505c0f786c9009624e200ec64b115225640138086801700b493989570016011402782c30079003e02a806923b6004c00a803b02e202f40078061004a03bc02e80e70eb6274c01980e10096477c0e9801c8067004c0f48957002100a6034806b010a32f438c809d00e601f4016818f1712003a00dc01b05ea2d4a00dca1705d2281a007c0290396003c00d80d90071006609986610065001e03f8019000d027644d800680d7001c035807e80eb01d403f405f84ae017a029c25700a500de03f8037000d00161568004813718bc03f401d803a01fa04cc2ad1385025612b85aa81270ab417b4091855a0732045c2ad070d022615682a9000d021e2ab807e810b180c03f4027804e001a041c231000d002e0058d5c81030ab4641407980fe002c2044077855a059a039c83900fd01c6149807e80df567c03f406d855a0cfa032c2ad28d1018642d800680bb0a5c03f4059820a01fa02ac62700fd013e0058f5280970984003404980163b32023c00b1f9d01160058fc68087002c763404180163ea201fc00b1f2100f60058f788073002c7a5403580163eca019c00b1d9500c60058fc8805b0b2c03f402980163e6a00fc00b1f41006e0058416802b00ec001811500ce006c00a8069151e0d9c616801e8037005408a80030592006401d862f00da0ff200cc00b000600ec28d80771f8e3f247a982050a4a3eca008c00b202100360cc8003023d002e005807f006a00ec008801b0052032c0118637001601fc01a803b0022006c014818505760034158801307be006401f893514bd00a601a803b001601fc008801b05760034158800300260f7c049804b251600fc1828e688033000c547806300820b6444486190fba0aa408a4011806a00ec0018013001601fc01883f7002246742cc8019005a09ac02f82f9022e11dc4f580608033000c8ed8069151e00a4282870703450046018803500660fdc005807f00760afc1588003002601243f391cf03da1084059816500323bcc7768ef11dde15bc3308489002100ce01880350aee000c00580691b2600d40018031151e0fdc005803b036e00ca018c00b00624674020804f00fe00d401d82b10006004c01c826b00be0be401e804303fe0154023838d008a001409b404580824b640228cf31e5a16bc1888fe08087002c03f803b05620f7c52f8042807b01044c9403980fe27ec4c98473008900c601a803b001601fc02782bf0562004c1ef806700b209ac02f82f90062100c178816500323bac76780c1007a) (ReplayFast.packedGroup 0 0x2400080050075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37318 : (runProg 6 (evenMask 217) (s37318,get4 s37318 0) p37318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h40 h48 h68 h76 h84 h86 h88 h102 h104 h106 h112 h116 h122
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R (R Z7359 u83 83) u116 116),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1886,Z6032,Z1886,Z1886⟩,⟨(R u40 Z2876 40),(R Z6690 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4026,(R Z7637 u92 92),(R u65 Z232 65)⟩,⟨Z1241,(R (R Z5179 u48 48) u112 112),Z1241,Z1241⟩,⟨(R Z2131 u106 106),(R Z6159 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z483,(R (R Z4406 u48 48) u112 112),(R Z7766 u116 116),Z483⟩,⟨Z1447,(R (R Z5503 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2339,(R Z6302 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3292 127),(R Z7110 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z706,(R Z4738 u76 76),Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5694 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6523 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3538,(R (R Z7227 u82 82) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7430 u92 92),(R u65 Z25 65)⟩,⟨Z1027,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1027,Z1027⟩,⟨(R u102 Z1957 102),Z6064,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2956 113),Z6892,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4100 u76 76),(R Z7663 u92 92),(R u102 Z282 102)⟩,⟨Z1280,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1280,Z1280⟩,⟨Z2191,(R Z6194 u82 82),Z2191,Z2191⟩,⟨(R Z3203 u58 58),Z7007,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4498 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,Z5539,Z1497,Z1497⟩,⟨(R u102 Z2382 102),Z6344,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3372,Z7131,Z3372,Z3372⟩⟩,⟨⟨Z722,(R (R Z4845 u48 48) u112 112),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5749 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6552,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3587,(R Z7246 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,Z7459,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1083,(R Z5083 u86 86),Z1083,Z1083⟩,⟨(R u40 Z1980 40),Z6095,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3024 63),(R Z6913 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4170,(R Z7694 u116 116),(R u79 Z344 79)⟩,⟨Z1305,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1305,Z1305⟩,⟨Z2241,(R (R Z6223 u82 82) u116 116),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R Z7044 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,(R (R Z4574 u48 48) u112 112),Z618,Z618⟩,⟨Z1514,(R (R Z5594 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2515 49),Z6442,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R Z7167 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),(R Z4908 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,(R Z5820 u106 106),Z1787,Z1787⟩,⟨(R Z2776 u38 38),(R Z6590 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,(R Z7279 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,Z7580,(R u68 Z174 68)⟩,⟨(R u88 Z1158 88),Z5125,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),Z6128,(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨Z3091,Z6941,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z437 65),(R Z4294 u86 86),Z7725,(R u65 Z437 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5406 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6258 u83 83),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7078,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,Z4682,Z682,Z682⟩,⟨Z1542,(R Z5637 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R (R Z6483 u92 92) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z7193 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4950 u76 76) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1819 40),(R (R Z5859 u48 48) u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2834 127),Z6654,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3670,(R Z7330 u83 83),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R Z7388 u83 83),(R u1 Z7 1)⟩,⟨Z889,(R Z4991 u76 76),Z889,Z889⟩,⟨(R Z1896 u38 38),(R Z6038 u83 83),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6695,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4038,(R Z7641 u92 92),(R u65 Z239 65)⟩,⟨Z1256,(R (R Z5189 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2137,(R (R Z6170 u82 82) u83 83),Z2137,Z2137⟩,⟨(R u127 Z3164 127),Z6984,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4418,(R Z7794 u116 116),(R Z506 u76 76)⟩,⟨Z1469,Z5510,Z1469,Z1469⟩,⟨Z2345,Z6308,Z2345,Z2345⟩,⟨(R u127 Z3299 127),(R (R Z7115 u92 92) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R (R Z4764 u48 48) u112 112),Z710,Z710⟩,⟨Z1629,(R (R Z5704 u48 48) u112 112),Z1629,Z1629⟩,⟨(R (R Z2645 u83 83) u116 116),Z6528,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3553,(R (R Z7232 u82 82) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7435,(R u65 Z30 65)⟩,⟨Z1048,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1048,Z1048⟩,⟨(R u102 Z1967 102),Z6072,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u122 Z2998 122),Z6897,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4114 u76 76),(R Z7674 u92 92),(R u102 Z291 102)⟩,⟨Z1286,(R Z5342 u86 86),Z1286,Z1286⟩,⟨Z2214,(R Z6199 u82 82),Z2214,Z2214⟩,⟨Z3213,Z7027,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),Z4524,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R (R Z5547 u48 48) u112 112),Z1502,Z1502⟩,⟨(R (R Z2397 u106 106) u112 112),Z6408,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3380,Z7135,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z728 15),Z4857,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1734 u38 38),(R (R Z5764 u48 48) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6559 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3594,(R Z7252 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7480 u116 116),(R u65 Z70 65)⟩,⟨Z1093,(R (R Z5098 u48 48) u112 112),Z1093,Z1093⟩,⟨Z2019,(R Z6104 u82 82),Z2019,Z2019⟩,⟨(R u127 Z3049 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4186,(R Z7702 u116 116),(R (R Z374 u4 4) u24 24)⟩,⟨(R u122 Z1321 122),(R Z5376 u86 86),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2246,(R Z6228 u82 82),Z2246,Z2246⟩,⟨(R u63 Z3239 63),(R Z7049 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4636 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1518,Z5598,Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R Z6454 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),(R Z4919 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R (R Z5832 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2781,Z6596,Z2781,Z2781⟩,⟨Z3639,(R Z7285 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3895,Z7586,(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1181 u83 83),(R (R Z5134 u48 48) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2084,Z6135,Z2084,Z2084⟩,⟨Z3096,Z6960,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),(R Z4306 u86 86),Z7736,(R u65 Z447 65)⟩,⟨Z1395,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1395,Z1395⟩,⟨Z2295,(R Z6270 u83 83),Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z7096,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,Z4698,Z690,Z690⟩,⟨Z1549,(R (R Z5648 u48 48) u112 112),Z1549,Z1549⟩,⟨(R u49 Z2544 49),Z6494,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R (R Z7199 u82 82) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z786 79),(R Z4966 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1824 40),(R (R Z5869 u48 48) u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2846 127),(R Z6662 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,(R (R Z7338 u83 83) u92 92),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7412,(R u1 Z12 1)⟩,⟨Z937,(R (R (R Z5008 u48 48) u76 76) u112 112),Z937,Z937⟩,⟨(R u102 Z1901 102),Z6050,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2932 49),(R Z6704 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z261,Z4048,(R Z7648 u92 92),Z261⟩,⟨Z1262,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1262,Z1262⟩,⟨Z2143,(R Z6176 u82 82),Z2143,Z2143⟩,⟨Z3177,(R Z6989 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4454 u48 48) u112 112),(R Z7815 u116 116),(R Z510 u106 106)⟩,⟨Z1479,Z5518,Z1479,Z1479⟩,⟨Z2355,Z6320,Z2355,Z2355⟩,⟨Z3320,Z7120,Z3320,Z3320⟩⟩,⟨⟨Z714,(R (R (R Z4795 u48 48) u86 86) u112 112),Z714,Z714⟩,⟨(R u88 Z1647 88),(R (R Z5728 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2669 u20 20),Z6538,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3560,(R (R Z7236 u82 82) u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z7440,Z35⟩,⟨Z1065,(R Z5054 u76 76),Z1065,Z1065⟩,⟨(R (R u102 Z1971 102) u104 104),Z6083,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u122 Z3009 122),(R Z6902 u82 82),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4136,(R Z7680 u92 92),(R u15 Z309 15)⟩,⟨Z1290,(R Z5351 u86 86),Z1290,Z1290⟩,⟨Z2224,(R Z6210 u82 82),Z2224,Z2224⟩,⟨Z3219,Z7032,Z3219,Z3219⟩⟩,⟨⟨Z577,(R (R Z4540 u48 48) u112 112),Z577,Z577⟩,⟨Z1506,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6420,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,Z7147,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4890 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1750 102),(R (R Z5775 u48 48) u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2744 113),Z6564,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R Z7259 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7486 u116 116),(R u1 Z104 1)⟩,⟨(R Z1098 u24 24),Z5105,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2027 u104 104),Z6112,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4262 u86 86),(R Z7709 u116 116),(R u88 Z393 88)⟩,⟨Z1341,(R Z5380 u86 86),Z1341,Z1341⟩,⟨Z2256,(R Z6242 u83 83),Z2256,Z2256⟩,⟨(R u63 Z3247 63),(R (R Z7056 u83 83) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1527,Z5606,Z1527,Z1527⟩,⟨(R u113 Z2530 113),(R Z6460 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R (R Z7180 u82 82) u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4939 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z5840 u106 106),Z1808,Z1808⟩,⟨(R u102 Z2791 102),Z6611,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3645,(R Z7294 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3986 u86 86),Z7603,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5146,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2105,Z6146,Z2105,Z2105⟩,⟨Z3124,Z6969,Z3124,Z3124⟩⟩,⟨⟨Z455,(R Z4344 u106 106),(R Z7745 u116 116),Z455⟩,⟨Z1401,(R Z5436 u106 106),Z1401,Z1401⟩,⟨Z2317,(R Z6278 u83 83),Z2317,Z2317⟩,⟨Z3264,Z7101,Z3264,Z3264⟩⟩,⟨⟨Z694,(R (R Z4714 u48 48) u112 112),Z694,Z694⟩,⟨Z1553,(R (R Z5659 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2551 49),Z6504,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,(R Z7217 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R (R Z4975 u48 48) u76 76) u112 112),Z811,Z811⟩,⟨Z1832,(R Z5887 u82 82),Z1832,Z1832⟩,⟨(R u127 Z2852 127),Z6668,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R Z7343 u83 83),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R Z7424 u92 92),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5014 u76 76) u106 106),Z943,Z943⟩,⟨Z1913,Z6058,Z1913,Z1913⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6888,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4078 u76 76),(R Z7656 u92 92),(R Z271 u38 38)⟩,⟨Z1268,(R Z5330 u86 86),Z1268,Z1268⟩,⟨Z2151,(R (R Z6188 u82 82) u92 92),Z2151,Z2151⟩,⟨(R Z3199 u58 58),(R Z6998 u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4466,(R Z7843 u116 116),(R u15 Z519 15)⟩,⟨Z1491,(R (R Z5528 u48 48) u112 112),Z1491,Z1491⟩,⟨(R (R Z2370 u38 38) u48 48),Z6334,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3327,(R Z7125 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z718,(R (R Z4822 u48 48) u112 112),Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5739 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u20 20),Z6547,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3574,(R Z7242 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7450 u116 116),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R Z5076 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1975 102),(R Z6090 u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6907 u82 82),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4146,Z7688,(R u79 Z335 79)⟩,⟨Z1296,(R Z5360 u86 86),Z1296,Z1296⟩,⟨Z2236,(R Z6218 u82 82),Z2236,Z2236⟩,⟨Z3223,(R Z7040 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z588,Z4550,Z588,Z588⟩,⟨Z1510,(R (R Z5582 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6434,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,Z7161,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4899 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1770,(R (R Z5784 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2768,Z6583,Z2768,Z2768⟩,⟨Z3617,(R Z7263 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R (R Z7575 u92 92) u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1141,Z5115,Z1141,Z1141⟩,⟨(R u40 Z2037 40),(R Z6123 u92 92),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3068,Z6935,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R Z4274 u86 86),(R Z7720 u116 116),(R u1 Z415 1)⟩,⟨Z1355,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1355,Z1355⟩,⟨(R Z2268 u48 48),(R Z6250 u83 83),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u127 Z3251 127),Z7069,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4670 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1533,Z5627,Z1533,Z1533⟩,⟨(R u113 Z2534 113),(R Z6474 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R Z7189 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4944 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1814,Z1814⟩,⟨Z2806,(R Z6619 u116 116),Z2806,Z2806⟩,⟨Z3661,(R (R Z7304 u83 83) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4002,(R Z7630 u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5156,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2121,Z6152,Z2121,Z2121⟩,⟨(R u63 Z3137 63),(R Z6974 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z475,Z4374,Z7759,Z475⟩,⟨Z1410,(R (R Z5469 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2327,(R Z6288 u83 83),Z2327,Z2327⟩,⟨(R u63 Z3269 63),Z7105,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,Z4726,Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5682,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6518,Z2594,Z2594⟩,⟨Z3527,(R Z7222 u82 82),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4979 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u68 Z1853 68),Z5935,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u40 Z2862 40),(R Z6680 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3722,(R (R Z7350 u83 83) u116 116),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7360 u83 83),(R u1 Z4 1)⟩,⟨(R Z886 u20 20),(R Z4988 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1892 u38 38),(R Z6034 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2881 u24 24),(R Z6691 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z4032,(R Z7638 u92 92),(R u65 Z233 65)⟩,⟨Z1242,(R (R Z5183 u48 48) u112 112),Z1242,Z1242⟩,⟨(R Z2133 u106 106),(R Z6160 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3154 127),(R Z6980 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z484,(R (R Z4408 u48 48) u112 112),Z7787,Z484⟩,⟨Z1452,(R (R Z5504 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2342,(R Z6303 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3294 127),(R Z7112 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z707,(R Z4740 u76 76),Z707,Z707⟩,⟨Z1606,(R (R Z5698 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z6524 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R (R Z7228 u82 82) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,(R (R Z7431 u92 92) u116 116),(R u65 Z26 65)⟩,⟨Z1037,(R (R Z5040 u76 76) u106 106),Z1037,Z1037⟩,⟨(R u102 Z1958 102),Z6066,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2958 113),Z6893,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,(R (R (R Z4106 u48 48) u76 76) u112 112),(R (R Z7664 u92 92) u116 116),Z284⟩,⟨Z1282,(R Z5339 u86 86),Z1282,Z1282⟩,⟨Z2198,(R Z6195 u82 82),Z2198,Z2198⟩,⟨(R u122 Z3208 122),(R Z7013 u116 116),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4500 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,Z5540,Z1499,Z1499⟩,⟨(R u102 Z2383 102),(R Z6402 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3375,Z7132,Z3375,Z3375⟩⟩,⟨⟨Z723,Z4847,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5750,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6554,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R Z7248 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3862,(R Z7465 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1084,Z1084⟩,⟨(R u40 Z1984 40),Z6096,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3025 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4174 u48 48) u112 112),Z7695,(R u79 Z346 79)⟩,⟨(R Z1310 u58 58),(R Z5371 u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2242,(R (R Z6224 u82 82) u116 116),Z2242,Z2242⟩,⟨(R u63 Z3235 63),(R Z7045 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4576 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,Z5595,Z1515,Z1515⟩,⟨(R u49 Z2518 49),Z6444,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3436,(R Z7170 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z745 79),(R Z4910 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,(R (R Z5824 u48 48) u112 112),Z1788,Z1788⟩,⟨(R Z2777 u38 38),(R Z6591 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3633,(R (R Z7280 u82 82) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3884,Z7582,(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 Z1159 88),Z5127,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6130,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R Z3092 u58 58),Z6942,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u86 86),(R Z7727 u116 116),(R u65 Z440 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z5408 u48 48) u86 86) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6260 u83 83),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3256 127),(R Z7079 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z686,Z4692,Z686,Z686⟩,⟨Z1545,(R (R Z5639 u48 48) u112 112),Z1545,Z1545⟩,⟨(R u113 Z2540 113),(R (R Z6484 u92 92) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7196 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4951 u76 76) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1820,(R (R Z5863 u48 48) u112 112),Z1820,Z1820⟩,⟨(R u127 Z2837 127),Z6655,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3689,(R (R Z7332 u83 83) u92 92),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R Z7390 u83 83),(R u1 Z8 1)⟩,⟨Z934,(R (R (R Z4998 u48 48) u76 76) u112 112),Z934,Z934⟩,⟨Z1897,(R Z6040 u83 83),Z1897,Z1897⟩,⟨Z2912,Z6696,Z2912,Z2912⟩⟩,⟨⟨Z244,Z4042,(R Z7643 u92 92),Z244⟩,⟨Z1257,(R Z5313 u86 86),Z1257,Z1257⟩,⟨Z2138,(R (R Z6172 u82 82) u83 83),Z2138,Z2138⟩,⟨(R u127 Z3165 127),Z6986,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4420,Z7808,(R (R Z507 u76 76) u106 106)⟩,⟨Z1470,Z5511,Z1470,Z1470⟩,⟨Z2347,Z6310,Z2347,Z2347⟩,⟨(R Z3316 u112 112),(R Z7116 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z711,(R Z4786 u86 86),Z711,Z711⟩,⟨(R Z1630 u24 24),(R (R Z5713 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,Z6534,Z2658,Z2658⟩,⟨Z3555,(R (R Z7233 u82 82) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3814,Z7436,(R u65 Z31 65)⟩,⟨Z1049,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1049,Z1049⟩,⟨(R u102 Z1968 102),Z6078,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u122 Z3002 122),(R Z6898 u116 116),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4118 u76 76),(R Z7676 u92 92),(R Z294 u86 86)⟩,⟨Z1287,(R (R Z5345 u86 86) u106 106),Z1287,Z1287⟩,⟨Z2217,(R Z6200 u82 82),Z2217,Z2217⟩,⟨(R u122 Z3214 122),(R Z7028 u116 116),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4526 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5550,Z1503,Z1503⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨Z3392,Z7140,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4864 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u38 38),Z5765,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6560 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7253 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7481,Z88⟩,⟨Z1094,Z5102,Z1094,Z1094⟩,⟨Z2022,(R Z6106 u83 83),Z2022,Z2022⟩,⟨(R u127 Z3050 127),(R Z6921 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4258 u86 86),Z7703,(R u88 Z382 88)⟩,⟨(R u122 Z1324 122),(R Z5377 u86 86),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2250,(R Z6234 u83 83),Z2250,Z2250⟩,⟨(R u63 Z3241 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4637,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R Z5601 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R Z6455 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R Z7177 u82 82) u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z749 79),(R Z4920 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,(R (R Z5833 u48 48) u112 112),Z1798,Z1798⟩,⟨(R u102 Z2782 102),Z6607,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3641,(R (R Z7287 u82 82) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3971,Z7592,(R (R u68 Z189 68) u76 76)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5138,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2093,Z6136,Z2093,Z2093⟩,⟨(R u122 Z3100 122),Z6961,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4310 u86 86),(R Z7738 u116 116),(R u65 Z449 65)⟩,⟨Z1397,(R Z5424 u106 106),Z1397,Z1397⟩,⟨Z2300,(R Z6272 u83 83),Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z7097,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z691,Z4706,Z691,Z691⟩,⟨(R Z1550 u86 86),(R (R Z5649 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),Z6495,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z7200 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z787 79),(R Z4968 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1826,(R (R Z5870 u48 48) u112 112),Z1826,Z1826⟩,⟨(R u127 Z2847 127),(R Z6663 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R (R Z7339 u83 83) u92 92),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7420 u116 116),(R u1 Z18 1)⟩,⟨(R Z939 u20 20),(R Z5009 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1905 102),Z6052,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6884 u82 82),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z264,(R Z4050 u76 76),(R (R Z7649 u92 92) u116 116),Z264⟩,⟨Z1264,(R Z5327 u86 86),Z1264,Z1264⟩,⟨Z2145,(R Z6182 u82 82),Z2145,Z2145⟩,⟨Z3191,Z6990,Z3191,Z3191⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4456 u48 48) u112 112),Z7835,(R (R Z511 u76 76) u106 106)⟩,⟨Z1480,Z5519,Z1480,Z1480⟩,⟨Z2358,Z6326,Z2358,Z2358⟩,⟨Z3324,Z7122,Z3324,Z3324⟩⟩,⟨⟨Z715,(R Z4796 u86 86),Z715,Z715⟩,⟨(R Z1655 u92 92),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2670 u20 20),Z6539,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3561,(R Z7238 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z7441 u116 116),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R Z5056 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6084,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6904 u82 82),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u15 Z314 15),Z4138,(R (R Z7682 u92 92) u116 116),(R u15 Z314 15)⟩,⟨Z1291,(R Z5352 u86 86),Z1291,Z1291⟩,⟨Z2229,(R Z6212 u82 82),Z2229,Z2229⟩,⟨(R u122 Z3220 122),(R Z7034 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z581,Z4542,Z581,Z581⟩,⟨Z1507,(R (R Z5573 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6426,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z7149 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4894 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1751 102),(R (R Z5779 u48 48) u112 112),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2745 113),Z6572,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R Z7260 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3876,(R Z7567 u92 92),(R Z113 u4 4)⟩,⟨(R Z1100 u24 24),(R Z5108 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2028 u104 104),Z6118,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6930 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4263 u86 86),Z7710,(R u88 (R u68 Z396 68) 88)⟩,⟨Z1343,(R Z5381 u86 86),Z1343,Z1343⟩,⟨Z2257,(R Z6244 u83 83),Z2257,Z2257⟩,⟨(R u127 Z3248 127),(R Z7057 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z5607,Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6462 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R Z7183 u82 82) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4940 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1809,Z1809⟩,⟨(R u102 Z2793 102),Z6612,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3647,(R (R Z7295 u83 83) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3994,(R Z7609 u116 116),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5147,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2107,Z6148,Z2107,Z2107⟩,⟨(R u63 Z3127 63),(R Z6971 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R (R Z4354 u48 48) u112 112),Z7746,Z459⟩,⟨Z1404,(R (R Z5439 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2318,(R Z6280 u83 83),Z2318,Z2318⟩,⟨(R u63 Z3265 63),Z7102,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,(R (R Z4716 u48 48) u112 112),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6510,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3517,(R Z7218 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4976 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1835 40),(R Z5907 u92 92),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2855,Z6674,Z2855,Z2855⟩,⟨Z3710,(R Z7344 u83 83),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R Z7425 u92 92),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5017 u48 48) u76 76) u112 112),Z1023,Z1023⟩,⟨Z1923,Z6060,Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R Z6889 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4084 u76 76),(R (R Z7657 u92 92) u116 116),(R Z272 u38 38)⟩,⟨Z1273,(R (R Z5333 u86 86) u106 106),Z1273,Z1273⟩,⟨Z2154,(R Z6190 u82 82),Z2154,Z2154⟩,⟨(R Z3200 u58 58),Z6999,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z525 15),Z4468,(R Z7846 u116 116),(R u15 Z525 15)⟩,⟨Z1494,Z5532,Z1494,Z1494⟩,⟨(R (R Z2372 u38 38) u48 48),Z6336,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3328,Z7126,Z3328,Z3328⟩⟩,⟨⟨Z719,Z4827,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5743 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6548,Z2700,Z2700⟩,⟨Z3575,(R Z7243 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7451,(R u1 Z44 1)⟩,⟨Z1075,(R Z5077 u86 86),Z1075,Z1075⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6091 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z6908 u82 82),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4158,Z7691,(R u79 Z340 79)⟩,⟨Z1299,(R Z5362 u86 86),Z1299,Z1299⟩,⟨Z2237,(R Z6219 u82 82),Z2237,Z2237⟩,⟨Z3227,(R (R Z7041 u82 82) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R Z589 u4 4),(R Z4564 u106 106),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1511,(R (R Z5583 u48 48) u112 112),Z1511,Z1511⟩,⟨(R u49 Z2510 49),Z6436,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z7163,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4900 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,(R (R Z5785 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2771,Z6584,Z2771,Z2771⟩,⟨Z3618,(R (R Z7269 u82 82) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R Z7576 u92 92),(R u65 Z127 65)⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R u40 Z2040 40),(R Z6124 u92 92),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3071,Z6936,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z420 1),(R Z4282 u86 86),Z7721,(R u1 Z420 1)⟩,⟨Z1361,(R (R Z5397 u86 86) u106 106),Z1361,Z1361⟩,⟨Z2276,(R Z6252 u83 83),Z2276,Z2276⟩,⟨(R u127 Z3252 127),(R Z7070 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4676,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R (R Z5628 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R Z6476 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R (R Z7190 u82 82) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z758,(R (R (R Z4945 u76 76) u86 86) u106 106),Z758,Z758⟩,⟨Z1815,(R (R Z5853 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R Z6620 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,(R Z7305 u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4006,(R Z7633 u92 92),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5168 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2122,Z6154,Z2122,Z2122⟩,⟨(R u63 Z3140 63),(R Z6976 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,Z4400,(R Z7760 u116 116),Z478⟩,⟨Z1413,(R (R Z5484 u48 48) u112 112),Z1413,Z1413⟩,⟨Z2328,Z6298,Z2328,Z2328⟩,⟨(R u63 Z3271 63),(R Z7107 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z703,Z4730,Z703,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5683 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),Z6519,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,(R Z7223 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u68 Z1859 68),Z5939,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u40 Z2865 40),Z6682,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3724,(R Z7351 u83 83),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7368 u83 83),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z4989 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1893 u38 38),(R Z6035 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2889 88),(R Z6692 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4034 u48 48) u112 112),(R Z7639 u92 92),(R u65 Z237 65)⟩,⟨Z1247,(R (R Z5187 u48 48) u112 112),Z1247,Z1247⟩,⟨(R Z2134 u106 106),Z6163,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3162 127),Z6982,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,Z4410,(R Z7788 u116 116),Z491⟩,⟨Z1464,(R (R Z5505 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2343,(R Z6304 u92 92),Z2343,Z2343⟩,⟨(R u127 Z3295 127),(R Z7113 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z708,(R (R (R Z4747 u48 48) u76 76) u112 112),Z708,Z708⟩,⟨(R Z1627 u24 24),(R (R Z5702 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z6526,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R (R Z7229 u82 82) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R Z7432 u92 92),(R u65 Z28 65)⟩,⟨Z1038,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1038,Z1038⟩,⟨(R u102 Z1959 102),Z6068,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u122 Z2992 122),Z6895,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7665 u92 92),(R u102 Z286 102)⟩,⟨Z1283,(R Z5340 u86 86),Z1283,Z1283⟩,⟨Z2210,(R Z6196 u82 82),Z2210,Z2210⟩,⟨(R u122 Z3209 122),Z7023,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,Z5541,Z1500,Z1500⟩,⟨Z2384,(R Z6404 u92 92),Z2384,Z2384⟩,⟨Z3376,Z7133,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z726 15),Z4851,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6556,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,(R Z7249 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7475,(R u65 Z66 65)⟩,⟨Z1085,(R Z5085 u86 86),Z1085,Z1085⟩,⟨Z2015,(R Z6102 u82 82),Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R Z6915 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R (R Z4176 u48 48) u112 112),Z7699,Z349⟩,⟨(R Z1311 u58 58),(R Z5372 u86 86),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2244,(R Z6226 u82 82),Z2244,Z2244⟩,⟨(R u63 Z3237 63),(R Z7047 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4624 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z5596,Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z6450 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R Z7173 u82 82) u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z746 79),(R Z4911 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,Z5825,Z1789,Z1789⟩,⟨(R Z2778 u38 38),(R Z6592 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3635,(R Z7281 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3885,Z7583,(R u84 (R u68 Z179 68) 84)⟩,⟨(R u88 Z1165 88),Z5128,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u48 48),Z6132,(R (R u40 (R Z2056 u38 38) 40) u48 48),(R (R u40 (R Z2056 u38 38) 40) u48 48)⟩,⟨(R Z3093 u58 58),(R Z6943 u116 116),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4298 u48 48) u86 86) u112 112),Z7728,(R u65 Z441 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6262 u83 83),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3257 127),Z7080,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,(R (R Z4694 u48 48) u112 112),Z688,Z688⟩,⟨(R Z1547 u86 86),(R (R Z5643 u48 48) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2541,(R Z6486 u92 92),Z2541,Z2541⟩,⟨Z3493,(R Z7197 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z764 15),(R Z4955 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1821,(R (R Z5864 u48 48) u112 112),Z1821,Z1821⟩,⟨(R u127 Z2840 127),Z6656,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3690,(R (R Z7333 u83 83) u92 92),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R (R Z7395 u83 83) u116 116),(R u1 Z9 1)⟩,⟨Z935,(R Z5001 u76 76),Z935,Z935⟩,⟨(R u102 Z1899 102),Z6042,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2927 49),(R Z6702 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,Z4044,(R Z7646 u92 92),Z247⟩,⟨Z1259,(R Z5314 u86 86),Z1259,Z1259⟩,⟨Z2140,(R Z6174 u82 82),Z2140,Z2140⟩,⟨(R u127 Z3166 127),Z6987,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4422,(R Z7809 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1471,(R Z5514 u106 106),Z1471,Z1471⟩,⟨Z2348,Z6311,Z2348,Z2348⟩,⟨Z3317,Z7118,Z3317,Z3317⟩⟩,⟨⟨Z712,(R Z4788 u86 86),Z712,Z712⟩,⟨(R Z1631 u24 24),Z5715,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,Z6535,Z2664,Z2664⟩,⟨Z3557,(R (R Z7234 u82 82) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,Z7438,(R u65 Z32 65)⟩,⟨Z1063,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1063,Z1063⟩,⟨(R u102 Z1969 102),Z6080,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u122 Z3004 122),Z6899,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z300,(R Z4126 u86 86),(R Z7678 u92 92),Z300⟩,⟨Z1288,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1288,Z1288⟩,⟨Z2219,(R Z6203 u82 82),Z2219,Z2219⟩,⟨(R u122 Z3215 122),Z7029,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4534,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R (R Z5562 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6411,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3393,Z7141,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4879 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,(R Z5768 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2739 113),Z6562,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R (R Z7254 u82 82) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R Z7483 u116 116),(R u1 Z100 1)⟩,⟨Z1095,Z5103,Z1095,Z1095⟩,⟨(R Z2024 u104 104),(R Z6108 u83 83),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6923 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4259 u86 86),Z7706,(R u88 (R u68 Z385 68) 88)⟩,⟨(R u122 Z1333 122),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2251,(R Z6235 u83 83),Z2251,Z2251⟩,⟨(R u63 Z3242 63),(R Z7051 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4652 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R (R Z5604 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R Z6456 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R (R Z7178 u82 82) u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4937 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,(R (R Z5834 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u102 Z2787 102),Z6608,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3642,(R Z7288 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,(R Z3974 u76 76),(R Z7594 u116 116),Z194⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5141 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2095,Z6139,Z2095,Z2095⟩,⟨(R u122 Z3109 122),Z6966,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4312 u86 86),Z7739,(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5427 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2303,(R Z6274 u83 83),Z2303,Z2303⟩,⟨(R u127 Z3261 127),Z7098,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z692,(R (R Z4710 u48 48) u112 112),Z692,Z692⟩,⟨(R Z1551 u86 86),Z5650,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2547 49),Z6496,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R (R Z7215 u82 82) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z792 79),(R Z4969 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1829 40),(R (R Z5871 u48 48) u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2849 127),(R Z6664 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7421,(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5010 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1906 102),(R Z6054 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6885 u83 83),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4058 u76 76) u86 86),(R Z7650 u92 92),(R Z269 u38 38)⟩,⟨Z1265,(R Z5328 u86 86),Z1265,Z1265⟩,⟨Z2147,(R Z6184 u82 82),Z2147,Z2147⟩,⟨Z3197,Z6992,Z3197,Z3197⟩⟩,⟨⟨Z512,Z4458,(R Z7837 u116 116),Z512⟩,⟨Z1481,Z5521,Z1481,Z1481⟩,⟨Z2367,Z6330,Z2367,Z2367⟩,⟨Z3325,Z7123,Z3325,Z3325⟩⟩,⟨⟨Z716,(R (R Z4809 u48 48) u112 112),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u20 20),Z6540,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3563,(R Z7239 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z7442,(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R Z5074 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6086,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u122 Z3013 122),(R (R Z6905 u82 82) u92 92),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u15 Z317 15),Z4140,(R Z7683 u92 92),(R u15 Z317 15)⟩,⟨Z1293,(R Z5353 u86 86),Z1293,Z1293⟩,⟨Z2230,(R Z6214 u82 82),Z2230,Z2230⟩,⟨(R u122 Z3221 122),(R (R Z7037 u82 82) u83 83),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z586 u4 4),Z4544,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1508,(R (R Z5577 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6430,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7158,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z737 15),Z4896,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1762 u106 106),Z5780,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2750,Z6580,Z2750,Z2750⟩,⟨Z3615,(R Z7261 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R Z7568 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1102 u24 24),(R (R Z5111 u48 48) u112 112),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨(R u127 Z3062 127),Z6933,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4266 u86 86),Z7718,Z406⟩,⟨Z1344,(R (R Z5390 u86 86) u106 106),Z1344,Z1344⟩,⟨Z2258,(R (R Z6246 u83 83) u92 92),Z2258,Z2258⟩,⟨(R u127 Z3249 127),(R Z7058 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,(R (R Z5613 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R Z6464 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4941 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1812,Z1812⟩,⟨(R u102 Z2796 102),Z6616,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3649,(R Z7296 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3996,(R Z7624 u116 116),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5150 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2108,Z6150,Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R Z6972 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z471,(R (R Z4356 u48 48) u112 112),Z7755,Z471⟩,⟨Z1406,(R (R Z5450 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2319,(R (R Z6282 u83 83) u116 116),Z2319,Z2319⟩,⟨(R u63 Z3266 63),Z7103,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z696,(R (R Z4718 u48 48) u112 112),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5668 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z6512,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3521,(R Z7219 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4977 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1846,Z5911,Z1846,Z1846⟩,⟨Z2859,Z6676,Z2859,Z2859⟩,⟨Z3716,(R Z7347 u83 83),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R Z7426 u92 92),(R u65 Z23 65)⟩,⟨Z1025,(R Z5019 u76 76),Z1025,Z1025⟩,⟨(R u102 Z1955 102),Z6062,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2953 113),Z6890,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4096 u76 76) u106 106),(R Z7658 u92 92),(R Z273 u38 38)⟩,⟨Z1274,(R Z5334 u86 86),Z1274,Z1274⟩,⟨(R Z2161 u58 58),(R Z6191 u82 82),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3201,Z7004,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z529 15),Z4470,(R Z7849 u116 116),(R u15 Z529 15)⟩,⟨Z1495,(R Z5535 u106 106),Z1495,Z1495⟩,⟨(R Z2373 u38 38),(R Z6338 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3342,Z7128,Z3342,Z3342⟩⟩,⟨⟨Z720,(R (R Z4834 u48 48) u112 112),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5747 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6550,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R Z7244 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7456,(R u1 Z45 1)⟩,⟨Z1081,(R Z5078 u86 86),Z1081,Z1081⟩,⟨Z1977,(R Z6092 u116 116),Z1977,Z1977⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z6911 u82 82),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4162 u106 106),Z7692,(R u79 Z341 79)⟩,⟨Z1300,(R Z5363 u86 86),Z1300,Z1300⟩,⟨Z2238,(R Z6220 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3232 63),(R Z7042 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z590 u4 4),Z4566,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1512,Z5587,Z1512,Z1512⟩,⟨(R u49 Z2511 49),(R Z6438 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R Z7164 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4905 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,(R Z5817 u106 106),Z1783,Z1783⟩,⟨(R Z2774 u38 38),Z6586,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,(R Z7270 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,Z7578,(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z5120 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2049 40),Z6126,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3079,Z6937,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4286 u86 86) u106 106),Z7723,(R u1 Z426 1)⟩,⟨Z1364,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1364,Z1364⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6254 u83 83),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),Z7071,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4678 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1538,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1538,Z1538⟩,⟨(R u113 Z2536 113),(R Z6478 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7191 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R (R Z5857 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6623,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z7321 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4008,(R Z7634 u92 92),(R u65 Z226 65)⟩,⟨Z1236,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1236,Z1236⟩,⟨Z2125,Z6156,Z2125,Z2125⟩,⟨(R u127 Z3151 127),(R Z6977 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z480,Z4402,Z7761,Z480⟩,⟨(R Z1416 u20 20),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2329,Z6299,Z2329,Z2329⟩,⟨(R u63 Z3273 63),(R Z7108 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z704,(R (R Z4735 u76 76) u86 86),Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6520,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,(R (R Z7224 u82 82) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4981 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5943 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2870,Z6683,Z2870,Z2870⟩,⟨Z3726,(R Z7353 u83 83),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R (R Z7374 u83 83) u116 116),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R Z4990 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1894 u38 38),(R Z6036 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2900 88),Z6694,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4036 u48 48) u112 112),(R (R Z7640 u92 92) u116 116),(R u65 Z238 65)⟩,⟨Z1248,(R (R Z5188 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨(R u127 Z3163 127),Z6983,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,Z4412,Z7789,Z502⟩,⟨Z1465,Z5509,Z1465,Z1465⟩,⟨Z2344,Z6306,Z2344,Z2344⟩,⟨(R u127 Z3297 127),(R Z7114 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z709,(R Z4749 u76 76),Z709,Z709⟩,⟨(R Z1628 u24 24),(R (R Z5703 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),Z6527,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R (R Z7230 u82 82) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,Z7434,(R u65 Z29 65)⟩,⟨Z1046,(R Z5044 u76 76),Z1046,Z1046⟩,⟨(R u102 Z1960 102),Z6070,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u122 Z2995 122),Z6896,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4110 u76 76),(R Z7673 u92 92),(R u102 Z288 102)⟩,⟨Z1285,(R Z5341 u86 86),Z1285,Z1285⟩,⟨Z2212,(R Z6198 u82 82),Z2212,Z2212⟩,⟨(R u122 Z3210 122),(R Z7024 u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4522,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z5544 u106 106),Z1501,Z1501⟩,⟨(R u102 Z2394 102),Z6406,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3378,(R Z7134 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4855 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1733 u38 38),Z5763,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6558 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3593,(R Z7251 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7479,(R u65 Z68 65)⟩,⟨Z1086,(R Z5087 u86 86),Z1086,Z1086⟩,⟨Z2016,(R Z6103 u82 82),Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R Z6917 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4178,Z7700,Z353⟩,⟨Z1320,(R (R Z5375 u86 86) u106 106),Z1320,Z1320⟩,⟨Z2245,(R Z6227 u82 82),Z2245,Z2245⟩,⟨(R u63 Z3238 63),(R Z7048 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4634 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1517,Z5597,Z1517,Z1517⟩,⟨(R u113 Z2525 113),(R Z6452 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R Z7175 u82 82) u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R (R Z5828 u48 48) u112 112),Z1796,Z1796⟩,⟨(R Z2779 u38 38),Z6595,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3637,(R (R Z7284 u82 82) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3886,(R Z7585 u116 116),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1171,(R Z5131 u106 106),Z1171,Z1171⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R Z3094 u58 58),Z6944,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7730 u116 116),(R u65 Z446 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5413 u48 48) u86 86) u112 112),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6264 u83 83),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R Z7095 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,(R (R Z4696 u48 48) u112 112),Z689,Z689⟩,⟨(R Z1548 u86 86),(R (R Z5647 u48 48) u112 112),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2542 49),(R Z6488 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R Z7198 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1823 40),(R (R Z5865 u48 48) u112 112),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2841 127),Z6660,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3691,(R (R Z7334 u83 83) u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R Z7411 u92 92),(R u1 Z11 1)⟩,⟨Z936,(R Z5002 u76 76),Z936,Z936⟩,⟨(R u102 Z1900 102),Z6044,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2930 49),(R Z6703 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z259,Z4046,(R Z7647 u92 92),Z259⟩,⟨Z1260,(R Z5316 u86 86),Z1260,Z1260⟩,⟨Z2141,(R Z6175 u82 82),Z2141,Z2141⟩,⟨Z3175,Z6988,Z3175,Z3175⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4444 u106 106),(R Z7812 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1478,(R (R Z5517 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2354,Z6312,Z2354,Z2354⟩,⟨Z3318,Z7119,Z3318,Z3318⟩⟩,⟨⟨Z713,(R (R Z4792 u86 86) u106 106),Z713,Z713⟩,⟨(R u88 Z1646 88),Z5716,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2668,Z6536,Z2668,Z2668⟩,⟨Z3559,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7439,(R u65 Z34 65)⟩,⟨Z1064,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1064,Z1064⟩,⟨(R u102 Z1970 102),Z6082,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u122 Z3006 122),(R (R Z6901 u82 82) u83 83),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4134,(R (R Z7679 u92 92) u116 116),(R u15 Z308 15)⟩,⟨Z1289,(R Z5350 u86 86),Z1289,Z1289⟩,⟨Z2223,(R Z6204 u82 82),Z2223,Z2223⟩,⟨(R u122 Z3216 122),(R Z7031 u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z568,(R (R Z4538 u48 48) u112 112),Z568,Z568⟩,⟨Z1505,(R Z5567 u106 106),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3394,(R Z7142 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3602,(R Z7255 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,Z7484,(R u1 Z102 1)⟩,⟨Z1096,Z5104,Z1096,Z1096⟩,⟨(R Z2025 u104 104),Z6110,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6927 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4260 u86 86),Z7707,(R u88 (R u68 Z391 68) 88)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5379 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2252,(R Z6236 u83 83),Z2252,Z2252⟩,⟨(R u63 Z3244 63),(R Z7055 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4654 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1525,Z5605,Z1525,Z1525⟩,⟨(R u113 Z2529 113),(R Z6459 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7179 u82 82) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4938 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1800,Z1800⟩,⟨Z2790,Z6610,Z2790,Z2790⟩,⟨Z3644,(R (R Z7290 u82 82) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3978,Z7595,(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5144 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2096,Z6140,Z2096,Z2096⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6968 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4316,Z7743,(R u65 Z452 65)⟩,⟨Z1400,Z5432,Z1400,Z1400⟩,⟨Z2304,(R Z6276 u83 83),Z2304,Z2304⟩,⟨(R u127 Z3263 127),Z7099,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z693,(R (R Z4712 u48 48) u112 112),Z693,Z693⟩,⟨(R Z1552 u86 86),(R Z5656 u106 106),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2548 49),Z6502,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R Z7216 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4972 u76 76) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1830 40),Z5883,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2850 127),Z6667,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R (R Z7341 u83 83) u92 92),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R Z7423 u92 92),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z5011 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,(R Z6056 u92 92),Z1911,Z1911⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6886,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4070 u76 76),(R Z7655 u92 92),(R Z270 u38 38)⟩,⟨Z1267,(R Z5329 u86 86),Z1267,Z1267⟩,⟨Z2149,(R (R Z6186 u82 82) u92 92),Z2149,Z2149⟩,⟨(R Z3198 u58 58),Z6996,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z518 15),Z4462,(R Z7840 u116 116),(R u15 Z518 15)⟩,⟨Z1482,(R Z5525 u106 106),Z1482,Z1482⟩,⟨(R (R Z2369 u38 38) u48 48),Z6331,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3326,Z7124,Z3326,Z3326⟩⟩,⟨⟨Z717,Z4815,Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2672 u20 20),Z6546,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3572,(R Z7240 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7444,(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R Z5075 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6088,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6906 u82 82),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R (R Z7685 u92 92) u116 116),(R u15 Z320 15)⟩,⟨Z1294,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1294,Z1294⟩,⟨Z2235,(R Z6216 u82 82),Z2235,Z2235⟩,⟨(R u122 Z3222 122),(R Z7038 u82 82),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R Z587 u4 4),Z4546,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1509,(R (R Z5581 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6431,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,Z7159,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4898 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1765,(R (R Z5783 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2753,Z6582,Z2753,Z2753⟩,⟨Z3616,(R (R Z7262 u82 82) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R Z7573 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z5114,Z1129,Z1129⟩,⟨(R u40 Z2036 40),(R Z6122 u92 92),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3063 127),(R Z6934 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4270 u86 86),Z7719,(R u1 Z414 1)⟩,⟨Z1349,(R Z5392 u86 86),Z1349,Z1349⟩,⟨Z2262,(R (R Z6248 u83 83) u92 92),Z2262,Z2262⟩,⟨(R u127 Z3250 127),(R (R Z7065 u83 83) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4662 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1532,Z5615,Z1532,Z1532⟩,⟨(R u113 Z2533 113),(R Z6472 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R (R Z7186 u82 82) u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4942 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1813,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1813,Z1813⟩,⟨(R Z2801 u86 86),(R Z6618 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3651,(R Z7297 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z218,Z3998,Z7625,Z218⟩,⟨(R u88 Z1228 88),(R (R Z5153 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2109,Z6151,Z2109,Z2109⟩,⟨(R u63 Z3136 63),(R Z6973 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z472,Z4368,Z7757,Z472⟩,⟨Z1407,(R (R Z5460 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2326,(R Z6286 u83 83),Z2326,Z2326⟩,⟨(R u63 Z3268 63),(R Z7104 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z697,(R (R Z4720 u48 48) u112 112),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5671,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6514,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3524,(R Z7221 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4978 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u68 Z1848 68),Z5915,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2860,(R Z6679 u116 116),Z2860,Z2860⟩,⟨Z3719,(R Z7348 u83 83),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R Z7429 u92 92),(R u65 Z24 65)⟩,⟨Z1026,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1026,Z1026⟩,⟨(R u102 Z1956 102),Z6063,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2955 113),Z6891,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4098 u76 76),(R Z7662 u92 92),(R u102 Z277 102)⟩,⟨Z1277,(R Z5335 u86 86),Z1277,Z1277⟩,⟨Z2189,(R Z6192 u82 82),Z2189,Z2189⟩,⟨(R Z3202 u58 58),(R Z7006 u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z530 15),Z4494,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1496,(R (R Z5538 u48 48) u112 112),Z1496,Z1496⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6339 u116 116),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3366,Z7129,Z3366,Z3366⟩⟩,⟨⟨Z721,Z4836,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5748 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6551,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3585,(R (R Z7245 u82 82) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3860,(R Z7458 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R (R Z5081 u86 86) u106 106),Z1082,Z1082⟩,⟨(R u40 Z1978 40),Z6094,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3018,(R Z6912 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),(R Z4164 u106 106),Z7693,(R u79 Z343 79)⟩,⟨Z1302,(R (R Z5366 u86 86) u106 106),Z1302,Z1302⟩,⟨Z2240,(R (R Z6222 u82 82) u116 116),Z2240,Z2240⟩,⟨(R u63 Z3233 63),(R Z7043 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z591 u4 4),Z4568,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1513,(R Z5591 u106 106),Z1513,Z1513⟩,⟨(R u49 Z2514 49),(R Z6439 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,Z7165,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),(R Z4907 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1786,Z1786⟩,⟨Z2775,Z6588,Z2775,Z2775⟩,⟨Z3620,(R Z7278 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3882,Z7579,(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1154 u24 24),(R (R Z5123 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),Z6127,(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨Z3080,Z6940,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),(R Z4290 u86 86),(R Z7724 u116 116),(R u65 Z434 65)⟩,⟨Z1383,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1383,Z1383⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6256 u83 83),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7077,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R (R Z4680 u48 48) u112 112),Z671,Z671⟩,⟨Z1539,(R Z5636 u106 106),Z1539,Z1539⟩,⟨(R u113 Z2537 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7192 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4949 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R (R Z5858 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u63 Z2826 63),Z6624,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,(R Z7322 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4024 u106 106),(R Z7635 u92 92),(R u65 Z227 65)⟩,⟨Z1239,(R Z5177 u106 106),Z1239,Z1239⟩,⟨(R Z2130 u106 106),(R Z6158 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3152 127),(R Z6978 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z481,Z4404,(R Z7763 u116 116),Z481⟩,⟨(R Z1418 u20 20),(R (R Z5495 u48 48) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2338,Z6300,Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R Z7109 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z705,(R Z4737 u76 76),Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5692 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6522 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7225 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z881,(R (R Z4984 u76 76) u106 106),Z881,Z881⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u40 Z2871 40),Z6684,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3733,(R Z7357 u83 83),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37318 ok37318)
