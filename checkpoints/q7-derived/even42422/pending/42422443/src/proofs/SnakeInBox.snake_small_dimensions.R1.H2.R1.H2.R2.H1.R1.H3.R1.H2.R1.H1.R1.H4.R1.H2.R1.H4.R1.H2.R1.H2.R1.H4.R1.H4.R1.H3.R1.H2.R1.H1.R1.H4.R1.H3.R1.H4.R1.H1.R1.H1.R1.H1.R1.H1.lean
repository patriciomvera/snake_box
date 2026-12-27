import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 1098959680723877908) (lf 57349)) (node (lf 1826977) (lf 1135030264486920288) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 15033172032) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 105015709941810) (lf 16175194319) (lf 16175194319))) (node (node (lf 22541129293831) (lf 3309923) (lf 101167015542820) (lf 22541129293831)) (node (lf 101716168335497) (lf 9298086833846011674640) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804116164807) (lf 9150593984532266614870) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 1099000917913403462) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 1135014318145765392) (lf 101166478655530) (lf 9346855575561)) (node (lf 837769598262853778) (lf 8855193845887406506012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12987084341976450695248) (lf 909804096918732812) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139105067245805) (lf 74772159692808) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 963870385950048390) (lf 1008913531129298998) (lf 8707908135768241799218) (lf 963870385950048390)) (node (lf 1564847) (lf 8855446054063609479208) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 122609103093796) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 76971182948364) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3195211) (lf 8117450179329202356244) (lf 1204359)) (node (lf 4362346521) (lf 8264843985735028801552) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756686) (lf 1135043453861691456) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991999184976) (lf 1099000916571226162) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1812045835) (lf 3539313) (lf 107757508788260) (lf 1812045835)) (node (lf 12550791339) (lf 9298275985030361579536) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439179) (lf 666607518017028104) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 129757338239056) (lf 2039929) (lf 2039929))) (node (node (lf 79724123619464) (lf 136350381572120) (lf 1098976173398310960) (lf 79724123619464)) (node (lf 11437260579116744491030) (lf 10469670940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 882780298319101960) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 119859854393408) (lf 1098993770148298834) (lf 10537361547)) (node (lf 1459221259480481796) (lf 1080959575597252654) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 134148203995172) (lf 16175145189) (lf 16175145189)) (node (lf 3522841) (lf 7748434228663000907788) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 9002956945263654748180) (lf 4630618117)) (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 131955757547606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 990907372917112868) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 1116988373152940056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057755) (lf 1004413776705437704) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 1062972122370768988) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161240211) (lf 837761900606865448) (lf 1062957271447273520) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 6862972514117985091624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 122605479264276) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 1044936277747367944) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875768844) (lf 14631067738) (lf 9003074065242245660740) (lf 10478164982626875768844)) (node (lf 1630405) (lf 9298167915131978907694) (lf 1630405) (lf 1630405)) (node (lf 16846266603) (lf 882798991828877354) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 81367081975828) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 801734195516096548) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 1080943082922835984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045637) (lf 8265105228598277226574) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389599349) (lf 1098986074036666436) (lf 8389599349) (lf 8389599349))) (node (node (lf 3154255887) (lf 89619861864464) (lf 1098969576328527910) (lf 3154255887)) (node (lf 35737416572945) (lf 14630469656) (lf 35737416572945) (lf 35737416572945)) (node (lf 123160135155868) (lf 666609717040283660) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980599003) (lf 666607514057605128) (lf 16980599003) (lf 16980599003))) (node (node (lf 10470203538) (lf 107214061174830) (lf 1044956066809086000) (lf 10470203538)) (node (lf 12550824091) (lf 117659019165736) (lf 12550824091) (lf 12550824091)) (node (lf 1892455) (lf 122606686879780) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 9003056017858387312648) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345229) (lf 1135020368882270286) (lf 9003056058540317540434) (lf 14832345229)) (node (lf 12175256455500754599946) (lf 8855446061760190873654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 111063492804656) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 9002758786880050085908) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 801722102901522452) (lf 548869)) (node (lf 1826971) (lf 79169132363792) (lf 1826971) (lf 1826971)) (node (lf 113813078204559) (lf 1117005965339246656) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1004410480989077554) (lf 16040911055) (lf 16040911055))) (node (node (lf 9740061023700435124228) (lf 3228009) (lf 97861903990820) (lf 9740061023700435124228)) (node (lf 101166412513416) (lf 1080943082922999824) (lf 101166412513416) (lf 101166412513416)) (node (lf 2040023) (lf 9298240000213807661152) (lf 2040023) (lf 2040023)) (node (lf 8121147447) (lf 1044946171204460618) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175837705) (lf 10939269144) (lf 1062942977795948586) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 8264925057125391384604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450596896) (lf 1004423672578670604) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224719085) (lf 1062924286098178056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1261021641035644936) (lf 107214866481210) (lf 107764488208452) (lf 1261021641035644936)) (node (lf 11806492703664705503264) (lf 9298239969427482083368) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605860044900) (lf 14965932068) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178765) (lf 747674507178983436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342667) (lf 8707754996888236507156) (lf 1335435)) (node (lf 6510092321) (lf 756683906530738192) (lf 6510092321) (lf 6510092321)) (node (lf 12396716473473078771728) (lf 123159127523406) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419347177) (lf 108864470450246) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5033517067) (lf 3408249) (lf 1062957271447273508) (lf 5033517067)) (node (lf 15772115115) (lf 1008892084880637976) (lf 15772115115) (lf 15772115115)) (node (lf 121510733373595) (lf 1004396184519131144) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 990907373118521426) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 878294296783290396) (lf 12348686384) (lf 1204243)) (node (lf 101717107957927) (lf 131951865233436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 1062924286098276360) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 131954482479168) (lf 8117477227315245695044) (lf 12550627467)) (node (lf 1630279) (lf 11677630510) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 105015709843494) (lf 16712081641) (lf 16712081641)) (node (lf 3440925) (lf 101164465651724) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 8707908119275567382548) (lf 9463472261)) (node (lf 56628540203047) (lf 819734301314039824) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361344659) (lf 131956025983066) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 107764957970500) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094170578948) (lf 3506559) (lf 1044956066809085988) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 12482723864) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 990866691188293640) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018089) (lf 1099005865245966440) (lf 17249018089) (lf 17249018089))) (node (node (lf 46730922074131) (lf 927848736896958504) (lf 1062958370958917680) (lf 46730922074131)) (node (lf 16644513974) (lf 100066832859176) (lf 16644513974) (lf 16644513974)) (node (lf 7315693637) (lf 990896931314827284) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 9002893888271801679880) (lf 2105473) (lf 2105473))) (node (node (lf 10537361549) (lf 16107462768) (lf 9003002008747719229510) (lf 10537361549)) (node (lf 1630345) (lf 102266795671606) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 990896932791222314) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 891794094777729044) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 990885382684229668) (lf 4765048839)) (node (lf 1384489) (lf 9664364560) (lf 1384489) (lf 1384489)) (node (lf 12544308438262509879364) (lf 9298167932724164952142) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566565) (lf 1004413780866187334) (lf 8389566565) (lf 8389566565))) (node (node (lf 5301723143) (lf 927831143100301328) (lf 882806693175001126) (lf 5301723143)) (node (lf 11215908654132681310224) (lf 16912449560) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1826911) (lf 122604942032908) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 828743704423596040) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1099008059235991600) (lf 1237015)) (node (lf 1532061) (lf 136350717116456) (lf 1532061) (lf 1532061)) (node (lf 7047274535) (lf 6375735332) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 828743704692031500) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 123158389325908) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 12482936890) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 6375997488) (lf 16175177957) (lf 16175177957)) (node (lf 3424567) (lf 765693305882492948) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 101165002522644) (lf 286739)) (node (lf 1826959) (lf 1080943082922508304) (lf 1826959) (lf 1826959)) (node (lf 999912930287337614) (lf 138546787287104) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 105015306485810) (lf 1974385) (lf 1974385))) (node (node (lf 11342520455) (lf 3195245) (lf 1098976173398310948) (lf 11342520455)) (node (lf 1044936279962468488) (lf 9298122862643030704144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51133398278219) (lf 107764958093380) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 1062972121162809418) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509398537) (lf 13086916632) (lf 9002812842170206535722) (lf 44533509398537)) (node (lf 7852040213) (lf 102265050841116) (lf 7852040213) (lf 7852040213)) (node (lf 1153045214564941984) (lf 1062926485121916940) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050845) (lf 828753600028393480) (lf 17249050845) (lf 17249050845))) (node (node (lf 1946378259) (lf 1080966176089964602) (lf 1098986073566904388) (lf 1946378259)) (node (lf 680003) (lf 8855256906177794457646) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 120952655151140) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326221) (lf 101164465389580) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 9002920916466635718676) (lf 7158066364012550996100)) (node (lf 123156108116112) (lf 8264898028930557345808) (lf 123156108116112) (lf 123156108116112)) (node (lf 63227757764691) (lf 14362001492) (lf 63227757764691) (lf 63227757764691)) (node (lf 140753663541484) (lf 122609640865874) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624254603) (lf 3539321) (lf 1098987168514752548) (lf 13624254603)) (node (lf 15906201741) (lf 11274616856) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855771) (lf 105015709597704) (lf 138003407855771) (lf 138003407855771)) (node (lf 1693423836756607080) (lf 1062964968028889170) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5570453523) (lf 13087506460) (lf 129754720993328) (lf 5570453523)) (node (lf 135802102669479) (lf 8265069172313467502620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 801715505831755784) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069837) (lf 13826023502) (lf 1098986069003206724) (lf 51129237069837)) (node (lf 12027736546106338197510) (lf 131953073193006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063144) (lf 1004418176765280294) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408159) (lf 7748515293456293724172) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 801731996492808228) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 102264245534736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1089990970752647314) (lf 138553498501216) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 990899676537126980) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 107212047581200) (lf 1099005860212703268) (lf 10537246859)) (node (lf 1071961176664227982) (lf 119852807749656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718556701) (lf 1044957718224109576) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 5460866824533992112136) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 981877088682983464) (lf 1098989367538040880) (lf 46731190542357)) (node (lf 1531963) (lf 11274813480) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 1044916484390510612) (lf 6778560549) (lf 6778560549)) (node (lf 8658067521) (lf 1062924286098538504) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813397) (lf 16912769148) (lf 9003002010946742485066) (lf 10805813397)) (node (lf 15637979273) (lf 12214501430) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 1062942977796333610) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 1044916484390027284) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 107756703318052) (lf 13355786375)) (node (lf 26940786663433) (lf 131951059927056) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834326425623) (lf 1008926169741606996) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 1004418178912763974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745239183) (lf 981874338628845584) (lf 882796791798988838) (lf 11745239183)) (node (lf 7717969971) (lf 123151745450008) (lf 7717969971) (lf 7717969971)) (node (lf 778319) (lf 122604942131212) (lf 778319) (lf 778319)) (node (lf 68727732084829) (lf 8559955857719852957704) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838675991) (lf 1080971124630487086) (lf 8117459203021131530290) (lf 5838675991)) (node (lf 16912957596) (lf 8855364989270316662824) (lf 16912957596) (lf 16912957596)) (node (lf 16577798375) (lf 107764957872164) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 7748299120674179547148) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 1053955576127045770) (lf 136351925076026) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 120952655151152) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 882786895388868628) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1062950677062189076) (lf 1204357)) (node (lf 2214830097) (lf 702640711002193936) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 1080987063388209216) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 1044940128856637490) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342585993) (lf 3285391) (lf 120958627840036) (lf 11342585993)) (node (lf 10994520702000933650442) (lf 8855446040869469945872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51133398212635) (lf 127556167467103) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880247) (lf 122609640030288) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724190736521) (lf 123156241842200) (lf 882803388063301680) (lf 79724190736521)) (node (lf 169332575600660) (lf 1080949679992602652) (lf 169332575600660) (lf 169332575600660)) (node (lf 942187) (lf 122605478903828) (lf 942187) (lf 942187)) (node (lf 16980484317) (lf 8560036922513145774088) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959644179) (lf 1597504) (lf 127555697705040) (lf 3959644179)) (node (lf 1728707) (lf 11677466670) (lf 1728707) (lf 1728707)) (node (lf 132506789404841) (lf 127558314950692) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375385) (lf 1044912086343614476) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 1062930883168305172) (lf 2483101701)) (node (lf 352291) (lf 783705504295010320) (lf 352291) (lf 352291)) (node (lf 102158438020456222141603906) (lf 16643981396) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 129755191378028) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 115454224498724) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 11677319192) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029609626) (lf 891817738707189768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130793) (lf 1099000918718709842) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 107757508788272) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8855419025868775440412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 1004411578487455764) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 882806691161735176) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 1597524) (lf 8560280149878373056580) (lf 85837127537679366701088780)) (node (lf 13893165191) (lf 1080959575597416494) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 93464864096298) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 1098955282677628940) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 990883183660941348) (lf 1006706695)) (node (lf 100616656707719) (lf 79170474868752) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995624981) (lf 963883575726997582) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 1044957722250641476) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 702640716170477700) (lf 878294295977984016) (lf 882796790993518630) (lf 702640716170477700)) (node (lf 62125695688745) (lf 138546787123224) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709890977949) (lf 1098983321566609416) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255266907) (lf 828739306377019400) (lf 8255266907) (lf 8255266907))) (node (node (lf 1946329093) (lf 1080971124227833896) (lf 129749620490288) (lf 1946329093)) (node (lf 11585104751532957909034) (lf 1116985074618204200) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443613413) (lf 1062972117538930708) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 8560280116893024223240) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832378013) (lf 1008919577168183374) (lf 1098999263142838352) (lf 14832378013)) (node (lf 58829979639883) (lf 131953610063926) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639371844329750628) (lf 14966784048) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506479) (lf 6567788569145960087572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 120952453464100) (lf 13356032135)) (node (lf 57727649128485) (lf 7896134284241535614992) (lf 57727649128485) (lf 57727649128485)) (node (lf 12618104422856248573974) (lf 1135039055815114836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 138555110105330) (lf 1044957722384859206) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706439) (lf 1080953530431176720) (lf 891803991053746214) (lf 13892706439)) (node (lf 102816619585683) (lf 6420223628153316507676) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827023) (lf 882782499154460684) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619436) (lf 74770012209160) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642899) (lf 13087719478) (lf 1044932977064804402) (lf 14429642899)) (node (lf 516151) (lf 1116985074618368040) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 108858027065380) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 9002677717688710758412) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 1080987066810892384) (lf 1319067) (lf 1319067)) (node (lf 44535523139655) (lf 13825065024) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 129755190755376) (lf 7449927727) (lf 7449927727)) (node (lf 3375425) (lf 945837291111579668) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 828760197903564820) (lf 90117)) (node (lf 1269911) (lf 702640708586242064) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 16107044928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 101167015911474) (lf 16175194287) (lf 16175194287))) (node (node (lf 13745036271621) (lf 3342691) (lf 882803388063301668) (lf 13745036271621)) (node (lf 128105521160359) (lf 963849490866536464) (lf 128105521160359) (lf 128105521160359)) (node (lf 9076798001593970114710) (lf 9150666042126304673878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 122609103142986) (lf 8121147507) (lf 8121147507))) (node (node (lf 26939175854093) (lf 107213658325016) (lf 882798990016774186) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 783712101364776988) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12986944728738600452128) (lf 1004413776973873164) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980599029) (lf 945830694041714696) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330320810210796666888) (lf 1080963977066709046) (lf 9003056040948131495986) (lf 10330320810210796666888)) (node (lf 1441187619047604256) (lf 9150593959243499175976) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642343) (lf 5369225252) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 945832893064970252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3244363) (lf 8560172037099036901396) (lf 1335431)) (node (lf 6509830169) (lf 8855139796094808195088) (lf 6509830169) (lf 6509830169)) (node (lf 1513262256791076880) (lf 13825114190) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 111225898279995991998988336) (lf 107764958822468) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2885787659) (lf 3277173) (lf 945863679390810148) (lf 2885787659)) (node (lf 11745452171) (lf 783712100156669976) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139091) (lf 1004384089891045384) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393833) (lf 134148203872319) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87970662170764) (lf 138549404860440) (lf 107764488110128) (lf 87970662170764)) (node (lf 11437512784544503578662) (lf 117658213859356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1990885) (lf 105013292957716) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 74772159791112) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 123156241842240) (lf 1098999267706437724) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 1116988373153087534) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 134155384815652) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244315) (lf 8117369110137863028748) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 8560280123490093989908) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 136353804124246) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 909834889686761540) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 1044950569250865188) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 1135002771930857496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555816989) (lf 105012487913480) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114409) (lf 1099000919389798492) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161436819) (lf 92369916002344) (lf 1098986069003108400) (lf 14161436819)) (node (lf 136901614297257) (lf 783718698434543656) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 945860935041040404) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 1098979473275912200) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 14631329882) (lf 945864778902536262) (lf 86322065875085)) (node (lf 15637995717) (lf 9150666020136072118318) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 1004410480452206634) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 801722100888141844) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 101166478606372) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1116971880478670864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 9150548944137946316878) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306045013) (lf 1098986069003329604) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 107212047908880) (lf 828760199111524390) (lf 5301739535)) (node (lf 62126769446953) (lf 15033171992) (lf 62126769446953) (lf 62126769446953)) (node (lf 1135030266232520860) (lf 1004384090159480844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 6124985639985762959368) (lf 16846315739) (lf 16846315739))) (node (node (lf 10000416900) (lf 11678277678) (lf 1098999263142838320) (lf 10000416900)) (node (lf 16845856947) (lf 119858042454056) (lf 16845856947) (lf 16845856947)) (node (lf 7449944167) (lf 105014769303588) (lf 7449944167) (lf 7449944167)) (node (lf 17249050849) (lf 666609713080860684) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117288054694580748428) (lf 117660831105108) (lf 9003056064037875679324) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 12482773050) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 111057050353712) (lf 16175177963) (lf 16175177963)) (node (lf 3506485) (lf 765693303735009300) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 8560090972305744085012) (lf 90119)) (node (lf 1237135) (lf 9663873040) (lf 1237135) (lf 1237135)) (node (lf 131405532717199) (lf 1135020364117164096) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 891817741525762098) (lf 16040911023) (lf 16040911023))) (node (node (lf 9740061028098481635332) (lf 3309929) (lf 990889780730806308) (lf 9740061028098481635332)) (node (lf 127555698237606) (lf 1116971880478834704) (lf 127555698237606) (lf 127555698237606)) (node (lf 2040033) (lf 122605479125012) (lf 2040033) (lf 2040033)) (node (lf 7986896951) (lf 1044957722653294666) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361882121) (lf 1335320) (lf 1098971775351783466) (lf 44531361882121)) (node (lf 3422855189) (lf 8855220867485170778140) (lf 3422855189) (lf 3422855189)) (node (lf 17248821469) (lf 1044912086343999500) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719069) (lf 1098953083654012936) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1261025489527685128) (lf 12483584058) (lf 945863686236028996) (lf 1261025489527685128)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 115455096930340) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195149) (lf 828753600296828940) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3359055) (lf 9002902902068126203924) (lf 1597579)) (node (lf 10805813393) (lf 92368640737296) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890756624) (lf 131955220676686) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731837160) (lf 122608835559494) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9597722763) (lf 3424633) (lf 1098986069003108388) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1080949679992307736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139035) (lf 105012487651336) (lf 138003542139035) (lf 138003542139035)) (node (lf 1693423836756623476) (lf 1004423677276291154) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1812111379) (lf 837759151358033948) (lf 115461069619248) (lf 1812111379)) (node (lf 101717107957911) (lf 136349911810076) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 1098953083654111240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 136350381572160) (lf 9002920942854914785348) (lf 14698111115)) (node (lf 47834057990151) (lf 117659421818926) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803241) (lf 122607895887910) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490077) (lf 1044936278015803404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 9003056024455457079316) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 100065222246416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1089990970954113218) (lf 138553095848026) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 122608700489796) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930116) (lf 3539327) (lf 1062970465587003428) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 524312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057749) (lf 1004423672310235144) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018041) (lf 1099005860212703327) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946329107) (lf 92369916166184) (lf 1098987168514752560) (lf 1946329107)) (node (lf 136351858475176) (lf 8264961092519480180776) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693605) (lf 990873288258060308) (lf 7315693605) (lf 7315693605)) (node (lf 8658067577) (lf 945830694042075144) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 16107724912) (lf 1098989367538090058) (lf 121506572230797)) (node (lf 15637995657) (lf 12214337590) (lf 15637995657) (lf 15637995657)) (node (lf 16846250187) (lf 1004423674591936554) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 909808493555646484) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 1098971775351734308) (lf 9597689991)) (node (lf 26940786663461) (lf 117657408552976) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308438262509879316) (lf 9298239990318203011150) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 108864469598278) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301985295) (lf 107212048072720) (lf 101166210482214) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 1008919572671741976) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 794719) (lf 1004393985764278284) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 7231790284410349322248) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 981891932828155950) (lf 882806693980307506) (lf 1677910035)) (node (lf 2072763) (lf 138549740404776) (lf 2072763) (lf 2072763)) (node (lf 7986798663) (lf 105015306240036) (lf 7986798663) (lf 7986798663)) (node (lf 1157563659344281824) (lf 7231790286609372577804) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 778273) (lf 131954482479188) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 117660227125306) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980517101) (lf 14965932080) (lf 16980517101) (lf 16980517101)) (node (lf 3506487) (lf 9002776801278559600660) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 945857086750343188) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 1116971880478343184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998050958) (lf 981902372551442496) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 945860937054306354) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 3244397) (lf 107764488110116) (lf 92918464454789)) (node (lf 127555698237576) (lf 8265123208911926280208) (lf 127555698237576) (lf 127555698237576)) (node (lf 67626206978131) (lf 122609103093823) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130775) (lf 1098989372571549770) (lf 16712130775) (lf 16712130775))) (node (node (lf 82208726765350394861289480) (lf 117658683621400) (lf 882806693443436586) (lf 82208726765350394861289480)) (node (lf 169328146415636) (lf 10469507100) (lf 169328146415636) (lf 169328146415636)) (node (lf 843877) (lf 1098983321835044876) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 7231871349203642138632) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946378251) (lf 524323) (lf 108863999836230) (lf 1946378251)) (node (lf 1614019) (lf 837765192497971246) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 122610311200804) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408145) (lf 882782497342357516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3490127) (lf 945837291111841812) (lf 1089541)) (node (lf 1335331) (lf 8855193839290336739344) (lf 1335331) (lf 1335331)) (node (lf 63228026200147) (lf 14630469716) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541480) (lf 122610311954524) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624270987) (lf 3187075) (lf 990902974870536228) (lf 13624270987)) (node (lf 1941645) (lf 1008898681950502936) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675210) (lf 882810539452432392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 1062972121699680338) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 134152767569968) (lf 10134659219)) (node (lf 135802102669463) (lf 981870486714220572) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 2105567) (lf 8117369107938839773192) (lf 2105567) (lf 2105567))) (node (node (lf 51129505521677) (lf 688163) (lf 8117513256112264724548) (lf 51129505521677)) (node (lf 12027736550504384708614) (lf 136351119769646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 1004423674323501094) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 9002893890470824935436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 101166210138148) (lf 13221666949)) (node (lf 100617059377319) (lf 837748701165731856) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056095482002) (lf 136355548954736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 1004423676336767044) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940485) (lf 734172510832263184) (lf 1099008059235991588) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 123151745286168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492374438441861204) (lf 1062954524547579912) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615731) (lf 630578717038575624) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677893637) (lf 981891932425502760) (lf 115454224498736) (lf 1677893637)) (node (lf 32439015923739) (lf 92364614402088) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 1044957719029415956) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 1098953083654373384) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 16913031292) (lf 990907372917112912) (lf 121506840682645)) (node (lf 1908873) (lf 117659958689846) (lf 1908873) (lf 1908873)) (node (lf 1941613) (lf 1098983323848310826) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 1062930883167944724) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 108856349163556) (lf 11208351879)) (node (lf 57727649128487) (lf 136349106503696) (lf 57727649128487) (lf 57727649128487)) (node (lf 65426780905495) (lf 1080987063388209236) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028069) (lf 990900776048754758) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 981891930814890000) (lf 7748515307749944885286) (lf 13892722831)) (node (lf 7718002739) (lf 1008926169741606936) (lf 7718002739) (lf 7718002739)) (node (lf 1843423) (lf 860285394758287372) (lf 1843423) (lf 1843423)) (node (lf 70926889558109) (lf 8707529810309797806088) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838659603) (lf 1135014320159031342) (lf 8707755013380910923826) (lf 5838659603)) (node (lf 1564735) (lf 963862685006069800) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 107758515421220) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8117234002149041668108) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 1008926174237950042) (lf 778263) (lf 778263)) (node (lf 1053962173196812426) (lf 138550948364346) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 122610311200816) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 891794094777827348) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1098979474081218580) (lf 1335429)) (node (lf 4362346525) (lf 85771570872336) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 1135030259721961536) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 1044957721042681906) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 756683911430455428) (lf 3441009) (lf 127555697704996) (lf 756683911430455428)) (node (lf 10994736881380318601250) (lf 9298167898639304491024) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 67626072694859) (lf 860264503768612872) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781975) (lf 122610311200848) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520417976457) (lf 123158389325848) (lf 97861903990832) (lf 88520417976457)) (node (lf 1499191) (lf 1116978477548437532) (lf 1499191) (lf 1499191)) (node (lf 876579) (lf 860278798225293332) (lf 876579) (lf 876579)) (node (lf 9445872513900345131228) (lf 9002758780282980319240) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 113260637044800) (lf 129754720993360) (lf 6107389979)) (node (lf 1613893) (lf 95663149285422) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 129755190755364) (lf 16712016103) (lf 16712016103)) (node (lf 3408153) (lf 1062926485121531916) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 1098959680724140052) (lf 4630585349)) (node (lf 417827) (lf 95667175669776) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 16912449620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 134153237889140) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 3416479) (lf 120952453726244) (lf 1155085)) (node (lf 26941189349391) (lf 927837185984806936) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956382669815962) (lf 891787499385962504) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130745) (lf 1044956066809110620) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 945863679390810160) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8855446047466539712540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 909832138022010900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 101164197216264) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875818004) (lf 14362001443) (lf 9003002007648207601732) (lf 10478164982626875818004)) (node (lf 14430036103) (lf 1116988373153251374) (lf 14430036103) (lf 14430036103)) (node (lf 8255266891) (lf 860285396771553322) (lf 8255266891) (lf 8255266891)) (node (lf 3195173) (lf 9002956940865608237068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1044926379994693668) (lf 1543577607)) (node (lf 127005875314855) (lf 963849490866372624) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135158341) (lf 1008919572671791182) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 1062957277017636932) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171471) (lf 878297594512916496) (lf 91264834207782) (lf 1171471)) (node (lf 35737416622097) (lf 13825064984) (lf 35737416622097) (lf 35737416622097)) (node (lf 139103053766813) (lf 1098953083654496264) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 7231754255613330292744) (lf 8255135803) (lf 8255135803))) (node (node (lf 5704491029) (lf 1134999476013858856) (lf 134148203872304) (lf 5704491029)) (node (lf 11585104751532957909018) (lf 1134999473396121640) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676933) (lf 1098983322371915796) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 8707854069482969071624) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312397) (lf 1008919579315667022) (lf 1099005860212703312) (lf 10537312397)) (node (lf 50033081278475) (lf 136351656640566) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868458) (lf 107764957872176) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211569) (lf 7231871355800711905300) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 127550328537124) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 8043708236831480463376) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134471) (lf 8265123247394833252438) (lf 14430134471) (lf 14430134471)) (node (lf 136355885498596) (lf 1062958370959122502) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892968591) (lf 1080971122617221136) (lf 9002920926362240368678) (lf 13892968591)) (node (lf 133603213631667) (lf 92369446043676) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843297) (lf 1004410478438940684) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619420) (lf 801715503818375176) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159239) (lf 107214598209590) (lf 1098976173398556722) (lf 12282159239)) (node (lf 516143) (lf 1134999473396285480) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 122608834625572) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 76969035464716) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 1080987068958376032) (lf 1319063) (lf 1319063)) (node (lf 61028331806795) (lf 688192) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449731119) (lf 129749620613168) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 990873288056373268) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7231925398996240449556) (lf 155653)) (node (lf 1269903) (lf 756683904919994384) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 16643981376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 882810542271004722) (lf 16040943823) (lf 16040943823))) (node (node (lf 22541666230281) (lf 3178857) (lf 891810587452260388) (lf 22541666230281)) (node (lf 128104447402121) (lf 981863889644453904) (lf 128104447402121) (lf 128104447402121)) (node (lf 1843415) (lf 9150593986731289870426) (lf 1843415) (lf 1843415)) (node (lf 8121147495) (lf 1004418179181199434) (lf 8121147495) (lf 8121147495))) (node (node (lf 26939175854089) (lf 107214061027352) (lf 93463857463338) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 95667980976156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695200) (lf 945832893937762316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599021) (lf 990866690986508296) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330320810210796666888) (lf 1080971125167358006) (lf 9003074055346641010738) (lf 10330320810210796666888)) (node (lf 1441222253865320480) (lf 9298167911833444024360) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642341) (lf 12818448420) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 990868890009763852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3260747) (lf 9002893894868871446548) (lf 1597575)) (node (lf 4362346513) (lf 9150287701274697891856) (lf 4362346513) (lf 4362346513)) (node (lf 1513271052884099088) (lf 117661569302606) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111225898279995991730552880) (lf 107764488331332) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5033271307) (lf 3252619) (lf 990899676335603748) (lf 5033271307)) (node (lf 15772016811) (lf 85766202163224) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439131) (lf 105012487553032) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621122665) (lf 134153237332048) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 87970662170760) (lf 138551552344088) (lf 108863999754288) (lf 87970662170760)) (node (lf 11437512784544503578646) (lf 119857237147676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876163) (lf 81370236190740) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 990866690986606600) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 123158389325888) (lf 1062977067757174888) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 1135002771931004974) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 860285396503117862) (lf 16712016101) (lf 16712016101)) (node (lf 3375389) (lf 8707664920497642422284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 8707854076080038838292) (lf 4630683653)) (node (lf 1368103) (lf 9150368766067990708240) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 138552827412566) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 909834883244310596) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206973497100812292) (lf 3408255) (lf 1062964968028782628) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 12214255640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725718605909) (lf 945830694914506760) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238713) (lf 1062977062656868447) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 108857020432432) (lf 7748434236364146507923)) (node (lf 12416630952) (lf 95668786282536) (lf 12416630952) (lf 12416630952)) (node (lf 7047258149) (lf 945837291984273428) (lf 7047258149) (lf 7047258149)) (node (lf 1958079) (lf 882780299124572168) (lf 1958079) (lf 1958079))) (node (node (lf 10537361557) (lf 15033720928) (lf 1098987168514834502) (lf 10537361557)) (node (lf 13356277897) (lf 9298239972726016966702) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 909832139498405930) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 101165002162196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 909820588183601188) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 1134986279256588304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045589) (lf 9298122896727891165262) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131109) (lf 1099000917779185732) (lf 8121131109) (lf 8121131109))) (node (node (lf 5301723147) (lf 10939924496) (lf 801731998506172454) (lf 5301723147)) (node (lf 62125695639569) (lf 16107044888) (lf 62125695639569) (lf 62125695639569)) (node (lf 138553297944732) (lf 105012755988492) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846315707) (lf 666607514862911496) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 13087653934) (lf 1062977062656868400) (lf 85771907383428)) (node (lf 16845856939) (lf 123156577386536) (lf 16845856939) (lf 16845856939)) (node (lf 7986815079) (lf 4228251684) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 666609713886167052) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 119859854393428) (lf 9003074078436385194076) (lf 270363)) (node (lf 12175328519691862294538) (lf 1080966172667019322) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 122609103093808) (lf 16980484331) (lf 16980484331)) (node (lf 3359031) (lf 6567806583544469602324) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 8707664924895688933396) (lf 155655)) (node (lf 1826967) (lf 79170474541072) (lf 1826967) (lf 1826967)) (node (lf 131405532684431) (lf 131948912214080) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 1004411580500721714) (lf 16040714415) (lf 16040714415))) (node (node (lf 92918464454791) (lf 3342697) (lf 1044932977064558628) (lf 92918464454791)) (node (lf 127554691580040) (lf 1134986279256752144) (lf 127554691580040) (lf 127554691580040)) (node (lf 16644833494) (lf 12818571300) (lf 16644833494) (lf 16644833494)) (node (lf 7986667575) (lf 1062960575552520266) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398541) (lf 1597464) (lf 828760199379959850) (lf 44533509398541)) (node (lf 7852154917) (lf 9150368772665060474908) (lf 7852154917) (lf 7852154917)) (node (lf 15101304993) (lf 1044957718492545036) (lf 15101304993) (lf 15101304993)) (node (lf 17249050869) (lf 747672308155727880) (lf 17249050869) (lf 17249050869))) (node (node (lf 1261025489527668744) (lf 13087752250) (lf 990899682509815876) (lf 1261025489527668744)) (node (lf 581699) (lf 819750793988456494) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 122609640030244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244301) (lf 765688905688498188) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3408207) (lf 909808493958610964) (lf 1335443)) (node (lf 15100813469) (lf 7600815242275805528080) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 136353267253326) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 12819300432) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403029131) (lf 3449251) (lf 108857020432420) (lf 10403029131)) (node (lf 1400973) (lf 783718697226534936) (lf 1400973) (lf 1400973)) (node (lf 138003407855819) (lf 74773166424072) (lf 138003407855819) (lf 138003407855819)) (node (lf 1693419988264583272) (lf 1044950569250971730) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570207763) (lf 89620667170844) (lf 120958627840048) (lf 5570207763)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892547) (lf 105015709696020) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 828760197098258440) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 138549404860480) (lf 945863679390908484) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 119858445107246) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145129) (lf 1004410480183771174) (lf 16175145129) (lf 16175145129)) (node (lf 3522845) (lf 1098979473544347660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 9003074038853966594068) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 8855256889685120040976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 981902380672499858) (lf 131956428636256) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 945863680263340100) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 10939293760) (lf 1098999263142838308) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 113254932676632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 1044940126038065160) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712016057) (lf 1099005867393450088) (lf 16712016057) (lf 16712016057))) (node (node (lf 5704425491) (lf 107213658685480) (lf 111056043720752) (lf 5704425491)) (node (lf 136351858475176) (lf 102265856147496) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564549) (lf 1004423673115541524) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 990866690986868744) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832345243) (lf 16644333688) (lf 8117513259410799607882) (lf 14832345243)) (node (lf 1908933) (lf 1080963973643763766) (lf 1908933) (lf 1908933)) (node (lf 16846250155) (lf 1044928579018416170) (lf 16846250155) (lf 16846250155)) (node (lf 3195179) (lf 81369229459476) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 97859890708516) (lf 10134560903)) (node (lf 22542605918217) (lf 119856431841296) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 981902372551442516) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 945864786217418822) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731956875) (lf 963859940119330832) (lf 1044936279760633894) (lf 9731956875)) (node (lf 1466419) (lf 117653516222488) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 105012756086796) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 7748299118475156291592) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 1008901984982138926) (lf 990893085037396018) (lf 1677910023)) (node (lf 16980074653) (lf 927833887852838952) (lf 16980074653) (lf 16980074653)) (node (lf 6912794663) (lf 12819300388) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 1053962173398212802) (lf 123157785346106) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980484325) (lf 115455096930352) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 801722100888240148) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 990893083024130068) (lf 1106053)) (node (lf 1318945) (lf 6198808649475800924176) (lf 1318945) (lf 1318945)) (node (lf 1071978770998018190) (lf 1080981565829988416) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856913457) (lf 990896933328093234) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731907717) (lf 3309933) (lf 108863999754276) (lf 9731907717)) (node (lf 1400875) (lf 8855419019271705673744) (lf 1400875) (lf 1400875)) (node (lf 51133398278171) (lf 122609640030271) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130743) (lf 1099000918181838922) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849072140) (lf 117660831105048) (lf 1098979475557613610) (lf 82209907429036952849072140)) (node (lf 169332575715364) (lf 85767544635420) (lf 169332575715364) (lf 169332575715364)) (node (lf 876645) (lf 105013292859412) (lf 876645) (lf 876645)) (node (lf 16980549869) (lf 747672310303211528) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959660571) (lf 1335360) (lf 115461069619280) (lf 3959660571)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 127556167467044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 76971183046668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3539279) (lf 990873288056635412) (lf 872488965)) (node (lf 303139) (lf 9150341744470226436112) (lf 303139) (lf 303139)) (node (lf 63228026216531) (lf 15033172052) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663525096) (lf 127556168122472) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13624369291) (lf 3219847) (lf 1044946171204288548) (lf 13624369291)) (node (lf 15839084684) (lf 1080956277062172696) (lf 15839084684) (lf 15839084684)) (node (lf 8191345281055680184474) (lf 882780300131205128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130805) (lf 1098993765584617535) (lf 16712130805) (lf 16712130805))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 891820483057057840) (lf 10403094675)) (node (lf 100617327796375) (lf 1080949679992766492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 1004410478975811604) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 8560090965708674318344) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 1335380) (lf 8560235113882099269700) (lf 51129237020685)) (node (lf 14430101703) (lf 138550143057966) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 1098983323579875366) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 990868890010124300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 882786900221427845) (lf 3408215) (lf 882796790993436708) (lf 882786900221427845)) (node (lf 96218610196615) (lf 8264979093723850162192) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995625029) (lf 138554572243056) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 1044942878508122180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 801731996492890150) (lf 10537279629)) (node (lf 35737416622121) (lf 131948912050200) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839366271999406669852) (lf 1062924286098661384) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615707) (lf 630578717843881992) (lf 8389615707) (lf 8389615707))) (node (node (lf 46730922074117) (lf 1008898686447255592) (lf 120952453726256) (lf 46730922074117)) (node (lf 67623924949035) (lf 1008898681950699560) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 1062954525352886292) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 8707809033486695284744) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813389) (lf 113262784577614) (lf 1044950569250865232) (lf 10805813389)) (node (lf 127556637982856) (lf 119858981978166) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930667) (lf 105015306240048) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 1098959680723779604) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 111055640854564) (lf 13355835527)) (node (lf 57727112241161) (lf 138548129792016) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248672326) (lf 1117015860944044116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135043461982863588) (lf 1004423676470984774) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 8560172046994641551398) (lf 11745222795)) (node (lf 63225610002451) (lf 1080987063388209176) (lf 63225610002451) (lf 63225610002451)) (node (lf 1827035) (lf 105015709630476) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 9002677715489687502856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 100066497396790) (lf 9002902918560800620594) (lf 5838921751)) (node (lf 532543) (lf 1008898681950863400) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 122608700391460) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907))) (node (node (lf 778255) (lf 1008926176385433690) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 8043744288718243676218) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 127556167467056) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 909808493555744788) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 882786896194338836) (lf 1597573)) (node (lf 6509830173) (lf 702640712344371216) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 1117024657037197376) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084153393) (lf 1062954527366152242) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1138699) (lf 3457393) (lf 129754720993316) (lf 1138699)) (node (lf 10994736874783047434250) (lf 9150666003643397701648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961242) (lf 630578720997998600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 127556167467088) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 131952334995480) (lf 1044932977064558640) (lf 720655664502898824)) (node (lf 30239992635415) (lf 1134992876326354972) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 801715503818473480) (lf 1056891) (lf 1056891))) (node (node (lf 85232590957988797898440714) (lf 117658683621440) (lf 134152767570000) (lf 85232590957988797898440714)) (node (lf 1459221260487139394) (lf 963865983540789294) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257833) (lf 129749620613156) (lf 15638257833) (lf 15638257833)) (node (lf 3424537) (lf 1098955282677366796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 1368227) (lf 783705505637187600) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 119861129461846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 891820491177246788) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559947) (lf 3506557) (lf 127550328799268) (lf 15944059559947)) (node (lf 61026049810471) (lf 1008901980485435416) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810525) (lf 909832137216704520) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 1044957723861254236) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 990899676335603760) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 9150666010240467468316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1004413777510744084) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 945857085945036808) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875817996) (lf 14362632278) (lf 8707908145663846449220) (lf 10478164982626875817996)) (node (lf 127008023109831) (lf 8855401021365870575662) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 105015709876266) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 747678904554389524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 1098969576328445988) (lf 2617319431)) (node (lf 127005875364007) (lf 981863889644290064) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 1080977167783460942) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566579) (lf 1062957271447494724) (lf 8389566579) (lf 8389566579))) (node (node (lf 1140973579) (lf 819744752043212816) (lf 1044926379994775590) (lf 1140973579)) (node (lf 62126769446959) (lf 688152) (lf 62126769446959) (lf 62126769446959)) (node (lf 139103322218653) (lf 1099000913752653832) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 8117197971152999383048) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 878301994572759086) (lf 990907372917112880) (lf 85771907383428)) (node (lf 11585104751532957843482) (lf 113260972589096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547845) (lf 1099000914557960212) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 9003001974662858768392) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572181645) (lf 1080977171206242382) (lf 1099008059235991632) (lf 121506572181645)) (node (lf 58829174300683) (lf 138550679928886) (lf 58829174300683) (lf 58829174300683)) (node (lf 1639378441399517284) (lf 107758515421232) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244337) (lf 747678907372978196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3195235) (lf 129749620228132) (lf 1122313)) (node (lf 57727649128457) (lf 8265069165716397735952) (lf 57727649128457) (lf 57727649128457)) (node (lf 16577650899) (lf 9150566962934502342742) (lf 16577650899) (lf 16577650899)) (node (lf 138554908754148) (lf 1098987173548294214) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7600842263877932630150) (lf 1116982327450206224) (lf 1044926379995037734) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 756690504942682140) (lf 133602945163411) (lf 133602945163411)) (node (lf 70925010313297) (lf 891789698409218060) (lf 70925010313297) (lf 70925010313297)) (node (lf 14020102025499227553884) (lf 101164196855816) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 8560280139982768406578) (lf 14429642887)) (node (lf 1564859) (lf 8265105207707556298792) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 111063492804644) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 101164465291276) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 1117015863829921888) (lf 1319055) (lf 1319055)) (node (lf 61028331806791) (lf 14362001472) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 134153237332016) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 1044916484390125588) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7305712375291212873748) (lf 286725)) (node (lf 1564827) (lf 783705503086870544) (lf 1564827) (lf 1564827)) (node (lf 100949364644899552838074382) (lf 16912449600) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 882803389875388466) (lf 16040943791) (lf 16040943791))) (node (node (lf 9739988966106397196292) (lf 3211625) (lf 909824986230177828) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 1008885487811330064) (lf 128105521160329) (lf 128105521160329)) (node (lf 16711950551) (lf 9150666047623862812768) (lf 16711950551) (lf 16711950551)) (node (lf 8121147479) (lf 1004423676739420234) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143082815497) (lf 107214597963800) (lf 1044928579018031146) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 7895990175650529263644) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106390194929471084095471648) (lf 990868890211549196) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980599005) (lf 1044909887320260616) (lf 16980599005) (lf 16980599005))) (node (node (lf 1261025489527685140) (lf 102265520652346) (lf 891820490707484740) (lf 1261025489527685140)) (node (lf 11806492703664705503264) (lf 9150666016837537234984) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 66528037642281) (lf 6375997476) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 1044912086343516172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3293515) (lf 7748524305053594992660) (lf 1204363)) (node (lf 6509830161) (lf 6420223621556246741008) (lf 6509830161) (lf 6509830161)) (node (lf 12396716473473078771728) (lf 119860592590926) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192107241) (lf 122608701341764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033385995) (lf 3375481) (lf 1044942872669356068) (lf 5033385995)) (node (lf 12550758539) (lf 10469212184) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139083) (lf 74773166325768) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515496) (lf 134155384815696) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 87970662154376) (lf 756694358065217564) (lf 111063023042608) (lf 87970662154376)) (node (lf 11437512784544503480342) (lf 123155772080156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876131) (lf 122605479002132) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 1044909887320358920) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 131952334995520) (lf 891820483728162884) (lf 14698111123)) (node (lf 125357547602052) (lf 113261375242286) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241449) (lf 1004400584578973734) (lf 15638241449) (lf 15638241449)) (node (lf 3391773) (lf 882806691430170636) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 9003001981259928535060) (lf 4630814725)) (node (lf 30239724216359) (lf 9297942718657935556624) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092909203) (lf 123159932829786) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 1004413780731969604) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094371930122) (lf 3441023) (lf 1098993765584617508) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 102258876825624) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 1004418174752014344) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114361) (lf 1062977070374420584) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 13087604776) (lf 1044943972181000240) (lf 1220629)) (node (lf 136351858475176) (lf 8855220874082240544808) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 1004418175557320724) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 7748515291257270468616) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 15033983072) (lf 9002956972751445442630) (lf 121506572230805)) (node (lf 1908935) (lf 9298276001523035996206) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 105014769614890) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 882786895388770324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3244381) (lf 93463857414180) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 113259361976336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 9150593980134220103758) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 909835982755938374) (lf 8121131093) (lf 8121131093))) (node (node (lf 3154239495) (lf 13087408144) (lf 9002812839971183280166) (lf 3154239495)) (node (lf 62126769446929) (lf 16643981336) (lf 62126769446929) (lf 62126769446929)) (node (lf 138553499295900) (lf 76972189581324) (lf 138553499295900) (lf 138553499295900)) (node (lf 16846250203) (lf 6567707497755597504520) (lf 16846250203) (lf 16846250203))) (node (node (lf 10470203524) (lf 107214061338670) (lf 1099005860212703280) (lf 10470203524)) (node (lf 9224227823600260169882) (lf 131952670539816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 12818186276) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 6567707499954620760076) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 123156241842260) (lf 9003074085033454960744) (lf 270359)) (node (lf 99740291233317385788735498) (lf 1116994970222854202) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 12818448432) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408183) (lf 828755799856988180) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 882806691967041556) (lf 155659)) (node (lf 1564815) (lf 1008885487810838544) (lf 1564815) (lf 1564815)) (node (lf 1071978770998051014) (lf 136347495596096) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 909832140035276850) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731907719) (lf 3178861) (lf 1062947375842476068) (lf 9731907719)) (node (lf 1044936279962468488) (lf 8855401004873196158992) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794139) (lf 122608700391487) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 1062960569982378058) (lf 16712130803) (lf 16712130803))) (node (node (lf 26940249612297) (lf 113262784528408) (lf 801734197529428010) (lf 26940249612297)) (node (lf 7852154901) (lf 100066027552796) (lf 7852154901) (lf 7852154901)) (node (lf 17248821409) (lf 1062954524816015372) (lf 17248821409) (lf 17248821409)) (node (lf 17249050861) (lf 6567788562548890320904) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1062957276547874884) (lf 1269787)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 120959097602084) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293453) (lf 801717702841729036) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3440975) (lf 7748542319452104507412) (lf 1597587)) (node (lf 15100813457) (lf 756683907872915472) (lf 15100813457) (lf 15100813457)) (node (lf 50033618231379) (lf 138552290541646) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507124990184) (lf 14966784080) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11476770955) (lf 3506553) (lf 990900775847247908) (lf 11476770955)) (node (lf 1941675) (lf 92363272028184) (lf 1941675) (lf 1941675)) (node (lf 120410684874907) (lf 860285394489851912) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693423836756623464) (lf 1044957723190165586) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570256915) (lf 10940022812) (lf 127555697705008) (lf 5570256915)) (node (lf 101717107859607) (lf 7896134290838605381660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 101165002645524) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 7231925392399170682888) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 13825761358) (lf 1044942872669454404) (lf 1286173)) (node (lf 12027664488512300269574) (lf 123156980039726) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016041) (lf 1004413778718703654) (lf 16712016041) (lf 16712016041)) (node (lf 3359007) (lf 882782498147827724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 91262686642212) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 837748699823554576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1089988771729391762) (lf 136354475212896) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 1004418178778546244) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 123156241842243) (lf 1062977062656868388) (lf 9731940491)) (node (lf 1071961176664260750) (lf 5637668888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1099008064269221996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946361877) (lf 963877533915988008) (lf 1044946171204288560) (lf 1946361877)) (node (lf 16644513960) (lf 8264979106917989695528) (lf 16644513960) (lf 16644513960)) (node (lf 7852564517) (lf 1044940126843371540) (lf 7852564517) (lf 7852564517)) (node (lf 8658067553) (lf 1044909887320621064) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 16644595832) (lf 9002956974950468698186) (lf 88521223348365)) (node (lf 1613961) (lf 1116992771199598646) (lf 1613961) (lf 1613961)) (node (lf 15772246187) (lf 1062954526829281322) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 945837291111481364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 12348424228) (lf 11208302727)) (node (lf 57727112241189) (lf 123154966773776) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426781003847) (lf 1117010363385823316) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389332) (lf 945864779774967878) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 1098979475289178150) (lf 9731956871)) (node (lf 3959873587) (lf 119852807913496) (lf 3959873587) (lf 3959873587)) (node (lf 778327) (lf 76972189679628) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 8117233999950018412552) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 9002893911361545863218) (lf 3691192343)) (node (lf 2072733) (lf 8265069178910537269288) (lf 2072733) (lf 2072733)) (node (lf 16040927463) (lf 14966784036) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 666609716033650700) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 981897982089117834) (lf 131953878499386) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 122609640030256) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 101165002260500) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1044936278552674324) (lf 1138821)) (node (lf 2214830105) (lf 6420169578360718196752) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 1008926169741606976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 1004423675128807474) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342520453) (lf 3342701) (lf 12348686372) (lf 11342520453)) (node (lf 58827831894059) (lf 9298140877041540218896) (lf 58827831894059) (lf 58827831894059)) (node (lf 67626206978123) (lf 120959097626716) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880279) (lf 115461539381328) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072136) (lf 119859854393368) (lf 101167015542832) (lf 82209907429036952849072136)) (node (lf 169332575715348) (lf 1008892084880932892) (lf 169332575715348) (lf 169332575715348)) (node (lf 876647) (lf 81370236092436) (lf 876647) (lf 876647)) (node (lf 16980549853) (lf 8117315064743311228936) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107144219) (lf 548928) (lf 120958627840080) (lf 6107144219)) (node (lf 1663171) (lf 8855274920576303972398) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 127550328922148) (lf 16175145191) (lf 16175145191)) (node (lf 3490065) (lf 990868890009862156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1044916484390387732) (lf 1409359877)) (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 50033618214931) (lf 16107044948) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 127558315606120) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 3375485) (lf 1098989367538040868) (lf 13624500363)) (node (lf 1433647) (lf 95661806960664) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 1004410478170505224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 1098993770618060882) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 909834881834975280) (lf 12013707411)) (node (lf 135801968418983) (lf 8855401011470265925660) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 9002812823478508863496) (lf 2056439) (lf 2056439))) (node (node (lf 10477894764999764770828) (lf 688195) (lf 9002956971651933814852) (lf 10477894764999764770828)) (node (lf 15503843527) (lf 1008901980485746734) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1099000915765919782) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 1062926485121794060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3424599) (lf 91264834125860) (lf 1105927)) (node (lf 127005338443943) (lf 9664200720) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045651) (lf 138555109113976) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 1044942872669577284) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 756694357259911184) (lf 101166210220070) (lf 10537246853)) (node (lf 26941189333009) (lf 136347495432216) (lf 26941189333009) (lf 26941189333009)) (node (lf 139103322218715) (lf 1062972116733624328) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 6567671468958578475016) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704458261) (lf 1080956280485314600) (lf 127550328799280) (lf 5704458261)) (node (lf 11584834533905444192282) (lf 1080956277062369320) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15638241477) (lf 1062930883168428052) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 9002956938666584981512) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 963883583041880142) (lf 1098993765584617552) (lf 121506840682637)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 12819300400) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 747678905225494548) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 5369102372) (lf 11208417415)) (node (lf 26940786647049) (lf 927820693713305616) (lf 26940786647049) (lf 26940786647049)) (node (lf 12618104422856248672278) (lf 1135030259721961556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863588) (lf 1044943972181205062) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 9002893904764476096550) (lf 11745222791)) (node (lf 63225878437907) (lf 1117024657037197336) (lf 63225878437907) (lf 63225878437907)) (node (lf 1827031) (lf 882810539720867852) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 747672307484622856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 12215148598) (lf 9002920932959310135346) (lf 12282159251)) (node (lf 516155) (lf 1080956277062533160) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 108864469516324) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 8707529812508821061644) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 1135026963804553306) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 127550328922160) (lf 7449960527) (lf 7449960527)) (node (lf 3350935) (lf 81369229557780) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 7748515297854340235284) (lf 1138823)) (node (lf 2214797329) (lf 8043483056850111528976) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192721) (lf 1135039055815114816) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 1098983324385181746) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739467) (lf 3482023) (lf 134152767569956) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 9298239956233342550032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357895706) (lf 1004379691844468744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 127558314950736) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 131954482479128) (lf 1062947375842476080) (lf 720655664502898824)) (node (lf 65424633258023) (lf 113260167282716) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 101164196954120) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 119857706909760) (lf 990907379091210322) (lf 10537361555)) (node (lf 1459212463387459588) (lf 1008901980485582894) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803301) (lf 134153237332004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490073) (lf 828760197366693900) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 8560235087493820203028) (lf 2483134469)) (node (lf 1400995) (lf 7895990169053459496976) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 123159664394326) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 891820484734795844) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 3539325) (lf 134148203872292) (lf 15944059559941)) (node (lf 91276186993368266130636814) (lf 1080959575597105176) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53332555817045) (lf 909801897895477256) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018101) (lf 1062970465587028060) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013756563) (lf 878297596123529256) (lf 1044942872669356080) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 6715398561528040243240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 105013293219860) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 990893082218823688) (lf 2023663) (lf 2023663))) (node (node (lf 10478164980977407000588) (lf 14362894422) (lf 9003056050843736145988) (lf 10478164980977407000588)) (node (lf 8486466157489704943750) (lf 8855446057362144362542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 882810541734133802) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 765693303332306964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 93461709930532) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 1008885487811166224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 1135020364117213262) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1062972120760156228) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973575) (lf 837759150552727568) (lf 1062940778772693030) (lf 1140973575)) (node (lf 62125695688721) (lf 14362001432) (lf 62125695688721) (lf 62125695688721)) (node (lf 138553499295962) (lf 860268902083624972) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599019) (lf 9002641686692668473352) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 878304193596047406) (lf 1098993765584617520) (lf 85771907383428)) (node (lf 12550824107) (lf 11274977320) (lf 12550824107) (lf 12550824107)) (node (lf 1099008067021611204) (lf 105014500835364) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050873) (lf 8707908112678497615880) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832345237) (lf 1080977173353726030) (lf 9003002015344788996178) (lf 14832345237)) (node (lf 12175328519692063694914) (lf 1008906378532257846) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 108858027065392) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391797) (lf 7748380189865518874644) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 134148203610148) (lf 13745036271623)) (node (lf 10920940892388331929636) (lf 8855364976076177129488) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14430134423) (lf 8855446079352376918102) (lf 14430134423) (lf 14430134423)) (node (lf 138555110105316) (lf 1098987168514957382) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 9002956955159259398182) (lf 1187857)) (node (lf 133603213598867) (lf 8264898035527627112476) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555735073) (lf 1004411577950584844) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020102025498824900700) (lf 882780298319003656) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 8707854092572713254962) (lf 14429905047)) (node (lf 1564855) (lf 8265123222106065813544) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 111057050353700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 882782497342259212) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 1135030262339436640) (lf 1564833) (lf 1564833)) (node (lf 44535523106831) (lf 14630469696) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 134148203995184) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 1062930883168043028) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p31503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfba1f6c39707d919fe120867e882313e4208440f89f2103a20ac4f908290cee1bf833a867f0dfc19f434186fe0d02225c39908950d9e1be836684cb08f41324261847a0982133c23d04cd0c061208300860b0904182444d8732113212fc23d04bd120e27b848286730dfc19c433d86fe0cf2184c24106110c0e1208302860f090418342ab847e0aaa1dfc395077d0fc61cb83f087e70e5c1f944518732114225dc4f5097512de27a84b6896b13d425a44b989ea12e2288c4f30a214c0e1ca9302a59f0e64967525d8482497291ac37f2469177e11e85dea62f014c3e653158aaa19da989c6030c654c46092807304c54c3e0c3930d90e21e76456879c859f097c1328579059d4c2e16580f701e2026a3d8c7b103ed4c262aa85b10a5619da3e4c8ad0f91216643b88588fd322b43f450ff8c0618b27efcfdf21fd15ee2bd85750d9d4c1e2ad83a6a60b17842f3853aa60701e42be83bea60303dc07a8030a5ff49e497343a387160e8a97ec52d004a098a879c4eb0eba1412227c399089d3f7e97e8fdf08ce43ca97ec45f08b63f6a97dc4cd25b54be61c080f1243d4bde10d8195037546ce22f91b2a36b119c22f91b4a5eb06ac0768212a5e71d5426692e725e30874977c87903761eb640287aca5b708a496d52ed83361b6c217849c8a1313ac28452eb8bfe17f429d52e990e222ae45688aaa5cf13ac10e84cd0a094b962ba85b0a5c701bc025809aa377411c8dd845d23bd113e329844ea1ff3f8487f845d21ed4b866ae8eb908ba399296fd143200211748af444f8286113a96ec76124be4b3429d52db89d61d742829265070d4b661cb85cf0a751f4e3fb87d2a5af04e422852d5803a009404d52d38042026a968c4f709e61232967c4f509ee112a966c57b0af21d1a5d1c2df17454b2e1cc8139089d497e3b0925ea5930e6422752c78ace017c2c7808b258b222c3c2c86b0f094b0e8a5915107f2456a960c23d0aea098295fc0e105854af63a586610df54aee11580d502450b461c082d0a573150c2c742998472028c14c52b7859a4ad630586070a750e7e1c5839ea567150c1d152b1a5623c7c0858f90a56304340888ed8a55f1d3437d52ad80820e92955c23901520a7a1d2c5490749203e435880ea553156438a8676a54f1c5c33c51fd8afa47f2952c15b03754a8e2fa837b05be038416052a181e2048a94fc75107094a761c5854907414a6e0858a6ea533484c3dc5297a4ea1d7c3a35295872a13e427b83bea4e708bc939412781520a72090c12703fa0482949c2d905c628e2948c0f3023d4706948854f0a964702948d0a90a8e42aa947c27704e24152946d07104da4362229c14308a50c961bc83248f031e04404438986ea0e22945c03b074101d61ca807501f60efa887c2390476443a944c32923f94a1e018920505fa0cf2942c0b107dd4a0e20f841914cd4a063fc87d591861f5293fc1ff041e047a93ecfc104da3f5a93dc4eb0a0e06e493cc86f24ef22ec3d352758dbe1b7429d527381e20492938d07721b609b4791526f8b8e183a131c23d04c549b605883f0a3fb08f48fe526b8aaa1b142d8441389f203ec209526981620fca933c0f102414996400887590ee21d2931c379071308a41c452618db6066c1ad525f8bfa1d1a92ec65302860c1291fc51d247e177292dc56d00d20eca92cc26d24af47d492ac08924a71eec3c0c8b50f0149463018630a49f224c3de524d90a6230c3cc524b84f647d2924c6f50bb9491e01a810b018949163b78806a48709e48fa52418a3a48fe44788b310f548f62da85d8a47716dc2ec5239874248de2ee92339016224e45288928f9748cc3e552358d3e05fc19e481f903e48ce45988068487010411c8551048548c62a6804508ce0e92917c5370a460e9a916c6290c4e1d1a915c0c9103e22cc3c4522982e21a1c913c18b0d5e48963cf8877115d488e3008630a44307f40fd82d10e7e0cfa90fc60305a148761bc816f0d120c9c35787e51186229a0b3c6e1096d05860b3801902c1485635c86c90e8d18d61cb92148bbf15d4141832f00ee09922edc5df0a2a176a317c62f0e6218d290dc5b50bb948562e780b707e11f0e28b858c826b04d40998212800f15a4003858f242a1f0a209c60d0825209e1c082ce801300240018826a43313e420952178f8e206e435881a902722cc40f476f8ede204a003c007000215a41275215916622123e6c3930f9941962db85b520c9484e45987caa42320544104847800e000c2db829c8eef1ddc423520f80120004443c56707611dce3b98886902b1dcc40a48278b6a0f8a3e8c77b0fa11f362ae83a685970e04165477b8ef6209a3e2c7c5116a1f32906c7530d55482e45987c28f9f22943e752098ad2163a903c13902c91e56439889f0f2905f60bc817d006148160bd81770061480e37081a3096d480607082db022d47fe31885530c6547f603c8264a3f71fbc46188b6870f0dd41c3467f826e0c12046c08d012600c233cc67f0a4619e28fcc61f0c3646928fbc329069147d611a8242a3e708f429582fb04cd26a64e1842f137d25864b889a911c60b7c4b04971a3e625c416d88faa3e70b7417388daa3e301cc03b8212948b0b741738a44a3df01441d351ed809e05928f5d1eb23da00d401c8f62a3db47ac770803f1da147ae01b803d00863b4a8f4c2290709) (ReplayFast.packedGroup 6 0x1cbc39893e0a6c317d412288b4837b065436b936103794fae3d686fa8f4f133c3d353e98546209a9f3c245052a0b329f2c205097121ee3b9887aa7bf094c16682cb0e7e4f7a9f1c4050806159c9ccd39907c94f8612982d127bf082c19f53dd848e435a9edc2a1264303ec99053d987424f5e06293d58f2220429e9c58f27a31dcc40453cf856249429e6c22d27214e069c08386a797014496c53c980964adc01853c7a56e026a9e2c795260d4f0e1028124a7831e749dfc7fd070d4ef62f58630a74f08740a893a725cd4cc61149330a77717ac9ae43b9877210529dcc1510371217e42f886ea76f0e1c9dac1bd27671eac40053b1a70e0e8a9a7c763269d4ebe3b085eb24a14eb603e83d4834308ac06a80990239067e0cf81a100614eae0b7818aa75314249d3d30d03194e962ae867aa74717749d0c791112d4e7e2fd84028c9b19343a342c18bf60b029cec58f27371dcc3dd53998ef61eca9cbc04101914e56267874f0a0d4e4e0ca86d706b94e463b48510a71f03549af538d91461fea9c5c253067e082c90153419066220243fc87f10ae11e20f7c0db03de4d029c4c509261a062a9c3c7c110214e1604980d302414e0e1c29381a64e062a9bfd205067d4df60758404a6f71bac25d53798b5a18ca9bbc2b302414dd62f4853aa6e7034c0678030a6e3139c25c532f8be64cba9b7c2db01c204529b6c04f01b104561c3933902290bfe37282fea6d703bc09242ff834a0bfc1b3536981e24d9e1508826a6cb026493953638f521e740c347b1a4ee1ec29b0c6fd0f5b1eb445f535f813204829aec5ad0c5d4d6e0cd86db06b94d6607892baa6af01bc13153558796049297ad2f50a0d4d4e2ba8262a6a305c40c5534f845a1374288534d834612e29a5c5f308054d2622f91aca68f081408f5345835a1bac25c534382a206ea9a0c35d052a209a99fc21b26754cd699a933d900221d4284533b8eb60e1a99cc79710014cde0788826a66b1d741c3533381e24c8a998c75d070e4994283532f81c6100a996c89d0c4920163ae8804a6571b8425c48a190062282994d2770f354c9e3cf8800a64b03c415093238c06209a990c60d104d4c7e2fd82c2a63b1ddc40652f58dfa1e56451886e822f1e5408b52ed84ea41ea96ec7d30f694afe43e886ca56f01ac03682128ef31de43d952b38aa616c294fc1f711014a4e3008414a51f007c04d528d8c0218aa945d0710a9a41fa943c4cf260d49ee22d8ff0a4c703d4165525f8c060b3292cc1430ca60c1a924c01500420592921c8a30dfd48e605d8120a44308f496e520186fe4a1a8f4c38b24710b3e11e82ce91970e0495b48c9843a49ea463c03924b12316947928c8a0b1d5428248c38a8e4922460c4f525e922ee27692ec917300ec95946df8dbe497a1d3c397074d22d61bd92be91670b9494948ad86ea4a7a1d2c38b074922961c5928a824f16f4093489f83fe4882443c38d110d21de3ae926290d7151492142c186f60b0214dc23905350a7e11c829e853b08e414e43e7871e0f9a431c2252401141e2758506875b0e341d643b3871a0eca193c379064d094611b8250849b08dc126424f846e093a125c23704950b0e1bd82c2857f0dec15f43e3871e0f8a191c37906450c861bc832086b30ddc1ac42c586f60b12402c37523d10e161ba838487070dd41c143a187160e821cec38b073910f61c8843c875f0e341d743b1871a0ec221cc391087111061c8844088770e4421d449f89da127a201c4f108051ebe40287ae9007201440147ed900a1fb23d0c8050f4107de43b81f690a321dc42847ab90ee1eaa419c87710651fde43b88628f2f21dc3cb479f90ee1e7a009c7f700251f063fb87c08f231fdc3c847878fee1e1a3bcc86b0ef120f6435883c8f1f21ac3c7484990d6212244ec89f113920c644f8830909f22b442747e1915a1f8242bc8ad10ad228e45d88b890bf22ec42f484d917621323f8c8bb0fe11f7e45d87de90fb230c43e477d91861df242ec8c310b9214e46188529057230c41547ef91861fba3f2c8c30fc9226644c88a290d32264434419d914a0672433c8a510cd20ee452883a9047229441147dd914a1f723c6c8a50f1920e645a88388fb722d43ed47b791661eda3b6c8b30ed9210645988408e57232c3954883918a1caa440c8c90e5521fe463872a90fb2304395451d90fe147243dc87d0a391ede43d851c8f6b220c28e47b3910214720fbc7b503ed1ebe3db81f68f471ecc0fb477d8f5e07da0cec7a30339004e3be80128ef31de400947758eea004a3b8c77100251db63b680128f4f0874275850710de22ec3d38195037622e436b86fb10da230c3f7830f06b54c6e029931886af0ddc1ab435b86ee0d6a1aec37706b91276276849c88eb13bc23a447789de11da23cc4ef08f1101e2788406880b13c420243e1871e0f821f2c38f07c90f7e1c783de887f0e4421f530789d61412280c4eb0a01140e2758502a5b30e4c98350f3845243ca0b3c4f502cd47be1c991eea5af08fc96c52ab87324b5a944c57d25110e263ae8388a50b16f4955526d872e4a12229c65308a549a61cb9268a4630e2c918526186ee498292dc39724d948be1c6925aa43f014491752038702487a26dc4db24050b361c082cc85a70e04169441789f2105a259c4f509654c661c983a687eb0e5c1fa43ef872e)) (q (ReplayFast.packedGroup 6 0x35dc6cd946d0ace09a46b386190b1a222444982f70c2748f46be42f79c1e48ec6b142f5a9460df41bf83810c2609a413d825f04c235c46bb8d9b00ae007c294856100760aac6b182f51afa0fc41fb88870ede201c45242f58b6e0e2c11d837d06fe02a41d088070f6e1db417b82f51791184ea5186131c7a35dc74bc0471b0b4e1c1d0463fa21e47d2309c3731d2e35c46468d9b0c7a184c6be463d8076159c02f838d047616d41d08807102220243b787b70f0e3612309c03b191a159c02f838d04760dcc7078d630b6e3a7444587b30b1a163c320863f0c7a1d4c309888110b20e8440388110ede1e1c1d994430115443e3df8e9d901e229274bc56700be00e474b91f50f721efc3dd876f0f0a1dcc44380890b1a10747244e97914a00e49c34e6d8f8247d2707c37d0702373e2e780b70555371630c858c9b7722941bf88090ee6163c35083491c7536163b988870766190431f863d011616342c785f328861d4c184c8591101004e68d94a306fa0dfc1c080130a3e14f429085230aae15742ad826104ce09a402b801f004201bc15583091cda361473e8ec91c3e367c7678dd3071a159c11d80390b6e47d43dc876f0f6e0ecc320846d25923ada6c2c37d06fe0c241c082ab1b0a382c6b58e191b7638741c68567046a00e42db91f50f721dbc3db83b30c72383a6c2ce9d1b0a0c346ca4d85871a18ec11d837d07020aac2b38d850ede1edc74b88871b9e0fdc2da83f11b893616442858d061a366c30b8d849d2f159c1c68e969d3b0c346bb4e978ede1edc44385bd0b6e0fdc1f88e8c9cdb3364652830d195d21ee43d858e998716dc3db4013879a004c1e78ccd19861d1439a931900a249fc64d8cab0c66187c0868a709cd716f41f14e11802a4c626e3c2e71a7f0b7c5cc4d3b80324c623daca5714760b7453840139a36528c3a2820f06fe0e0420a80132632005400b82670a520fc2009cd1b2946083c3a28415079a529c236807d0e7a0df4103837f07024c6400a8017003200cc029805104ce49fc294852b0ac20aac18492c9294a12ec69d80a5071e39ac02f94ab1a7e443c74e8e971b0a371c708812d002615142de86410f6939ae7358e6d021629a42178a6ca94f01f468d94a306fa1d14107837f07024c6400a801900a601441e68267082a49fc2958309294a52a424294a6a957042c1fc8a66a94f1d1439a83810c66529c51d8a6f14e24a0c52b82dd1bcd52a653594a78212042c6f352538eee2062709d25323e9212642487be9c1f11b49648e129a7734ec6be830b1c1d529666f8cf306163392a51c37f070252862be807904cd527e2e19268a93b007c06c549b814a1efc3c780c8a933159c1d65497894249a2a4ac0a90b7a0f92a49c55d23dd52463f5948f8f3e061aa46c37d06fe050c3298308a917170c2f754898aae47ba6afc6490605346e68d8d5e9b6b028c0644da98a9247a26d2c78d0f79346e68d8da51b520c346da948786fe1b1c1a454858c8e520e2aa867aa90307748f6547f8d420d22a3ec56700be0ecaa3dc567257151e623d92caa8ef04e40b154758aba51c268dc37d06fe0c0ca0086491a360c446da54738dde06bc1b8546fa8de0d1aa38c04d263151be39a837f0e820d14367546d86fe0e04a35c06f04bd51a61bb86d710f9519e3f287f8822b1d6c11282e7022951960239463873a4e1e9c391f4a8c308fc11e82cc888f111c241545f8eca16ac316464d8ca21932a2ec68905de0c8aa2dc6d70df95166808919d0622425a9f4c03126024fa2a2bc76928ab08bc2885453904e0b4415282570a754e7e075939ea8a31cbc39f862ca89f1a1c0b88478a89b130436a874f043a4ff49ca439f80ba00ec0458781073d512e34381710eaa088c0c387990f3e214c45784790d5e0ea42c083d4a89306b437584b6a7ff1d3c9ff544781da03bc0185339a6720e1aa22c6d706b50c9e3468175064d510e0b8868708ed51063f487f2a87f45947af8277219d50f6a1e943f213609dc897543f84fa09ec837543d9e3e3d0413c8efca87705bc3448326a8730ddc36b85f310f950de0bf8482a5eb1b5497a54358446062aa17c6870d5505060b7942e827b050409e8212a8672ba42678aa6a86305bc0b88bd2a85f1d549c4c22327114abe36a84c5255d50b611088aca857136428843b981f218041dc4c0994c6106c60454298c1a03ec20a53f582ea4fd2a13c7f10ff54f4e9e983a0a71f4eec9a7938f284b29cc627841f18a5508e324867aa5470894951875b28431f543fc8386a83f065c26392a4820b05d434681f70fd60c92081c19506ee086408281b7020604243d1c7a30f3a060a082c7a90f4a1e743be810503055026a0481a7060150762ac8676a837017412853f78c1a4fda94cd29923e95066165941784160d02a04d25d28120c0aa0ac1bb03da060aa09c14f042e06eaa08c79f0fd51e6e0c3835b0fe21e6a9b1d3630381503e1868f2aa81b313c2678b2aa8171d3c3d354098ca212daa03c177067120c64188872a80b0bbc93054038996088c9ff47ed82ea1fb2a00c13706014ffe98393fd8f2a1bea3f6c4ef06ee1a3417783250fda1caa97ac74f25e94fee98082d0a7f30e641cb84b483df17c40f753f781f60b429fac68d06494fce335815b208d4ca699481b6906b1ebc41a53f1834e084a9f7c72d0e6212e41029218a7db) (ReplayFast.packedGroup 6 0x52f627984f50e32137aa5dc74f0dfd52a62da8549295152e611e828aa96f13ac265865f0a0a52d697486aaa9674f442c654b1827a4b226e2c27d1b894d1e0fc9346a3e70ca48f98304a95f01a412754ad8aea35aaa37c0a528dd3bee3f8835a9dcf3b9c186830f1dc13b9e77383111df520a61af8329060110f621e800d07651f4e2de80a307ca20a43e987910f820a7406282d723e952961b48306a8c710b425e9462a91b1b842595463896650de2488c32a76f170c1f853b18b9e0fca8f4c53f270e3b269cd91f49d2709f483f4e1f8216032a70cc0a50189385626f81a309cd38060d184ba9ba716d430b85d89b930d7c1834d9f814a16d41f14d8f8ace017c1d84d6b865209926adc5692835353e2b3858e9a930ca41824d438d3e50da698c03f00723b6a696c26b23e9345625092aa99e70e1466fcce50d552e565ca889519be38141858d3099bf2e5444a8d1519e60c2c66f4d298efa1fe268fc6c7254d34566a78d1f1a52118c2338e151a2a387a68fcd4f1a3e0c2c6968d49061a34546ad4d2d88c211546ad8d430c8e34b42a880470d8e19e495486ef1aaa16dc8f44d6384364eda68fc2ad1a3e118c2338dc91a2a374a6a7cd4f1ac634a41888e1e9ac7353c186830b1ab5353e2a880471ac64ec46a74641826219026a7c551008e004c1bf91f504d209bc69683470d8a353a6b1c30b0aa2011c009837f074620443e091f504d209bc70083470d8a386268ac37d03c21c5c1b846418c8210fa689c6c70cf1339640188b0999b1d5c1c34b95912a35ac672801306fa0e041568d631ace0ae45ca8013055a358c6b382b906fe0e041778b8e912b33346898ce51ae20df41bf83810602500418180271a2a14c432482ab1b3e358c749837103c20acc44a8d8f0dea366a749cd9f1ae2345437788958566366c2db8e93112a1772749c80f246138ee905824e9a273334689854d1ae1344e666949f1b3d33361768d130aa2153c6664d13a94a3a4c68994631c760c44a4f8ec89c77523418886cd1c755236a4683111c7552ae00c802701b138ee1be837f1c7552a61d192330bb152361bf8348a8c752346a1949f1ab6116c6918047002609aca314e3b9abe38eaa53c6cd0699527e1be837f1abd3ade01383009d270df41bf94009a270df41bf9401294a52341be837f1a26350c749845b1abe356a749c047074620443e0886b1a45344ea528047002615a4a46837d06fe0e041888301060604a401386370a6219241558d131ba63adc22e8e9310d637f2749c38b002608dc3dc88410f6e10fc2db85bd091e3b3ca4f8e92a94b0bb41be837f280233341888d30a94716dc461546f89220f92927d24f0bb14e1e2b386170b194a1606484c9243548f62b3920ea4231ebc42d9442a41f187c2c6510f815216f41fc83e280130fe40049211241d326e64d803b006a33da64dccb30082326a73ec5670b1929fe31981230c3e043453f4e2da4220f8a68dc2df05ce2ada12fc6472591004e68d80131c5a097a707c0a3014a36fc7078e428f0300ec1d18781011139862e282aa9c5b0dfc1c092c10506388c1bf838125820a0c6eb8285196235b402382690aea099c02b855123ea1efc3c28089022238b271cc81b0f6538762de92dd25091f2e3e583a09c1700ec3c38dbb90220e8212fc01304be36ec2a285431ae136ee72a85511b29097e009825f1a3536d629485ee9afb1dcc2c542f78ab20bda6bbc171285e33669128186995f0b9c16f8b9a85e31564389867484bf0bc412f4c8d8e2a19e231fc05f01150bde2f785310ced0bc671c82f11ae2381431f830b1cc234c42ac871519b10bc671c837f05e235ac6b68caf194a00ec6468d9f0c760c3c68a82f70dde1c646c784610746203444c947f0cdd0bde1be8371035e077c0ed82af1b1e33946b1846105ee0e8a646c2f1290e35b217bd3d51b690bc602382f7191a0bc438a82af056647d43df878f06fa0dc40d794871b7a36d467a4cd986fe0e0433e852b04ce32e600a802102c532be140946c85e33234a518e7d1d9238ec2b382f1050236ec66c4c8d86fe0e04134826128da147c295863d1d9209ec66c463d8e2a19f217bc0471c72528c32b830d1c02382c70c82f104d247d43df87bb101e1dcc1d1866728f50bc61bf946e84bf0bc471c863f04be36541868e1884bf38e432b94a306fe097c6bb8d9b1ad618ec17b8d6d194a18f4134946e84bf38e4a51837f07020c340238e0b04be387231fcd71061a381231ec03b191a159c11d838b06e618f46be8e0f1ac616dc3db880725390bdea3682811ad90bc617882f729460dfc1c08cb9199a38e46b58e1d008e097e31f825f04d247d413485670f761dcc2c686191ba918fe023806f195e09ec31f4e3986fa0dfc1c08cd386060c04295802104cd33361be837f1cc2357c7024cb986fa0dfc7058d5f1cf90bde1be837f1d92357c70c42f185e239546ca82f7199a36540238df504ee18fa17bc04728da09a46c242f581460312178c2f505ee0bc4659946d0502388a178c2f119a651b41408e3885e30bc40238e9704d232e474ec76f197b201c1d04cb9a9460dfc1c0825f04c251b402b801f0a5232e465e83f107ee221a178c0470716443c11d85b505e23a743d9510fa9460dfc1c085610ace099c0378cb89d3b203c1d042f186fa0dfc17982f117910bde17a94a3194a))) (q (q (ReplayFast.packedGroup 6 0x17dc21e843708de11c4074887f098219bc352888103ee13fc741487f89e630d221ec5190a2e10f23bdc04109861dea425c3c91cd201f464984f309d213e41d683b108e2018c7418c2915b613fc3d148258082150c22a83a310221e44403884109ea13e421f800f0252309c02584f309ea3a0c0ae8c47035e1dee20d80c28ac71d4c6bb41738a3210d41d5801108aa01040aa85430746201c4208491087e10e409485bd0b6a20243b988110f22145c0b985630ef61f8c65482af19ad1f8e2a1827b0b1d1dee27984f5188e512c5704563814a012c0ae81af019105ce21a83ab0022115428c804102aa150c1d188071082124421c843f02e6366427984f515de31c41898223291e1f8a008d4c702aa391c7328e4f0a8218e424884570ac621fc6478011109635d2008c491071e51bc412877b0eee1ecc008843e991f13dc27c85690ace36b49818e4090ff391c27a84f907923904a778e4a9097323c0aa86a30d4a00fc22b86390a8232dc13d887f1cda212a43fc5b909d216ec4408859092210e421f817308f21bce1d483d48de306cc08385cf0185158e73294c71c9e055464784e91aea08d42b185b50b7a397c1578dc28ac7115c24886390a820e3ca3788250ef622643bb87b30cde10e421f85630aca159c37886f302e621fa63bc499092e4a7a50fc4f709f236dc9818e808ac3531c75543ab886a0eac01f8d9287573b0ca638eab0c7205542a08e87014a287c2b08b331ca6116c27b84f509f230c46198c23074610dc1ec83ab100d2cce02992d8943f531c75581550e861ccc27b84f51d823a6c3158617189231042178c368ac308d46c9449b9b664c0c73a443582aa287c98b8b3318ee10d472943ab90260e3c1d583e2886b01040aa8543298a3aac052838f09ee13d427c849b186230cc61189b3074610d421b83d9100e0eae3b687b700ae0eac2b0449b808205542a194c51d5602943a1873309ee126c7608cbd085e39e43168c409cf3185c74d4cbd8b6a150c1f287d3902632f224dd4c51d56195c2e98e7909361f4c6c9449b89e613dc24d842f187e31143a786f7117a21d48798bfc8fa70abc6e587d31be539e6a628eab09e613d427c85eb1d1610bc6238c271cf23122745c4f309ee13e461f8c25188239e620c8e9a98ef2ccc052873b1d16150c0208e9f18ee0e8440887910192396627984f5098e396263bd4c518ee39e47594e9f88aa518a745d4c50e7613cc27a8e4f0922518c62384cb099a312c1b78b249b771e446dd4e7989e613d46198c3509821c5461d4b33a98a3a147438e4708aa13cc27a8c33186a13042618c3b06de2c8250fd4c501760844100820909ea353469e81e31a8e124473c8b3308aa34d4a3a8ca31a82047c0858a1e9cf334f46a694c51a8e124439d946309e613d472cc4cd188d386e13c8d269b3312443204d538ee6162263bc0410746201c408880b10261e444498c768ac3158494a8e749a531924686c137060d31de05285b507ca0294942478389ea13e4936472b89ea13e461343fd84461ebc1fe45cf8f06022227ec71709bd05560aa84f309ee173c24643fd87fa13f4395478d80d215b41d845b39a520e120aac5b31cb21e34a788ebd02aa3b343a1873b0e6613cc27c8e9f27963b1c38d862b0dea31dc62f841918f11e362d98e59079e16cc72c8d990f1a16cc72c8e9f07f20f0473c4cd189ee13d422692cf004214ac94a478d99a23434108820109f23a7c08f810b14cd05561c98ecd0f1a13dc27a94db1aa6055422f81491d5e114c967844d29ce386c291921f00320f041e78ec704760e9c6868e9f1cf23344745838d00be02941fc87751046367aa6dcecd04220804a638eaf08ae3af4a7883c1079e343474f811f1cf233440858a7907f23666a6c8e8a94f313dc27a84f914f210bc53d45b39d9a53742d980471b3116ce76685b30622366271bd2e90d5d16ce71b8d531d9a536ca76866129c23af424885b31d1553860ef81609c6f3b34a6d863929da15341d1880d113219bca7086ef1c6e3af2a70c4910dea538474554db9d9a13dc27a8eaf0732114c70d94c729b553ce98793069b9304dc6e454dd88ce116ca6e8d52a9e313cc27a81e109c153be1fc8c26a9db13d461954eb82160fe453d54e98176080410484f5028e06d40f1849108b22ccaa73c4f709ea119c22f8e591d5e4b6400c844ca9cb1ceca314e3789e613d426f45cf8d8e38da1fac4f509f202dc2e783f4a9c7192418354e1a9823b1aa6fc71709c55376a638eaea9b70c3c6a9478d8f1a13dc27a8ae115ba10bc75792cf089e531c3238e1b1aa60c3c76654d989ea13e41f783ed002e148498c54d788322b92074c0e501d21db2a6ac8ab0d5d4cb6173932ca9a7228c37c538da71a1be2a68c341069152960298162a55b13045745237826e52922d9c4f509f249b41f683ef298234342d98529003e3b1c94a8e79071a152491b92ac858303ac160478d89e613dc3c694cf187e3af427b84f5097e30f2a67c4f309ea533626f836f09c1532e27a84f303be13823c6c4f718611e0e3c68782a65b1d6c2f98225083a0e1c99687fea9934e3437d4cf199e23432a63c4f709ea530aa62c647259d530e09c844c99ff0e642294cf199fe33a413c8cf099ff530c2a183a110221f048fa8ce899d733fc9818ceaa987011c67454c189ea13e4a5fc5c307d9) (ReplayFast.packedGroup 6 0xe4c27b84f508a6531427f84651b4614661858e2089ff364c24ccec3061a385a064c49909ee13e4064449989fe287c2c0830d0622126428d4105807215146e2888d0f82041227fc4750a31125e01c810481cb159c2b485810b76287c2dc800f010e13fc072804f061a125c28d45b98ace15a42dd85b9143d146e27b84f90a3516ee23a85670ad214622dcc31101c9147640588930bad146e70693031b4d146627b84f91c564c0c6d544ff89ee13e467544fda4161dfa24cc087026e126424ac04f09291266043800f19e2529467d40e589ee13e40724497826e12560ed815c8927531c248ce3108eb1b1c968443d8866021c007843d08e3076c0b0446f8f0e207221fc455286d10f66788cfa88674c5c043c00f02aa338c68c80870866356221bc329060510ce2a293cb086510d62a28279241d021e0078ce309ea13e421b8d19046a10d40aa8545001e338c0438d40880f011c1d04087887a021c6ae8407071e147444986170bae1bd4a788d4c886b055468c8545086a1574219c4331a6910f62da85b71a7a0fd469044359a32003c6718155086a47bc69a4437a4da34f221ac5450867011c1d088110f82386c8fa440789ee13d431c863b1a8e33fc69543ff8ede48ba1fec2390a7e330a1ecc18707634c9c1c243aba7a24ae21cfc02702b90e4602e88c6801f003ca60800f07ea0c2605d82b4847704dc0ae41e9807e21aa083c3f90f1900466f280bb042213dc10084f51d06048c0868106801f0044a65800e8363354c404417380964b4c0b1412f8ad2017413a824e820f2a2454a842f151d04162a2924a820315148fa40e983be13cc27a94de81cb15a42b380c99ac24c0c6bd40678722116c45c40119a7a00446a083f91a8202ec0aa874304221ccc10084f914fe349a02dc4f309ea13f2008cd3900220f0469a4011801e34f400884f909ee34e49818d1d046e0e3c0aa80870a8601041d0880f297a35642da87b30c6e4b3c6a384331a7a055402094a90c32349a008cd3909f213dc9818d1d046e02941c78155010e13cc27a8cd11a8e137ca5e87171ab2357429f85b50c724e62007c155086a003c6a68d3d002235746a68d350176080410481e300b635746a68d3508c253b202dc08708c2150402083a3101a22644088791100e1dbc052838f191613dc27484f50922125c6a3839908a634ac11d863b00b61a8c35287b70b720f644408859019211d423b80670761032627984f709f231842618b2e810f13dc27c85690ace34749818d3880b718ec33784c9019100460aa80111a8e12446a080bb0422080427a84f907820f3c69c8ca3023e53aa008c393014a0e3c27b84f508a634ac967844d047614ac2918129004251c494a8ca31a72350401a83f900be1dc440a8d8e801f10d405d821109e6080427a84f90756003ca63801107820f3c08f805b1d3239c466383f9021629dc53e84bf14f5016e21a83ab001e004402d84571d4e02ec108820107820f3c740811f19ba018e1fc810b14f1016e21a83ab001e5394008c0111d2a531c7428457192602ec10884f309ee080427484f509f23a0c1e083cf1cd2330408f810b14ee28345438a8515060ffc0b886d9092a11bc1fe4011a98e3a1474a863902aa150422b839100c61cec39989b30f66206c3c280110ab61c6c74886f5187500467418c930176084427984f7040213a427a94710782330408f8e69006a042c541805f1b1e11c423783ff010e2a1c542849509260ff2007c3ab086a0554a6380110716150c020800f00b63a1474a84550c720e8c40380630f6e08d46c0406389ee13e42b485671b5e4c0c734405b808205542a1838b298e13dc27484f9014a018c64a8eb900b6118445c80e5100e2044404876f2416204c3c387910ee60f941f18107092e04040748e71260636c42b4805d1ab6093c1cf858f0b1a1a242fa816f0d4a31da074c56700be100407483b2820309f46f7406380821154a37881f0745016e0aa8543298e3ae4663846107920e8c7388807102604041f1400f875610d4008804102aa150ca6384f309d213d427c8517001e32547428eb9014a16e42dd84610746201c02d8cc7079239c4082806300ce3a641fc8c2718522b6c24c84ff0efa1e640c54105a98e0f24738876f1d0a221c080c3f91d31016ea63805b021237ba074c58f01161a8c35283092885016e23080e50082150c1d188110f22041c4048773192a13a406181b11b1a09ec3f187810d461a9402d929e81cb01042a183a310221e44080400f8a32145c1d58435002201040aa854309ee13a427c84550746201c420817319263a540748cc101ca190421c843f001e0034097872b020a36bc98183d48203040406241b3906a100a083c0410366041c0614105900e482c02082751ab6093c37880eb0209039664980410a8611541d188090ee6201c905876f0a2e13dc27484f90db212540728d8f1cd24c0c6d7805d04ea356c127839f0b1e1e042c686890bea05bc3528101020e4a7a072cc9308aa13a443f85f7092a1b64020854308aa0e8c406889910221e4440388410ede1464260866f0d461a9443e888110da20cc0728407086e11c421e40e583d203943bd8508886f20cc0fb84ff080503a621a81731d2a324c1d58011008205542a184550746203444c880710821dbc28d85190a2e0e2c27488250db212541e48e691096)) (q (ReplayFast.packedGroup 6 0xec40c44deba64e06226f2c13f0425376692187fa9ba706b40d284509b8b00e424b805f24a9370e0c592250d5536de0bf833e9b13085c44bc14f1b11223e71d87b8908f16dc2ec888f112e484c3e0884723e936c62b694ae880b20cc2024daf9fb20c347f04dad827e0d826d5c21b1159327e64f85069b4b00fc6d282f49b4f00fc0638da59b4a47d26d1d181061641226c0c14f030522f67738ef506163cda0f3c1e71de107961888f1a837f056c0df81e503811ea6330874d0f521eac45588bd257a1bfc3918d809b33010c8fa41e786163cd20c6c6b1115e1e7c0c4c18d03ce06226c7c219099e1f8c6c4887110de04243ce9277282936360f681ba9b13133c3f192790381360630c86a880eb4c0c03a82ca9af706940464a2d946628b46bac419146135be8fc919b0c3246626b0c221270535768588fc9061e42126adc4cf194535660d683669aa701e41314d479dee09cc7834d418d8e0d3a67fc07719fd33c67738f0a833b1d5c1108cf082a70884674412b8cc252d428440a78cc21d2c07184f1043e1aac45788a70f3e20cc0fb946910fa061c0c584030256029c36a814f02a601fc0ce877486c30d841834d3d84461a240b787550a1221c469ac79d0fd222ac69a4d3ba3b618648ee4d358e56061c18786aa9a6334d46984d39a04618fc8254d358c3e186c8244d31a072186481b431982ae199c18c4d2b8e9619843554d278d1205bc94f4d218eaa347611185088f8b0c3c828424f8f8a093a68cc7c7103648ba681c14f063133fe197826499f7122c1a44cf1a876519c1c24ca9845e148428f9273195133ae01b8efe99d30e14671d4d50ff933761108c9499af16dc6d44cd1a61e1422663c50902ae4c3a661c6890d5533060c38cbd83da06da65bc2291929057609a815c9957082c08e4ca9824a03cc3074ca3a1e6327e9328804992b1d7499e880499274b140444c8f842e4d8a646ce370a11322e3c78e1881971a2435740c78196000c0634c73807631ca63bc1ad097531ce705808891374ba428446218c421abc455889a98bb03c4165487390e622743104c278cc2314a597d4b307412c5643e8aef914e1aaa567c2df0b192a561c78e1c94ff51849f44a7da56a514a53dc223275129e629b92008c8308943204a778e9652da50fc0351c3d245626092f492271d3ca0148c7844a4dba45cc4d127e51a8e2b786a2913300fc8fa487f80820e8a435c53f270d219e2a4921a90a314fc6e9484b85ce4a8a282c4eb0a0921163aa921c880f1544203466f82f619ba41ac2751ab520c60238d30888f1a5c2234825845a50aa3f1c21d27291ece1c588b8824f08e4093478581e64a4a26dc4f509b51e060fc820502451dfe2b3856921f11dee2a188a48ee32d7420d8b648e77012c0b147338ade15c43a3472b8d120c92378c5071062101236cc1a3096d1a9639f87390caa4baa351c5bf0aa614ea337c259067d190616d8383250222d231fc46108ce410a2fbc5f706160c448bd45f7a0760c3480445d78bae0c34185902a8baf401c18891748b7716ec8c18311201516ee186830b209516e6009826d04d632aa28dc64d060d146627c80f3042513fe11081868927244c48a853a8923086c1128221140511d6433884488d311a40ad814f159d11a655281571629114e1778316887b40d485d831123b110ce302853a8863038c20e85f3080908d639887390e3508460ca8755043a130c983887110da21bc45587ef24ee1ac4930830f0375080627a93f0820b08bc09140c9843a06ea043c755285d016e43c8803071100462c0843d0022021c02d8e5f0ab235d438a830b1c4e382436380638c9219da02dc0870022392c04380111aea08d406484f509f2160402d800f19f647a4004926d1c8d016e04380111aea032411a804323d1004611a80c90e861ccc27984f90b02016c02f843100c600dc00885d30a7e18ac08293870c2e222c62e8c730f0a106c044410581ca0412008c43100b61574a3a8235298a00447508e2f023f1b1c646401180c60324108820123de047c21983f929b21d0c39984f30b02340c742810b150e106431980108867039427984f91b1e316c53b876f0216107c4428ce90a8a1632218c581086504166c481051bd5016e2c08433298a51d4663855d2632014464f805b29b2332ca748cc087bb2db45ba841916ed08d623a823481d3214c453408781d2021c022854300c60e8c4048773298a03941ee8d8d086a3a621eed4c51bdd021e2c08493010d03a623a80e9046b376413c8d6e81d303a46b7854328c903a62c0806308aa021c0748e32829b07740b0406380c6053411a84751c4d08d6a62846308ba3aac68f8e30829b053403182350622399211ac14d00c6051c27b84f508ce4b841cc84530a310536031814d1aea119c6d1414d829a53146c6414d80c6117422c845f1cca394c68f8e2680c703240a68523259e157428d94f1079e018a0a6d471019213dc27a849123de018c69d844c80c7018c663845f00b63372031c14723d653641cd8211040205346748d811b1a047c0318d88829b017c25e838d01ca08d42a2827b02ae18fc963877f0f0e1a843b7888d1b1e0ecc2c686870ea60c440a686ab0eda22bc428846908621edc1ee92a71d29124627f851b0b72116424845b98a3611d4719451b8a363b0c22f8eaa8a37119422c8eb889ff) (q (ReplayFast.packedGroup 6 0x4d7439f94dd25c2183c937853526e653941a0814305f2120c25d8371160e508c11a84bd17ee2b9442ace9f19062cd459c8b370cce2152641cc8f03da53625fbcb3d17ee320a5ddc7550eae3062583c5a70b02508c11a84bd17762c1ca634bf5843633a43438bf4960f1d4ca738b1305ba08846748687160d539e95e8469191e05c45fe4bbb95ee2cf45dd8c050eb64a92a72c34905114036186900ca9bf15441c84ce98eae33a203dc0ef00f553761448121261e0f1c2d387310e8a1d0c39c87330e7e1814079841100f60e5c1a494bd0681495e02f8c7f8072495a59dcaf518fe52dc59d41538eae054aa6dc22929b52f8660c819d17c1536e10e82231549534614194d08b9317241555295829e4a529dac22b01aa047294ac759252932ae0fd8caa82f703bc0bd807a95ef536c57b4e858a3e4ed2607cbcb05ba2e3a5ddcc0f05ba2eea641cc831d0a2bda59ecb3d1635536e56b82dd1581531ea638acaa9b3085c70f81b702e249dc60a87fb0eae4ea2a6acae5298f0b7455c4af595ea531c56954cb8fbe1feaa63c2dd157953063378a78a97b090429d82fd26e54c3e0fd930ea9770ad41b482aa962f2b4c10b8b16a96f05c48c054b5847e0ad2a1dd43b183152be9d493b3038150466018c0108322fe259ecb0d05ba2cf29dac5210c1d2fde0cb819517ed2fd69da8197032a2fd28cdcca3100a12f43fe8235115650428c9cf3b233646248c994a980be31ce2a48c72a91f086c9d493b3036d4ed610d93b527514b8629692e0a8971d1439c87430e62512aa37c5c707e1519e3a28743015b02b405582128ee31dc45155463802a005c07e545385de4fd2527ca6528d2293aa25d2cd04cd50ee60f92e9163150de3439278a78707e49e1542b848a0b1263bc02f005a0bfc97549a1844641424c4c399072e268463b8988a83308fc120899f1ab2261aa0ac15109a21d3c94a54118cae1ab2978c1fb25e14e1e9c38798a807110c3524855885e21529f9c0f3013204920ddc6d50992065c0dd50518cc21d5482852858eaa4a123d6c151098e1eb29f8c1710d0e480266cccd90d5d4fa62648bfea5eb1d2c10b81510cbe4cf2979c21725e943e687c81ed02a24bca69ac16f0d1234d271bceb90d0e38da9e8c23f047a0904a0c4ea78e9e132c75353c5848e0c9a78acf1504ee415a9d4c21b07094e9e2d68292a733089c20d8508a72b132c6515387832e1df29c1c3d302414dbe29585310c1d4af60a787ad842e1eb41c252a5844246041c281ed10021eac9524d8d82a2088426888ad0f5b1ff4400879d0f5636320ddc1bb0f5a4af29b1c4f102de040a99ec16f0d123b1a925c75d24954ca622184daa6230cf419d817b04c54b3e3a792cea58b1d3c0a792c4a61f082c09252f5829e3362978c20b02454bbe39c873f05f64b1e963834099bf50b43308cdea5d31d2c10e9284a5c314cc30752d1832a4a92967c22302ae132ca7952c784060d9a53bc22314ed4b162679294a54f08f4120833aa5474ba43565295842e4c1c438886f0f3a49dc6c6cd8d030d4a16267866120a341449834855a88611ac4268854a4f351a436b88b70df549562b785b0a49b0264149521b8eb2197c265921b0d5a1c8c30c86f6a497088c0a790f9099a4b9c0f692ee8867182421952438cce406a912c16f0d12480290dc74b0cbe1aaa8fcc17f23f2350a907d22509fd46061109180a403055c3338ec6a3f3194c1a051dda1fa350a8c0c14f07b143f612083990ca614ea663c223198d35766ae8cf0a1f3088c0a8930f25cd42ee36d849d833612720c6c157031942c611f823d18b90636333818c8d63191c33d46ad8d621c7c356508d8d0e1aba842c01504cd416e333866116f54146438886f1156228c3558723257940e63338c56a017504419250098976080c2414503844605bc281500782e235827f0c6d706b11bce03e86f29e6b22ac4518e838cc23a0a78cc27904d63c626ecc74b285a19846ec4f079e0e3cd27ecc5a10c5d10161d484049e6b42f413590fc9e374d5c9884f0784f209cc82b4ef782ae0622773c27d04e209dc82d4913844629dc32f872312253b3625e8ca29d8f33643554ebd975e106c5d34eb98eaa1422757c7e51d5d3ace0ef8e909d5f1fbc19082b906b1140e98785028193042406448c9899a087c3aa88c902124e9a464c14f0eaa2324668418582fe0d02064c14f0fc6133c438886f0f3a49dc0c281ed01911dc627d87709d4f4f14a5d4ea1a3b609e485f4e9f829e055c59a4e99821206da74ad2f10a0d39e6129828a9abb09f413b8d5c8b7716ec6aecd5d1cf24342748c5f7217e3f34187908888df017ca3e846f011133c645e8cf09d170654742c1711c3d3a0e37c87230d553a060a781869cf30c3c188908c9ce334646d84e31832a38c2736c74f09964c1a734c42f08ed399611585189cbf49340c54873844621ca464c1ed11913906720827d04f23c02727c2030681392e0b7872a9c8f12e425981a72591390685e82771e9d38ee2429302993f1d7464f4e3182de387e0a78e1e9c5f4c9c27f4e2b8eb21422713c223159538863ac85009abb16ec7e845d78bae357270fc2172652061a310c7530c413876146829304a60d2270dc4d70971386602383a29c2f017c706cc931cf9382e09a818090e71d6443985089c130ed43074def8eba4e221d8c221029e) (ReplayFast.packedGroup 6 0x34aa0e0c0ef148a070405d8a071b8e2f143a58a8b18052f1655082db17892ee616d8bb8947b28f452c41c181de291405d8a07191a285c51181c114c1288e2488a22947b2a2416e8a3c992b16fc2f74c21844e3ae260fc41b174e0b6c5fc4ba3974603f45e6c2b30c5d2f0e9e583d4977b089c64a4bb3977a29925d1c0ef140e088c5d18bc3192a2f325d1c0ef17462eca5fac5ed0a752ece0778a0704462c6c3aa80bb17652f86149828b00de512a5e6cd3f18052e8e1b78ba314ad2f1e45186f697472ef49ca8a6895170b9c16d8ba3161528de54582e7146d2ece50b8a5714470b747af8a231002053c8c087ab19792e7e0ab866b08d52c6e5cf8a3f947e3012586cb1b05b62c325cfc0ef14e528fe16d8bb286c32f1c16d8c20837b186c0de41bf8eaa38da07ec2b301de06fc2d68a45147e2e7c4b085a70b0209a439f8bcd254e19bc1b080d701a208b4a609205006210cc19e80fd17c10d86503821f148a16046748361043e02ec17382db0eae2c2c9d4814f291e1ff480c81ed032a0ab43ce8fe71f8a060c2db829b0a9600e494c4bcd940e087c5228c1f06de2e74550874b1a7e2fd45e64c1f940e087c5228c1f06c32b5c0a783611533121454c4ce9a95647b21b0c68702e20d8260fc21f05ce0b6c3ab8b910d1205bc9008bb897eb1a240b7920118192e7e2d68581140e29045cf8a990b4e15bc39f8c1f0cde05fc91a8c1526de2fd40ea823097eb1d143a1946701fa2fd260fcb9d149234f45454b9d85ce0b6c5d84a3f973a03bc2d68a070b02307c2428a3e983f291452b868702a52e7607785ad14820acc07785ad148a2e742d68581100a466c3fe8bbd115619843564c158c0a0ed48ee4ba587a60a225cec62114c12e360a184509633135c38d4b0397fe10bc5fe4a8b95162f3256bcb1905be2c0a550cc1f05be2e92526c68919d1292620f8c028f5329243d48a4c95170b7c5c641bf8b5a06fa378c74f0de1289633086671519284e5318a13144a2a846c68a8a949f089459b4a399492299452c92f514311a8e0fc85108c432e7451d41bf81de1cc40df8a07148a0f1c2c085f10e7e0da41b781e103aa1a8c288862114811a8e1a4817f1472350a310c621173e2a62310c75509d628fc34386af02a6293c45341bf81de29141e385a7050615bc2c080bb0be21cfc5038349037e174c2df86a3043e2b5c54c81710c423a2c0c3879d0f3e1ff44578b370d5a199c6064ad7869205fc6a190fd29a11a8e4b085810e7e285c5cd86a323f22b5a0dfc0ef140e29142c08c15043e06fc2428a991d161a1c0b8815306c3061c3cf88af0d5a1abc3338753181906fe1a480ef140e29141e385a7050615bc2c087390e7e29045cf8a9923f205fc6a194d124b2050c87e836106d611442e381bf09723b34a1d4c15942e3054520848515af2b5c51f4c15991a305450c90f914b11886343821f0ea618840889228998313942884c8d8eae1d4c5304b9b91f20b744704a3785b62e423d4c2dd146d06fe17382df16062e945cd84d10f5206fa60cc217029e33020e0c2dd143229642348a65042e13443d481c0982b466c5de82dd1ab6288a5e1c41f177f2ec416d8c02977b291c16e8a9e94734964a684a179472290c50b875b1747053c8c081ed291d2b5e343817115ae2984511875723012b5e16e875314324bcc3574a8f953228fe5478a3e94832b5c5204a9995320b7c16d8c14973f1d5411192290d0e04446464b9d85ba295a56bcba305ce2e7a54ccb9d05ce2ef2520ca4115312a3e52d82dd151d2af656982db15792b0656b82db15812e8e60c82db177d291668d8a45183a0b6c5e14a45948a2e8a68dcf4f1539022e709808a940f3d4468d8a0905ba281a7afca612752288a5cfc2df173d3d4656a8a1105b62afa520ca4105ba297a7a7ca4514c53a2e74f82e708d138c600d802901b135ee00a949c995352ac18340ef813203ba641c7390e7e4022162c0eb0589303e2d185e90c5d2fde3a58c1a97eb084c5f0836097cf15642f74be18e8a1d0c09d8de4835306a46bd4bcf8eb60e1259ec33d05020d0259bc75707090c86a068c5681df4ddc077421582de0c82077c21505264d7410a812127860d2406a80ef261e4e14146823d23ee09640b0848d166e4b8474293732632051423d83d4966f1cfc30280f3076a2cdc208848326e6111493440efa7864c3c0908745045e32a424281250a3247bc07783d5167715dc1df4b3985ba2eca583d0d315ef3f4c187908e90ab215430f86191ea121567a7861b1ebd08569ae82690e8a1ce43a187310e7e160439985a7079a0f1c090930f278602ec06a8b0705062cdc6418371042a19bc19e94bd24b2171c24184bb15ee2fdc42a8ad517ca2c647458c1490ab1cc48cd8757167608bc28884bd10aa2fd45554af781fe464c30d918f15eb4274422c5511d2d0856122812101aa02eca2580ef024a08541178af715ea306456a8c1d108a2f3257acc5323362f8457a4af796722bdca638753243a303a57bcaf7167a2f9c7188bce96730b7459c8bb2991f19241824c838e7e04849878b07047a0a0c9ae83c7166e320c337833d05f24dca641c12127864c3ca2580ef024a08bc39c873f055a0d9c92e848309192ce66748689181d2cde1cb92e1166b03cc2084b07878e4c3c03d812101aa02ec9e185a70e621d143a187390e66))))) (q (q (q (ReplayFast.packedGroup 6 0x384e22f8fb09c13478422e904a9b1f4a8458d4abd88b6119c55e826f207d2b3655e8acd1fa92af622d84671f9d288e55e8a2325bd2d765ae8b669ac7358c80084611fe1358e23284632285351e83b915704de436a672c8391122176a66fc0f1023915e62bc8260978b16f496e812695772f1455d4caf956632dc5574c1f956a2abc16e8aac98373ca413d907c96bb2d9420c8b5c8c47188c99d48a188c20e8a311c8a10c45302e0548e6a8e871d143a194b08ef301a43bc40c3814606d40614c09986e30d420c8c22978b3b9c78c8d46978315348684bbd8d9a0f525dcd00f2036116c8094bb78a8a479a586cbb71dfa2c347a04bb7976e414c13a909a976f09ec13690ec971b15242a190ce963b15142a5855123792c6e2bc8262962f45a42338ffe961b09bc7884b0ba516153c2a8914296132c24233845d23412c268c8845f23152b465688eeb1dda116c77a4ad195a2119c22e8f5695a33d2422f8f46959b11748634ac78c2e3ca2561c04f240d2aee5608f2715763be2560cac125da413a560c27b04da43721f2c80710260f9255ecabd25bd10fe7fa8ffb1fe210fc7fc4abd88be119c89d4abb84f609bc78643e3903e0f8a55bd0a31f8e117c8554aa985b22ada493c94b12aa250c97d89269547466487582751e752a86302926916692a663298b8c952f010c7754a918a9e3692545c5b701464e8c0624a85a16a0fe485e4a478a92470250bca17148d29762618c3294b71d5c527c1951ac5291ea6d8b1683771d5c0dd8386947f08a41108918947340f422d90208c471d6c3114a23a4f63fe2510c7d505852866114875d2669285ea6d822104362aa24d2c75b1ac1068607881a093133a1464a45778aee3822471cf4302123eb2095c755025522fe3fc87ef0c423aba44dc35f05691e9e3aa889b010d1bfe395862183da0d6a07ecbc505ce2a82077c65f09964ffa064c621019203f41b780ef0f4e2694560874b11c6174c9e684bd0cc21bfc45f88031596240611288ac8f4f03bc06480fd06de087c3d38c07147e2fec3a593f1090a2ff23d3c0ef0192188407e836f05b6238c2e993cd097a2c6c6ec8bb481fb03bc3d380fd180203f4077862111c617ac2e98601183e28fc603821f1d7221bc451887111561d5474140fd81de03f407786210c020b6c75e8bbc81df03bc4808a0a9227110c246490181de295c077862111c617ac53987570442174c53a88ad0cc2337c3fd88c98e46534a44bc661037650b207ec2db175d032631093bb019203f43d3cab905b62b2a0ddcce50d5903f63d380c981de032450d8b1305b62c12064c62111c6189c46480fd112e240410b80c90bfe17f439c8731029e06ec1b882af06a2285ca0c89891225284e7d481091e7503f607e80c90c420b6c607935d0c4e0dc41578a1712c625942ff85fd0e721cc4489c53b05f60d9c0fc81ad1981240607e8897180e1d5c9d487fd10021e743d583b102123062471d35d0c4103f644b82170c4217fc2fe80ef01fa1d2c464890111c2238c29d8661029e06ec6bb8a5d14b6110c51c86790d4a0bec1b849019b1a23ac4728217115a1ff43f08d8d0e9617fc2fe853b0cc2053ca5b831703760bb4541867928062a12464cc0f0c4103f60778897042e188430085ff0bfa23fc5328901148e2a043ab8b3701d6053ca5b87fd10021fe454887e10f561f5407e853b0cf228945468317283e0bb4a018a9681fb188407e85f10e7e168c2f48a17056a05fc1b8829506be50ac1a04897947e03bc50940a78d0e05c405347a781de282a1b0d2591a8503260778a1901922af40778a190192244c60082db161236345db40c98e7203bc3108601143217c4064875506c2269444b8acd154a038c20d86610f4e1f8ca268ac710da2b4441581ad08060f5c9b8425180d2094244bc2db149e2a8c55d8801083621d43f1436181de18843008a1906c22c4c07786210c02286406494db06c24a146058b1d083623246084361983e2ef2064d4db15822c341b08a211812032444b4a21899e1d3c0a78be5021a363a50cca1914be283c54d8a211b1a2a1a50cd4db1446286453292e914c5288e3ae8385100221d45398a751586286a489cc1b05b62f02310ca8b06de18840778a07148a244c54c8bc50e96087c5114a99843e2a64522491381de281c3108a4514822c2c5e2891317712c2e10f82e7083e2a8475c887110de22ac451921b195d2a2e7098c031c2603bc5038a450c421d5c16d8b0b076204245454e139b8e188256cc4d126852b0e3a592868c4318840778a708c4303bc3104a37829e05bc17781950206392c3938efb0fcd1ea651b87a8934b2b0c16d8ad8838313649a640fd856603f431781c091ef23dc4b782db13492fde3ab8bf6991b012406c4a558dae29525f2c14f295d2f869f48c0697470a4c197828c973b33c42dd846f0bad2e4e30f861b23cd2b5e672942e94472e745118c0c95331d4c64641c1838203bc5d18731148208b40f08510942f0d245f041c181de281c5d18a450382285c52080bb15322a2c56b814f06d62f940ca848529b12a2e3ab8a8a953303bc5d181c1140e285c52080bb05ce0b7c56b836b1726065470f8171153132366578a23a7e22a6250bc0ef01fa2914a5591ed140e323405d8a171446298450c814f056634c269fccaf17732ee46064d1b8442085c50c4cbd914e) (ReplayFast.packedGroup 6 0x15c096855310d2201c42488130102335465383df008e37fc65f8cc509424aac1888ca08103202441c88071026148429e84f109d600ec98e84d507be108c08581110102339c6c594971afd020629e824301023a5a121c80709de1dbc27883af007614f498e852304860534682947919f921a629e88a519aa329c023929c90932034434884919aa33242308dd09093201c3b785230a7a13c4277803b263a326423084671d52352ca3c88491ce5326640688690a7a13546e88c99022237c226acd9726fa04446fd412d8a7a333c0968ebb08c232640888df6825b14f401d931d1d5a148c05b92ab1aa2119c09640b789e213b42508e89114a201c40983df07c23b1405280a91a160ac46e6405799b602dc2e980570abd04b627684ef09d631b42428c7080af02dc291853d09e213bc096805700e2398c1ce8807101a1dbc409884110d20ebc1ef93951ba239bc7338e731a2a1352731c12d00e2015c05b84f109de1184233845b1cc6201c3b783af1af239fc7374e63880e4a746c88d171b1601045618ce6825b04b426a804b0b4e026a26ac0b709e213ac26a8d172462202441c84210c3635a26e8c4ed09d6398a26ac0b725ba186c121c3111a4902de096853d1b2e011c98e8407100e204440987c10ede13542a98eb1268602dc1888d56816f149c29284f109da012c09c8031013a0f8474780b1016e34446e8824304d2026a9a1c4f109de015c03883af1cf513566cb8407100e1dbc27884ef0622354426a805700e20ebc73b44d58a7a011c98e8ead0096101c4068869100e204c27684eb26863aec23084d5035e481a9a1c5270a4a148c27884ed009604e49558031094202741f08e88a63b116c98e4d97a686365a096c0ff025a015c03884f109de13ac9be8423106e1dbc1d78d78825b03fc29184f109de13ac9dd846708b604b49be8423106e20e43b78809253a00041d78d791a2e51e46c5412d81fe14f427884eb025a4dd41d053bb81fe14f464c531d87464c749cac4ed09de18e421c412d808e04b49a1c5531b39326627884eb08464a1c1ce412d808a0104293852509d232646858d510236046409a9372825318e427684ef088204a409694811a65134e0868ddc88eb13b4277863908ae134c23a843889a713b427586f508ae134a993c0b100613b2e30d8ddc9bff13b4277845b0c7237fc1d24e7f862234dc09c873a9cc71bd42694dffa63a10e26d0c10b264d336e6d08cda87bf13c427685b507bd336e66d8dff1d95368666d8ecb106e1dbc9e78e7f1b420f047314cdba776336c27884eb272a205c41d934308454e569dd8cdb1b42398c27884ef27294eee6d08e6327760f4476553bba77620dc3b78da11cc64f3c1e28e7ea79f13c42779498a77737fc1e98eca9bff13ac2788dfea76302941f0539587864e526ffc4210c3e37fa9d1c76f28f94e5673f884980be0eba21dc84908754df627884eb080e4dd694384229b4337fc6d0855109e213ac20392dd101220e421182e51d2d4dc6214883b0f794b7627884eb25b94d0e0888dfea66b008412c83009a5b15446965327806a022298fc7c1092d2f1611c8bc4993f08a464f53058ce219cc21952fb86fe1a543a352f58bc64dd2914c21f010a48a2979c6031e9d4bb605b93b0a3e3167c2ca853aa10747c41335005a1060c441869004a1073f1c18790828c9f0c3c836464b8c9e192c3a350a388ae428a974c4612183116c86052e19876198461c52df81ea209a96ec407250e1082950d025061645ba94cc57504c94a2e3a586d7272647ec37d442b88564a1e41d880a8c8719143218746a50b089456bc75715ae0e1a280c74f099619ac36b93fd0a0149ee075931e94674ccc3b493cf146549be2fd82471169486e2f5862ea3f31a44347853a99a31d74113818719a21e7408893bea3cf180c8f0c5eb28bd2fd62f28bf4a3bf0ab499951dd8eca4c1434786710d9d46f6173933aa3431da4319519b810a0b84a1a93270711416e0b886870eae0e1c3fe879d10ae22ac27f944308be1aaa69fd32726752d1e3ac8b4697171d7c38d4b87876a50a25a3c227083e1422224c449097528ce0788104944f289c5a38a3305b62d5a51ecd3f14792d6682d8b58968744b489886f52265289e5a182e705ba289a5a1cb4305be28a25bcd46100624c0403782d096b32de43358b8a946b2d6451a82e7170d43b613590ec85a708f41695193844a188a8c5c225070d43e6262842f23bd433e11281baa16b44e48aa84631fed382670491bea11f358c89e916308ce3fea80dc4632275404e20e81149ddb44bc776906ea01f131432f91ba99c7338c1c35009a27a457422e8ffa9fcf1d44a64942c8c431ff43fc87e90fde18841924fcf8e721cb43164fb18e721cb43184f5f8b3e165493a4f57869e0cf27a8c5990b4649d2008c01102a93d3e2d58f478eca18ca706c05f0c3214fc13e8e0c9e330b2458d4b8d8aa22e32561c1dd1585291e2e98a4697ef1d545fb4d1b843e346a5ddc7531775386e3708e1a9e1b1a7c8fc4efb8bf64df26dbc54b1131354e34f8db6888f15f46a9417982f2111a0d9c4f103653bb613790d69d9b0b8c16e8b449d7348cc1ce4eaf87a618ba745c5c707d9351e7838d469d0750445ae82e3139539ae16a8bb0957b2af47044e4b831638de9938382963701bc58d4e1f8e721cfc2418203096d)) (q (ReplayFast.packedGroup 6 0x4e54220845b000a00346488cb502520224331859b0e66142c246466384d216c43668e248aaf38fc2ab8cba875b13c427783ad075e144c000805f263a32d21d3c65b09e213bc73b8ead074e0f3c72b854d08b64c749ca80010cc50e9e756865b1cee13c427783d5199e0e9c02f93950cc7494c1d7465b87820f241e38ccf1cae3ab42abc03b0a9a4c7226ac0cb19b613b427784eb18f60204245866718f9134e2778c310cd63112065ccdb019613b42758485091231c4237c66719090e7605a83f284931ca40f581f30e42489a065c48508de336c02b8003073a032c25083e708ce116c6a28ead029a0922254c0f325750926682839709d6271426984a9076a0f4c12444a989d64a6c1e98cc487cf13ac61a439f83c2139a065c48501950a5e00d802d02bd08ce00b839e8197336c1f3823319b6015c00184a101960e9c1ce839707d60a5a1d3d31b079a3ab422f8d50852f0ed4244800300ae336c27884ed09de395c7268e3f07a618e422f8cb51a66017c1d7881d10321e1c3bb84410262381c12084d30906082c0be8415009e495467c82691b41092665584828467032c1ce800300ae336c24483e70952129c25083970e4213bc27583b51a8650a4949820b09061a5c34d92d70a76006c119824113fa233c48c896d12fe0e9c1b386630cb648746e08e3f131e092491782971c71032e25084850195134e2b886970a75032e24484f109d6316c0018cdb03d607cc3908c75076a2bc46a18bdf019622bc453879f0fca061c187872a873b0e741f4846f87ce336a214c7610c610f9e27884eb1852135c2438c23185e197c616439d890a13b42758c4684871bd42ed400399b6000c2a084d2825b014405880d8810313b42778c6c8007000c096808083eb10cc2078415016203e4018412d99b64f2c59981f5025a33820fac3c100ae51c427884eb03ea329c6bc810b279e108c41d881683eb2ccc02b9471263200cc1e081f50622336a0fac4ef1942345c69b827b021611ba096c31119cd0206001805723de51c46ce85571a22042c66a400399b6150427684ef025a000c0fa804101024c741d08e8f1d62201c121876f1d7e4f3c2508e7b08f630f20fac12d0006336c2a081f508b64c749ca803b1086335440a93cf079239ea0facd111d62090c75f81f508ce2b0c6ab42438a8212f423086fd0739000e66d80030852170c1f380470082150427884eb1ad2339c30f8421107220241ce824308b6525c6c543e799b6150427884eb0742201c404876f10724f3c21184210c3e0acc6778ddf02160f2465640038a8213c427584d50562000c1d088071012204c41c83e70842187c6dc400389e213b42758003008e0f846b488210c3e20e421044d58a82020427884ed0fa60e84452800307c2208426a8815279d1f4e27884eb101220e4210861f19dd020602087d3010110a62a082b31a0201042149287074110a62148de289ab33f41e48c9c825b04b472e442989e213ac30f810d085104b61598cf91bba04b46b943e789e213b405485bd07cd0f7e41c882080af015c66d84d507bd1e4e09b81628aaf13bc1e783c119aa39ec01c827b08dd13562ad84d50c2e187c6fd44d58ab614f427884eb084220dc3b793cf09a60f0473d44d389e213ac30b8421107220f4448888b0bb2176c28b86610b110f7e02b85570ab63b143178df709d6186c2778c41090a3132096c4f109d6187c0f4810d26e104a60888ddc80af015c0948d730aa6395c09682b319f104b627884eb09a607a46ee4129825a015c66d84f109d6397426a8129106e3b2c21041298a42204c42083df1c8a525c0948e4c89ab015c26a8cf889a71efc41e84d30845135602b8cdb0a4613c427584d5084620fc3c88d73007e0c4417a830d1a6637046e48e0689ab015c269412d80ae336c0968e570aa6397472886f51bba13c4275861b19ca108221cc04f1a6504b602b8cdb1ca213c427684ef09d604b4726863908ae10e442188390842187c6ee412d825a07d6275880d090a30d2096c5231ca235cc2328d3328f238fc2b393cf0ede221421a8ddc80af336c29e8057025a07d43c9804509aa11841ce88070dfa21049ca44d58a4614f475f8d4b09aa20dc41c876f10124f3c1ce8e7308b651e4754479383ea14f498e83a10dfb201c404876f10724f3c26a8ebf1d6239ec230847b1019135627884eb0c2e10820fac53d0486201c3b793cf03e9090e203839d08c236420fac1f51af24b7430f8dde83eb14f43c981f504864ba437e8d8a8487011c96e931d0c3e37b20fac53d0a4613c427584d508f62294404883908460444406824308c207d2406c4ef18611e4e29e84f109d6010498e83a1101220e4211810b021a37b426ac47b09de0f246188461199104b602b8cdb0a4614f409684d500824c741d088070ede204c9e780811b1635e46bf84a108f6112a26accdb0a7a135422d86fda72a1ddc406839c89ab336c02b812d19ce148c290853d09e213b46c594971afe090c6bc93cf102e1dbc411880707c2000c1d0424389de51e423d8d1708ce30c2096c0570b02336c2af812d097a4df496e861f03eb14f402383a110221f042e9872703d607d439084ef09d617b424b81130f26228c37e8c51090a3112096c53d008e4c7429183a126fa201c08688130102378c1888ded1a2a3492040c4f109da4ec202bccdb0a46) (ReplayFast.packedGroup 6 0x3c72985510aae0e8c40887910ac2031417a80a51b960fd4743400f8936332c00783d109a915860868df2801f342424d8ccb0ac2394c007947506223b0a007c3d1001d158624d8ccb1a1200fc2a891f50f7e203c43f85578aae3b0ca628eab08ba0f4c007455788ce116c2b08d4c89ef4f5c45244e984ee37ca24dcd09007e37cc13b810909d23a1c05280c50936173a274c4f509f20fd46e58da50a9652fc760449b89ee13e402e805f09350f8e1f1840689ab055413c8df289a71d4445687fd1e6a1fea257c55b291511d6051824f88ea1454289824f053911d68fa84750f72145c909829c8903151413d84972736353a23ac88f23e9110655a814f160110e617786890dae32f43f287ef0dfd0fa65a392652379092626288ba83eb4e1c0c341f382ae088c0c341eb9dae3b7c1868ed2800b4bac3194003849207d40018005269e19e2002c249000a000c32b872909e207ac0f98721163e2b6c6118475185909260fa8005090e09221d6c4d702cd06ae0d583ac87cf012499342f1829e2baa0fac00509e213ac6144005800607d435f82f10cf607d439884ef09d60f9c61f800508f610e420783e900061afc62789c705e21ca40f581f30e42147c220400587ce000c0fa872f0e621afc002848c887312040fa87310006195c39484ed03d607cc39084ef09d610e463d83b5082a2bcc07986ab1b862a4c458811110060e1c60b4439890207d43b18438890307d424084ed09de13ac63d876718f9120624281f5000613b427586bf19090bc60fa87310e5e000c32b864705e212043b380050e5213b40f5872109de304c6798c7c890313ac17884ed03ea1cbc39880030c8e13bc0028c7a85e30f9c0fa872d0e62000c32382f1096e081420a84ef09d60ed461f43e783ea000c3b387630cf10bc60fa80030e161afc33c4005876a001420a41f585e207d41f3440d819614ec1f484b885e3121440681f583ea1034178934f090207d40f9872109de2ff48c08ade890313bc591446f8c8a191c36c42f185e210e63508679000510360fa8438877b0dc4273944885e313bc17884eb03ea30fa178c1f509de122c62141f583ea0bc424284ed09d6122464242f183ea121439484ed03d607cc39084eb24022bca0fac485077a1034237847d081a0ef423781f5081e0fa41cb869b0d261cdc10784e90006190c079820509d612dc1788481138a14ea240c0030cae1ca40f581f30e4213ac2ae85550c560f54a12807d1b862b8a0fac737090207d2237c20f041613a43a383b5090612b4207440d89121cfc1de820b081a120c0018647073203cc24286010c0a1824001872903d607cc39084eb284a110632b89c508de2b8a1dec0030cae1ca439381eb03e61c8427583bd0882121424483b5082210541cb83e9138a2b8c62784af0c8e11be237853a895f350c70f8bd7097a4cf4355815111522c9c45184db0df63142253c4d127d62b6223ac1511d8d11be2ae855507aa01f46e143bd8c120ef420a44418e5213b40f581f30e4213ac242848915e6480464244098b5218ca1d6c1a7006107d61028409097502de115929081034ecc1c2400399b613b427784eb010207d40018c7b091211ba02bc40f08221cfc002c20b0905000e002800319b60eb402b865b081e104439c82050975015e1d68005016e103c1d683990102015c27584390886271421940b783ea000c66d83c707820f2472b8ccf0a9a118405b8eba887313bc2758c3e884f103c208873927c90ebe0d6937a875b020466d81f509de13ac2788c610912199c63341f58102001402b880d09e213b42758c5b13ce31c44f483b503ea320c22184328103122c2428cdb09da13bc1d68c7d0cce02021d6c485000a336c27783ad074f1d8c1d343ad9886311432f8c30874f135c3518e1a83eb103c90c847b077a081425d80cb8dc61b9c29d40058196121400241299672314a002c0050006336c27581291d7607d472b8461186907d6002800302523aec02b8cdb09d630d498c846500a63542094c3cd00ae0e5c06584eb000a336c1d381f5075a13c42758c2909da311c1f589c5019600141cb805719b613a423d8445095e110c61a84330252118420a8d4b192e341c0fe80f325364f2466441f589e213ac61484ed188e27141d7847b088a110c61a81f5025211840278d4a875f13ac1d6cc3508b6118475443a7819600141cb805719b639441d38cf9075a393415984751cb90eb627884eb185213b462389c508f611142218c3503ea04a421c43a799b6001427584ed188e39441d38e5d0dea3144370871b0ec23b2c62643a789e213ac6148cdb055e35cc6ee93211b82153c01f810d175e0bd46d2878b05b220e421340cb89de13ac61f80050006336c277848b101a310c56f80cb08ca04a41e68eba849313bc27584f109163182094c46708ca3942065c72903d607cc3908cd8801b03cc20a40058196000c02b8cdb09aa128432d83a7001a00143c285a90b5a09242778a8318de2dcc0948aec849312841d385a909de13ac12486671901092626b84d282530214124400d89e213bc2758c610916135c62c8c630cbe3192002ccdb00ae000c26a84a1074e0f4c1e6865b09e213bc0028e4d198a39bc2a6803b00be3a741d7400599b6000c26a84a10cb6015c1d383d3079a129c06584ed09d213bc31c8557075a207440c87870eee))) (q (q (ReplayFast.packedGroup 6 0x493c8fa496191b6258264cc5491149325e2a891f4992317d42f9896511b626c2128c56d04a1249664885ad0c5e17ac66e89249923106c64089b090d321a47764c8b86f20dec4ae4c85872a0e5c59a4c81872a0e5c6224c7d855a4cda63dc09907a931c626b8c6298df00bc012802b003a196a3d8c16f06f21ec4a094c6d8e7e0b32633c7b1277123ce6a1897891ab133425f88d5183a23ca632c41b083e277a631c39707325232630c4d91839236e3068395072e03ec20b48d991b20b8416a88da91b3236416d893e98b316a41ea4c458c02103a60ec1a327f125ee1ca839902de05c44bd8d4313c5305ea719259027e059a032c51f0a5616540324c13a08a45fc18791e497732ee45b24c0d94d20b845fd4bd794de0b846004b7396e62d9a5e0c747095a2efa4b6c96d17320b5c52b4bbf8c9611425a2cb4514552ee657d8d5b16d5173610e84c31d290d962e68365055520ee802883a927b255c49e82dd12852e862df85c10e8d2e5e0b79434968b2d4416d8b449723132c5b54aad955a0b7c5024b8d8a3e36d25c0c55128c92dce30889e705ce28aa5b8c66b1d4d2abe55782e505c628225a0c5590c8e19f255ac2e314b12aae74f815b155528465088ab4819b067c1158213024603349024b3f8b7e171499b4b09a7ee51bc5844b3985c60b8453849e794ae279c5a84b1d96e2106c5c04b098c6a0b32508ca1105c22b52557ca05155e0b9c55a4aed963a2e34854853f214d2a7633886730a7528d651a8a9d05ca0b8c5314a9d953a0b8460e4a8995122bb45bb4af3a7ee18d2576c2e118192bae17282e716a52a0e39c82cc94c346240868fa694872efc538443580820e820f4c435273607a251dc695068124663b28004921b243482a8273214d243613c826b21e9208e2988822916722cc48c890c93cf0b94601496d85c20b5451d491985ae0b54530490d94860b845d048cf808a0e8244ac0f301da0fc2448c041111f150c2b48b2e90d321a48298273213521fe3b0863290d309e4876485f8c060322424c543021a126a423c72f0e7e18ca28acf87036a3f4214ec041014603143c487912426204414e85150741210e0b88e5f289d0b4607882d0908305847fd483f8eca16a498941858d3e061241ed121061640021d5c3ab0ef520ee29490aa906f0ed400642a985521ba41b34823854a232a410c2ef280a51049fa481d904e4d5a40cd39d03d10fbe976932107dd205e13292c100e6209a40ac3612469203629085310cf91f7613d8dc48fa7152c13582b90c36211a3cfd31700c11e2e230887e8f0f058484747838a4617ba311c2e7083a188a3bcc29506b113f60bf869f246a0d04129834e8113017c138856d011213f4a0d477795c6535c56d4767802632941388d668e53038c80945078d32198a24fc50710be127a385c72306b51bfe14a83568dfb0c3c83f45798af24b0431946e78a3e14ac33e46ab85c20e22351c26d1e3d1a6e5848bb88d2f4b8433590388cc70d3c19f465b933226540184645921a242c0184639831208849e046058e7e2c6c19f45dd8442416a2e7c5ab0c5d16ce16e8bd88ac3382c10945578aae2d445cc82d91805155e7668e6b16cd0c2618494b48a53401495044f9a7aa031a274c543178113562a983e30bdd126e6dd80c687c714a429085b087970fe41f143738a5e149c2d843098a6a149c2f742d3847e0b4a175c3810ed2180c3a3429b8cc20c5a14cc37f02ee3794127c6950679092e3ab8171241e4232032d2eb0c5901866ed801305d60a64659827100ba093c44a8e0500c2396c0328dbf0b6e126c6b8854b007247d43dc921324160a6c177824a85d7093c44a8e051bb6019424d80611cb60df43a2873506fe0e0472a862d0c322e5c1778b9085330a646ed806509360df41c08e23050e2d04032824f112a38146ed849b06fe0e041778b3e849f0194030830880cb35c46ed82ad19ee01940848cb30532093c1c0837d1b9e390c0308e5b0b6a004c6db80c10f7218649058e551b620f2a032c0650533376c009826b1ae1093e6ed801306fe093c16a82471795093e1c0837d1b9e390c0308e5b055a33dc2da8ddb00ca0b7c6b880c18a96493c6db4065855a33dc1c0837d1b9e390c0308e5b1ae236dc01f8c8b0f7d01866ed8013055e36fc24d80611966017413882b319ee326c23a8d7080c3376c03082af00260acc67b8d711c1e00fc26a40619bb60abc24d8dbf002632441b98e5504e60acc67b8d711c1e00fc0f4824f0f721efc3de806500c2484c3c787dd053213a417482eb0182187410d81950b6513a60868e4889ab093c03483cb879638f2127cdbf0026126c135824e8937004c15c8dbe893308841128a0e87eb16dc2ee4155964230ec2678c34800300046c940e58472028c3b6400f846e1de2000c00f02aa151426a80011d36187c6f9400f87ea0f347294001801e0fd472987831d0e03942c68885111a1dbc3e091f5092e000466583c51cea221c1fc8e9a87eb0fd4665855109d23a5a1fac551008e0fd426a8d8487eb0f2c73a8551008e3a6c1fa80ff1be6126c74383f907423a5c404826904d620e47198db3084a01bc2ba86111ad649ac24c449b8f06003a1fac4f9001e13d41fa926d1d0d0fd674d83cb1cea003c0248551008e0fe41d08e97100e09a43b7878d1b6601bc04d400f9a1200fc24d8ccb1d36) (ReplayFast.packedGroup 6 0xe5c3668163041a1eb418383af1076236448889eb12f627a4110883f0eba50d44b3879d05aa4efa41dc01d005e058c481894f129225344a98157085e33223d6c3ab041a0074017805700220d0c0b186cd06360e4c1ca839911e625342eb883b1fbe21143d648f380ae00441d5801d0d2a08341a08169005e058c366848b18de23644f4875d1ac2244246cc39307321fde5118fdf121a09cc55e420d803a00bc02b80110686058c36692d5190a0e541cb832925fa20fc48f8959041a277c4f585bb0bae3a440ab827907f23f2a1d5c05700220d0c36386cd07562aec194802f003a058c67843ab805e0e4c00e839902c62b444a6420d98de0e541cc8d43123e27c40b881f580ae122c4f589fb02ae38bc1c4401193961fdc63780570d2a0dfc29b85250eca07d410683fb048a4bf430185a90d9e43fc00888d90e8d083610680570eca1a541bf85370a4a0eac3a385a90d9e18b446cc7010cf90eae96a860325fa236486b8395224a15b478f83932246015c35085a9225e09d41d541f580ae1d943fb8c6f06ea0e541cb83990f0a20fc2d492fd0c660fec39c81690406082c25d88691206252449f894d12a6088495d80eb03ea24a226dc4db00ad239e64082250eba249408b92db099627523fbc0570fee22de2d78c7a8fef1fdc48f83950732350c4f8817118de088402b88fb116e01f40c5848b0f3a27ec3fe875d27120e244b08c64916f0e5402b83930b5e0f523fbc0570d2a015c3fb85ab0a6e149431785eb0cf922061c9839507a9218626692d09037240c16a89048fef1d942d586ce8f8f015c1c9839518b11eb602b86a1072e09443e3920b103622143c6947b15091e562448056822f038c20d811727311bee35190d68def122c02b46758b5e0a2a26dc5ab18f50fee34a833e84931d3c98340578492015c4984249849226340178ca5003a06bc0af84db0446273c3aa83fb07260e541cb8399075e26e42708151099a40f4810848d08b6350c99e897889b70fec4e341f589da07d2200c6672509015e124898d06da015a1fdc48507f507d60a881f487f7015c9a783fb080226c449889b9005e0094015801d0c8a057c0a88cc88803015c3ca934f1262065c1fd89bf18e232f44e7802f004a00ac00e8395072e236c59a841112ca239c06d837b043219140b8921087f71bdc4dc405793a6015c4dc84c50f29015e3d685370a4a19d41fd89b9139e197c75184db00ae1fdc200874b09e20e541cc86fb116e23cc43e47f7872a47123d6c6d50f2b09241cb8399131a0ebc4e14057872a0e5c1cc879500ae26c23cac9b9139e1eb44dc83fb0a6e149433a839923ae1bde3ca89a887f70fec4dc46a7883e239a1fdc7950d4e000c29b85250cea273c1ca83970732274c4e1874b0cbe1b5437b842f137e350c02b897913620de434483fb16291bde00189cf072a0e5c1cc91c71d6a0fe44d88c8100ae272c4df8ca519ba2164a2146a78a6e149433a89cf07260e5c35387ad23551a9e124839707321bdc29b85250cea0e641cb87f7239e1a9c4e1842f19b51a9e29b85250cea0e5c3fb8399239e115426f86a68fef273c3d6c65f13a51e56124839707321bde1d7898c8d4f0e4c1cb83992352473422d91d089b70e5c8e544a7a8b61e548794249939e1eb43a586d70a6e149426d867506ee0e541cc8a77094e31844dc89c30cbe13b42628c911a8626fc34390f90492218442e87f70a1622ac45b8cdd11021a9c37b89cb0be216042e9862a894f129c4984a778f5a273c1ca83991372271c2468d4319aa29da648c9cf0f5a10e44bc4a77805e0094015801d14ee1912487c6d7045203ba253c1af0a6e149426d8675139e00bc1c9801d0732129c27287ad138626e40af900e8f5b136c4e944a789b6129c36b89d2894f1eb41ca83970732339448786810e6e1cfc25d84b3040a12f425384170f0233bc26d89cf13a626e44d889cb0e96197c2788c9124f133961cb83990e5a142c259490f89b60ddc4e78395072e0e6467293f9097612f439c84a7121e274c4dc89b10e96197c278928b0df60a54451933712ca17ec67388831a863352677c2b30c61129e0ca84db139e00bc012802b003a274c4dc88e70e96197c10c84a70c8933961ca83990406120c10384f519ca12f425587470be2339e26d89cf13a626e44df874b0cbe13bca1b4ce583f214443d6c4db199e1b4426d89cf138e26e410e80ef13a5136e3d6839909b624c43d68c63097a31c44e789b9138e1d5410e92e710de49dc9684cdb890a26fa3d6c9c319b64d3c3d68c6e99c31d5c95247ad939e1d5c0178025005600744dc89310f5a191266ec753072a0e64648888111e71a1c34488f3137d336e4e189c71332328c66cc4bf137131ee1c9839518f533563448978999f0e5c1cc84bb1c2a12ca665d03b08b64072664c395072e0e64817903307f2409a656c85f0c591e9e11487a6921f0e541cb8cac91a3243c4684cc58456035466f4cbf9f7e3f941868fea92d70a541768fe092bf0e5c1cc887d28d21b544af83af12d532f627784ed13d932ee3b48630921f32144874bc7978e21ba65ac4c11385188e2f98622996741bc4229122995b03cc20b46258eb60b743124ca7875e138a652c02f004a00ac00e8644994309dc1358f0e841308243a34c9d8d2a0cea40fc3f9086a207c6cf4475807e11d264dc0390a96)) (q (ReplayFast.packedGroup 6 0x269a3ebcb9b02810b660a082d505b2269a3d6c38925020b0a322c7ad099e19123d6c935098224da322c4c913e50d5636886d50dae50621a9c7510282231c472431f848208f41a18c9c863b28fc4d1822312110b4e05d87ac8283258c18e814121621f5c169841b107623e20a0c31f1036250c4b1831f28c21cfc9e8897512c6206c18e831f0482518439c823f047a0b2c10283670e7e4f444c3814105de43948448909069234f42d791790a8a001e2b4858f000e3b220a0c23d051252e403e8909028216bc4d5431f996e0c72169c2d3047a08fc92f89dc863b19144b182d313b220ec4fc85f309e2090411e823f2162518416588f50fae1cfc39c80db040a4f441b3897f131e268c1bc8241047a08fc173875b044a446c88290db06a60d5418e831f253d20ee11e823f24bd206e4b1823d047e497c4b182d3216220ec40d87d711f2106c4ee481b8482258ca308739047e08f4165820506ce1cfc9e890b104d2006c985927110360b9446f88dd05de3284844481b848223e44c889831036247241dc963216209a4322823d047e006c4fc88f505ca1f5c985927090370bbc0428f308faf19144b182d310361f5c47a481b8c8a258c169841f083a27623ebc41911d11ebe29c85270cf9188e112862285a703ec30682d28c8b258c120802d004600a411e823f003642c4a3093f724be0b2c39f85f10e72036c10293d106ce1ebc3eb81c1091626bc4c588e5139225dc4e08645139a13c41bb86db0336087c3a98d268faf08f40148b088f5f258c11e80291612258ca30823d047e0b2c0fe87310a22258c8589461047a4fdc11f82cb01b61cfc9e882050e7212f4120823f06ce26bc497898b11ca25dc278819504321ebc24289bc8f5f090411f836713160ddc4da8539005a11b40ba92c90f5e12ec43288bb13811f1e7ff907d0616447a3d6c5d329691e5693b87fb07051c2e2f586f79c6252d235fc5a925191a9e05d94b487331c2c19241ad835a0e6234dcaf318b91a4e17c83668b9f1834a374537989e30b420c8c5281d34234074944e8a671ad435f874683bb0774058936c8a3b145c28e452d88c611748cf45258ad21514137858e89b715442a1907a896b456c7fb8493862241da217c6010eca1b343194427807636a21d5c5a90c023d1a1ccc241047e1bac1b343979166289a1cac4bb096a1b84273439396ea2bf45a98d5b16f508365448aeb156a28ba0b2c9e716722dca02bcaaf142100be2a985ee804b088469f84fe803b15341d1401180ae00bc00e8795004a12f42458163194a00444f789e302ca055c1cb4011994a007402b8025005e058c245839907260e540b8820d13d2055c1cb83ab0d361b341ea807d18de269400843ab8022015c29b85250d8e1b0c33e8713202e185c80c439780ae0e4c1cc903320221b1c665420d994a1e5401284bd00220594106930d1c41083600e8795004a00bc0b184bd07260e540b29435275a015c36186cd28b105960088395072e106420f88d1041a05944758b3513a908364eb8c8511dd05960088759044605c40ab94f2804b1e540128399072e12cc39693f903f214446318c1d072a109c1d780110a6e00bc292801d02ca19f410683ab0832275449988b913c10eae29b85250cfa0074017816513d2280445c8938841b14dc292867d003a00bc0b2802b860e3a42012c0570a6e00bc29285330a5a0074012848b02c6083401589ef13c6124c4f684bf02ae40d2106c0110d4e271a015c01d005e015c0b1848b07260e5401589e91222279466c820d232e01f45de402b802200ac21789f5122e1d64193402b87260e648d691d308c640ca012c39500ae00bc1c9801d0732058c4dc802507aa1b0c366869a804b0e541cb8b3500ae122c03e8011005e0094015801d138e19144d8841904190c9e0b88cc6841b00443ac938914f6055c4bd41f58eca43fa008c3270f2a0044106898513e2247c0ba81f518dd0836193820d00ae122c1d58c6f09b6015c2d78393072a4b6c25e83d500fa239c46a88ea87570074017816300ae0e4c1cc891b13d2288c0ab86c71fdd0c9e02b820d064e4bcc637820d064e136c02b848b11ee3d3c2e787390bd6333c4e98cb519450c9e02b848b13d627ec48f832718de23ec00889850f2a27c40ba89710eba236c6328cc6864f015c45b820d8022015c106894707560c9c349898511f61e54642848b13e2247c4fd81750446062c3ce887113321d7474185088d27015c3ca85a90dee1a4c63780570eca18cc2f880250a5a099497c8c8b05aa206c4ae896f12d205bca1a84eb0eba1a3490d879912be25ca349c0570b520094296826525aa2aea193c947041a00443d68c6f0f2a0094296826500ae0e54349878525f2122c3e3898112de091c19347c784520e243fe879d0fd21f1c4be9351120d1f1e29b85250a6614b49d58493278a2412349c0570b520e4c1ca92d507a90c9e02b83950732276c93d87d70f3a1fa419389ef0d26120c48d81690442062a3d6c011130a083402b8795091627c448f89fb02ea50d43ce87fd0f590eae07f92d507551eb643b899887571f1c1d5805709161e544a389f113f6247c0ba919b13310eae02b801107260e5462c8984841b01f43e389ca8023004402b820d00fa1b34440420d80ae0044363805700220d0c00e83ab25aa122c6428c6f072a0e646a18537005e) (q (ReplayFast.packedGroup 6 0x311c2648b268813102459684c11649102626184cf18950eae27a83ab07b70f6c2668a5c87b72c9425f8b2087b34c7c44643ab89e62c9c2798e5918690c7e348868f0e7e24a4a2f431d81e64d5420a4297981e243400286310b3224a20d6c7612779045626b945480c72bdc188900c805b01249e340238aaa1b14031400f801e0454011834f0359003e00783ab00590456016800f052e04520d6c141048208f40d6831f0572414c877830d21c5045618e8349022a00b218ec00f005a1804120823d030a16b41b9862f051a1d2439787610ed2174c03e8b3d063a05a4105841507520f644d58d6112410f661ec899d108624221eccd6109a6248a1b9c60126f10d56188900286a7125c3dc87bb0297482c3b988350636052a19dc17107b10c7e120823f221a418c1869114861306141a442d3a236456c186907685833dec7c7830d1f3900b601187d7048200b400d82c120fe41b418788f685830b040b1883c85830c3418881631fd906b61208159a26641bc18691168047008c0ac87d68047003c1608601035a008c00782978c023d3a0d6c2c1001e06b447586010b52008a0d6c00f05820a5c46b89430cae0b4c4ad875123161fec45183090ba61be436a86d712a206b44a0430982821a9c46342d38e2a1c3491142c1852e0b0418480bb132a0d4c4e842c18e2a0dbc37b42978a72149c14b848b0cf50a5e0078297058218047a7802285832724472841f13890a5e120823d02b20a5c47583730d8a1acc19d82c11306237420f897e8583050411e93dc852f255c46b841f12a90566007860100461d9420440238a72149c95484290ced003e00788e500460562014cef9281e3c72011c9af0a6a00a41f88539048200b401185270a5e006c2458485136a058c4e6867b077e199c2eb83f9048240c48bb830b216d05664d7841b138904562d694b8801f003c01488e5005a008c00d81150cb5052ea3f858e822f40047f6830d1f8104560a082df01c217d48c982d30229003e14b81170582052c4e28159063e089c275814101c20dec466899b130e17ec0d6836b133e26b40cb84c30fc61d3c1aa800f12290c7e0a082db2662133c261898b035a0dac4fb4159828224ac47481ad127624b432282db2661003e378944d10da127c2e685b510fa19a4007414b8582045c14b88d311ea0c7c46f400f8cba1f141ed8159029615ac007431f835a23c42618c9f11c10b061a8811706e2045c38589c8837f1bbc1b841178f4e272414b811711ea28644704117822e06fc50c836f13fd06fe1b789ac822f05040708241047a1ebc4e284eb044e1d3c160899b06aa25d42fd831f030a250c4ce8509022e21b4510823d107609d42d481bf13550b063a781af02820e2499888c710021fe4260879710661f5443189af006a05049cf82c1015248aca4a47af82821ebc4d189d90ea213c42fd918b10021fe43cb87d510c60b5c03e8955117e0da44c748bf847a51a434489fd0b560a323d7ca1913291e9e14b81410f4e0b6c4ca431f82820dec120823d030a0c7c4ce89ab0d0e4afc61047a78282090411e88f511c20b541b4836f11ae237c47f86d70f5e23740c2831f11da23f433087a68f5f050417788bf10090a5e4e487af0052006c14b85eb01b252d214bc7af0a72149c33e8241052e3a423d7c36f0f5e27241208eb3279918f62ac863c92cb155433e49638b4a166c29d4961833e078a077c22701dd127e0cb821d093d257e20e8d7492bb09e42a2803900be0444649923c92b3155432386c50cf5254e2688c50858b17ec1624919a4b60eba454c73f0e621b3a426c15702e238bc1c1459380a651da2c8cd1904a1144e2c985130b2111ae356846b109a22a2008c0111231033600880cc929f004454e494d80222fd2032c01100c9252600893fa9047004441143e780220f9a206c0110819032e00880ca835700440d54005802200124a3c01116f1067e008819e927f00447a8493d80223d7a49cc01123b924de00891f8926b00449bf493380224c12498c01123e124a600892f4835300440d44925802252f2219c01108651a9600886a4923f004453f491d8022511a48dc01114f9245e00892b4922300449b9490d80224baa483c0112441232e00888ca920b004494b4903802249d247dc011240905f6008817c811b00440464031802200c229dc0110a750e663fe87f90fd21fbc1cc43ef8c6a0fbc74592de91f305c46f748f385920ad2477c02d003623bc47988f782c63f02479c8eb048223cc137911d061a459a479c8eb047a090486a830d21c123be0a388eb0482239c2dd826f0dfb1bf483648eb847a21a41348d4091d30dac1b7892a91cf090411e87c520ba0c2c87347c5848208f418887c491b7090411e8daf1f791afe3b286be91b3088472542098e7218ca103c2070411129e3a884a691ab090411e8a3a90c3087443046258bea189240fc549103d0b6616c893c8d4709ac35143e984520fa2468c0471a590b5e16b926e90cb1d5ca5b478b8a722192349c1a50d251d9e0238c968b7316e43b344e98a9a1e2a24cc55109d11126114849885d713cc17541a7834e1122001c0031bd122ee0018d869173004415b8141260122de550800c9167085c56c488184422f92304c609182921de11c8a9490cb1a6453c483b9dce2b0240dc21b283d01d699080748faf05043eb82db05be) (ReplayFast.packedGroup 6 0x15e442382090c6604843c086cf0c02023c04a8b4110d2208427384b709e62af2410c5e90cfa14e447092f1045623042798b4f16962df44108b7e89e713cc6518b5095832b0458947ada2ce41fc87087ad22852b0657d82d516092af65c28ab316ea2d546c68afe956b31445938d8d186917262e4801f289528861a28a21155f0acc9ae4aa1941a328a510ca2102412a762658c06944302641a24999a37626648d987d6941b13ec0aa84cb099a2cb24adc2772191254656d8c2f258a2c7a460c8c1144124fe49f866880cb52e43b0895b28a201944a886df129d1a461228013047a1d942bc862f0412211c50686910d9e19249884a958b5218ba4f2c37f0ec2279431846fd828e1bf2544d259078e350a542c22109a529fe2c686fba7361d9a351c6a320de3bf4138905285ff0bfc12083668d471bec35182771e2129f61b1830293ab275478b826b1e0929ee321948294f3111c1ea4a7782e24e0252ed38d070d126e020849a948f152475c85d884c309141308a3f80261a42426c221109928ee4e38c77089928e605a80308173080c05c88fa944f13cc5b24a2586fe23ec0188213027e0d02510c031276e069a1cec1ab0739252e01393b691df23bc4a54a1d8622459a508c16f259d28363b28847002215643674909986a4b6c5fd46f18de224221edc3db188e30d42638b2694072d9457d84cd16bd0efe07983be940301147b149c19382301a4ffd2c9097527f60b888d893f72dac5a88b6915622d843a5900693f3180c58d49f79f2244bc89188691122435a4facbb916a127ce8389143061a44624f8c37d042527be186911a93db2314790442b885610d23d6c0470ad21eb20d8c4350ace06c23d6c26f11fd17ee07585fb0f5927ae2de80a907f238b408349e980ba09b4639442586fe14ec4bb864d26210f7e1fc8d9f07be10924f3cb8514322d6a4f2c5e10bce240c4dc49e3829e18e21e5c5bd079527862a1853f2281277e5658c05289e2ff24eec0451f81276e19e89db0e5e1cfc8ff49db92ee0cf24ecd1b1269240724ebd4172405273e4e7828885ff14ec17f891c93ab09dc138905893a71bdc93549d1811e4daa374c7530d5d1b962a68551148e434a33bc3670dca1ba220bc5550c8619da058c0b1082d273e2ba870a93970b24144457b8af61b3c34a8266938f1bac6ac46ed8cd21e5c37649c58ec218b20c0c01f0301270e32592c893832b2c4d08c0484131cb410449bf96ba3a424dec73706c60d02388c7070e2126e64bb8668936301cc132492d803e24b24d7cab1135b053c57d49aba13e42041878fc493530f542448b3a934f1d7c37c49a38c060adc0a083810eca24dc334499f8d2209924cec30b062244424cdc4630fad26663eb8467237505160a2803093231704372853a925b0054496498f88362fe24c6c22316e1262e5398a0b14ae0674525498799e216ec70b85d6930b088c5044983929e22a2374c6e90a75260622e84671f7525fe09e92c892fb3dac7bc845b1ee11c46388866892f707644bcc50d046125de34e86990a751b062e586688d6f1adc36086688303009c0c041eb821a04440f549759d3e2aac56e49738e0a1c3c3344971928e0d224b7c6bb0d9619a24b4c27d11fd259e0b7918092b71cd43a2862c92af24dc367495587aa11ec24649519152517a4a3c3d5091201d24a1c2450026193419b87970a7525063cb90fc927711fc1cac39509c124b6010894692571d7444049238e6e1cb436749219f7e41ac1879060922b289453949098302084a483c56711fd241649b868e8e131c2432148ff8a862cba47ec543296610d247bc32929411e2609b80308dfb1e2437e48f591ea055c0ad8a0291eb28340a78a1c91e3240c38d48ed8a620c0a474c83d067d23960d584b691c307fc1078122907b1cbc39f86308f130c4441e44b1a25a06d47c840e585ea03943c442078962081a46fc0cb09712376334871b06fa0dc246bc2771089234e0bb8144919b1d942d590fe80b7016c69048c7a3720f3c7ac47af8f5e09dc13c8f60917f154470c48a380ee01cc10948638286194c6a444f7807613da421c541241120ee013816283d315a40f4415d809605723ebc7d710764104230901e9077115422b90248faf28e482340fb81f64a4a3e2c21b1b011ebe83f916704f63caa3d3c2c90b91000600093c6805b00040164533800214ca0aec00102b91e5e0008ba08f2b00045e0474780022efa066c0010199158600085608e67000490a429980020a6228dc0010a3502b600080ac8c97000432546438002190a385c00121051be600092fa8def0004399464d8002193209ec00102791bc600092b68dbf000436f46a78002241a348c00125991a3e00089048cf700049164135800204d2334c0010e8d084e00082128103086c04092f68cbb086c3ca881a818700dc08580c28cb701bc14293528c8b30b4539841b189d173620f8b6e8adb15b43db45998f761dcc73e43ab8a4616c2000c3ab299e00022b5c283295914d65038157147914be025823a8a4f09dc64d450986520d2a182c31b060913de08584f68677088419d44eb8d9a0d3a1d5c3ab06de13aa260ca75098229b227acbff0982301a279cb6b09822d8a275c4f309ea13262618c4718a2131461a44c38986132c25f8c4a898730ec2608c32893f4ab4570442985020b42204c40918a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32dc5ba4a7da2663fbc233912294b7448c7f7845d22550b663d682d8947f30d4534841f186d28ce62682e3180128b665194109443302448e49fb839605924fcca5925b62a1a4afc0a527b117365168b1d145a257c2e649f79f2600f47f849e580823dea4cdcb671456107c5b2496d96522c7c20c8b2692c346fc23291b892a34c84223458798722d7c2c38c36859f51b4037946b01e20b3a12ec25d0a751e0e298878292930064969492d8c7621da492c4470afa01d248ecbfb186a30c447c8adc92373ff483d830b22391f4609387d1292923a6185911691cf0a1c27543f58a960fd246dc757198521260208848919751844a448238a42208a434c7ad1235207e3d688ca902b194453e41158ec604523aac75525cd1ec620e932e8dc7239c46d41a78dc6069a3d6d0b1001d1e1604b80910132003c01847818bce1784008800f0a751dc61228a3e8d4f085c3d8449b8a86126a348c38f17890a76086829c8cf73fbc8378311226517f68a892c31816442a2bfca57131e3002261c77116c9075e1708a1883973abc15984c2805b075c0e5802c8ae717a4008800f125224342bf44c380223abc2fe85e90bc616a410489a30c0a15cc363848b079e1d94319856f0c0251bc4fc85eb0c221eb4348867b09862832348cc510cd630d2261c67b097a4d34261467b92124b6c3358c068bfb0d3c2b9c3cf07a615cc2fe86910022184430289f68bfb15cc00883c91d5e17f4302865b855e0f2a302c96d168917f600883c907a63abc2f5856f0ba64edc9498601077208140fe91a10136012c2fe45738022180c496809b00960f4c75785e3041217a44d1884705d617ac2e98573264608140fe85fd923a258425e81e2879741bc7c89123224a44a4880912701460f2a2b9c2af1d5d15be00b928e89bb16dc523431d986a308c20d8a6885ff3e448949123224a44c440f9126842341cc83a904f20ee27ac82f41ad9fe241c4185911880f7450c83883111fe10046008945700f613742f5848b090a4d74519822f243606b42b78f1b04220d3c351823b95622d445b48b6110ca2bea108c07b07a6486a03dc011045e12144e8807b234218bc3008b3b04222f0c090421180f618bc1598011146608bc03d91a10bfe026478d807d090a122c1088a2110d227ea108c01100f646849788a330132122c1a7860480f7004411785970b420f4c092812127860354069937719763ec42fe82ad05fe0dc2008c07b04221a540088aaf04760c7441f857302424c3c1a08447178515ce11d831d056601ec10886950eca0044557863325e227e41a0431d8c5e08ee2d4821184220acc557807b107a004411d930f1ead0bee60384cf16250bc619e92a711f508ee10882b31d5d08469c18011155e01ec97888471ead01e615a889b0555004603c8011152904c622c899b236d01e61088aaf0f0a01ec30080110c5e20f411d82f1088e04c403c8573124a196a178c33f03f60c7211dc3290656198a108c07b0022196c3c0867b15fa033c12080d311f6035405d8aaf06fe08ec2d08fb1107a0cfc1228211264a0bec48686a70c621d2417845fb9e7609dc84b42f193ea0f342738af305e22544a1985fb16264b1460345fb900a1ff4400879d0f5630645828ac10bf50bc650b8c0105e22eba108c78100f62abc57e865b019e090406988fb002220f419f9259078e20542d0867b27863ec42cb80d501760dfc156837126661d844f286a728de192425d871b097a16044748a5b19462f8c6028b1304222ffa52dcbaf162a296a474cb5119462e0c57f8ab310ca2df233dc0cf0482034c47d837f0cf623a2492c5a112492bf6008862e803f007c13149318c6a0ad232dc78100222abc03d92f1024220f4317833f13f2196c0d6932526b20dc23c0caaf069d00461598010884b189c3148575084919ee120811b023201bc3c08212802317a403d82410bc625dc33d8afd126215e4324801095fb17a412085e312ee0dfc31386290c9a4bc44948575067d24c609082af266619ec2f4807b0482178c4bb85eb155e4bc419f93570a5624c2542d09717024622498c5d312622582178c3850ff21f5416a927b1fde0bc45984961950a28344a24931812a023c120822b06d234344b084bd123b2514542467b8bd201ec12085e312ee0dfc57e891d1262194433d4b1585aa300248ec07b15fa17a42f582410022048417d82fd012a0dc448e92ba95fb01ec19583290bd209042f18977155e198a57bc6531ba64962557caaf26bd296e6008b2717da296c6274a8595c630046288a85189d27065fb92bc928b328c4e04935a54e24d23c0c13f122113ce1778195073101ee03d85ad00f6288492640658b5617ac032407b95ee1e0427993af079a4b0406980cf01aa17ac3b092231442165c7ec83d3078e06b47d8930f0bfa51bc03d86a3128a14ec01881a709c2280c5794af782420f4c3c0d21b09e713cc8ef878095e7463484c912d11ae3cfa279c78109e62b6606a89f489e713cc9608a2115b12bae09f821295b30f4c3514abd8026375c1388cb08f031e0409048c1980a19846034131854a4cca072c13101c920865b28cb716a11e061e984f3979a13cc09045798eca1b3a279ca2109e64c94a35886909e60da44fa44f38c5e0acc090837109e628849ac946b10d22dac5a48b4d08722da2279c62f05661d945108489107e) (ReplayFast.packedGroup 6 0x4f414c8200827b0254024806f0136046c08c946d047a244406a807d0d8e04f4100c2ad059d04f609e813500220cbc10084e1116e04c4510402d879e00b219cc37f0276501a0aec46d07fd00b6016833902ba05ce04a8011055a05cc2ab415d812a00b408c811b00220ce41a58dd7225e03540ae8588805b27ec19c834b2246072c89780950092375c2b780d9000200b47f7912d08c6161a19cc5c3012a101c04782ad012a033c08c811b00220dfc024834f05b2244447d813b06720cf439f869d1039170e203809506fe046c08c80d502ba0354008834f225e16267f7912322520ab41599101226216dc30b8aab148d11ce54f8c89083631aa203c0950092026c037800f0ade23ec4a4834f0a0e0ce418383691af50bd60ed815c85ab307c17a8abf05aa2b521fec17d0792120a09dc13b15d50fb630b9130800301240e181cf00010f2e15682ca876704d40b1413193321f5c232813085eb0b8c55440a1969e0ad204fc09f01410b967e590b7061e421a16fc63b07f906ce2e383ec83133fc422a8ff882e70b3c62e413f9fe621348a54107991e192409f813b13e20c0a082c5c707e502561e7809481431104556814f142a0b7c57c409f91ea0b944ba409587a604141e48095020e0f5c0e588f9069e0d14350837f0d961b1c0b980ff0796428485e8d831f0222ec85684990082159c1d08807102220243b787910ee6031406382f528f6162400580a1013e06bc8338d470c3a185444383b30312285c4cf81b326961b44239934087970f2404a83cb235e469c7d7854504f2159c40c43cb908a351c13c8ea106520c348bc4173891205cc1e5436d908a44e2082c0952252239c04a9129069e0d1489c80950d8e456c8ab90770d420f2420391451012159c3b992b91a8e0ca44f74095879e0f4c0e5809507920db408241b19a7218fc4b04105839602540d8807d020a122c48e4105820e24c40d881070b86041408385c3012a06c40e5807d16ba22543bb94110a6e4aec17187570cb502560d8863d012a0f241fb9429001a2c6c4f1463d836203fc04a81072246136c4f283a110221e4431a8ac11f2106c604a83c915fa0fdc0e586c128522abc35081b112920f241fb873b13c64d5c295863d0cf52abe4a491231f2244bc89280410a860e84403876f0f1a435c9719357155e14ac954867a95fb072c0b28095129215bc0838173276e2aba082c89502092b0617a9100955f19ec59c88e893c7448c837912521ae257e557840691d341bc4748fee8d830f24a1483968b8f171c36049098b6e417a2e5c95f15811286250908e85ff2dd45bb841f145d0bf617e8340812b02541e481cb05fe0db6a14855685ff02541a7848b09120db40e5807d05fd0db64fd8094831304142e58894819b053c0c44095869e122c1e78107069e0d141bf85cb06da4bc446a8095011e072c06686c706fe172c97888d500fa24222e5c5c70b9625ba066c161112a0332484c37f112a0334484908f17f62b7461b8b210eb6278a484c4bd09c22424250c4a114450db61a781cb12920db24fbc9f7008a01047b24a5ba0ae21148784a1da362211485f495fa50629c420d8c2a909b0c44839436d879e0db2108c2110bfb211403d436d89121b1c39d836c820f0f4c1e781070396213403e81650aae03c4082935911f235041a7848902c217f2426c1070792072c03e81650aae2cd40788105109a247624482fe91f346248cc909704f22112426c1650aae2bf459a93590a6e50445ae8bbb05c6196e1d88b288bfb0d1474883291e0e17f2292c5250a8a3b222fecafd16ca2d4447c8b608797083402b81571d22332c227903285ff2d74a0882e30eee155c5108c4d26b2492c594410787a6041c0e5807d079e0f2417f834f0912122c36383cb039601f40a381730e762cd409c8a21162a50443bb86390eba0fe63ad8c4c879712d41b68b35144250443bb8d6325b6213461f436d947e288c091c44f022d041e1e785fd020e196c1fc83c925e22384047873b02c2009c09b822b06da048c078891d1cc20f2a48ec22b0d760d141a08d8f12e51bf650e907a8bfb041c07f865b16c60d141fc804b25e2235435d88e10396023c39d8161026e03341a080f116b50fe6083865b01fe2d8c36383c9068a2c2c03d89e50742045c4af88070652204c15785fc820f196c083871502e612d424581cb147e1c6484743e1901a2f9a083c65b02e60f24245848912921a8437e9123225244bc7c89127224a0f2c5b189e509b60e84052856707f2201c404876f10261dcc08383e10b12435c247841f1e3211342078a5b18b51bf632d8173091612244a481cb00fa1b2c36383450dfa17bc29192c9144628fc48e4b63a24641bc7c8912713ca02949eb84068cb70d3c1e4865a96b72e349ab499f80de3c6437c899e969f0a841b8495f9fe23d947fa84db12bd1a9e0cb86a69697226c1834b459fee0c448ad4b399136538a2fec5fd0622084250eca1d1ff92cc65058ae5083e2b8a37ec37f0d2a1e5a08bc6fd022d2bce0238af28c7f34e431f846323c52cbe3af895693730dfc4dc425d854a097258ec213058e0fea58ad13922b6116c8a941b1a2623e448919129225e44942a486170361279602389e495fb2b9456582e3156128060208a0095e700fc0218f6a958329bc614841d18992abe922878c875714ac1d54a9596a6)) (q (ReplayFast.packedGroup 6 0x61c27f8d2b021e299224dc69705a6459c795914309363e7231ac22f19bd0ede89d914308ae44f217fc0c305fe0e8e245834e86a718d493142ff81861d8c2f285ed0e2a1c141b7828d047a122c67d816123ee094c48e89b882e7402422c901a81af00ec0228ee081870abc06140d1851a0d0ca50403181a2035c018411f8652334a061c2b3018503de5d782dd1899030e090811f01860bfc07b828d048a004c2e983d5124228f452088f729423a441a18331140e0324246898d12e60ed40b940f7841a0e5c99083d507460d4c16582cd08f603dc59d43a387aa4c84944857d260647f44a384fc85ff030c2e98161038a07441b783a3051a24944908a41140e0bfc1db898d02e5249651e892184a6095c4b843a3869e0e5c492851f128d0bfe5208a07196e263449340c3933a12d406184bd05fe09a4146811700f6218c51189f912c22e040858ef885ff045c1ea82ff144611ec22740c3896a47ac585908f1242045c03d83d5074620443c882ff04d225845c0905f1df2030c7e042ff85fe4a2455d499d82c207140e8836f133a09a44cf894a912352841ea43b7851a091400983d5076e22424cfc28d048a004c5c685cb26420f54448c8ff112126760b0836906de26744cf82d2924b0f542448924933f172c4cd932114f22aea4cec7831a192666422913493031a5c4bed07f108a450a492c925103e14ac03a496586860c26184848c92c33dec5c08f9292970db483b4949869e24c6129828c924f03f45324921917623aa48ec0c9022d0bf663682fc91ff0a341a1870a91f3390483b915704f63c8a477cb8120ed23ae83c8845227922ee83c916104f63c9244ac0b3276d1fde41d816311f604dc1a042fd903e0b2c10582fd11711f4e2a687d283a7112c964894b1c8d071e0e981c704250d4e3fb83529077005c41d43539fbe1b0456881d90ad21f5c1a94891876a123224dc10b0935221e8d791d508b6476a37bc6f72565213660084bf17fd207647d83408faf12642a78545237d1f4e05184f68c47304463c8c5f0c462a323a7c7d30e9e1f5a40cc0211ad5205e32592ca89a32bec2688b6a8faf428c85547d3a19a43048524795986a30dc5fd83e914d11e065ba8a1916a51d3e2308455218d1876225936f0c3918fe90b82508bb318fc2ec46c19c1246d481f845b20451af65b28b9116bd19364be89811c263eca28ecca314dd146e8c4845b232910ae0848f528563162451541cd8cce06ea0a9c1370a35017602e851d039a01740088611161a0a44158925f0c0a054a20bcb5116d22ac42428b610bba2d7a0e6c62f00bb16b42d4805d039a1da427d80110c22165c35e85890d82105c215864d0c091b062c48abd1455105e31386430f02105a35ec2b3039910ae891912922663e442a6842a839b16a4144805d0ed249443518011090a18140e68b5e8cb711f43ca456f921a18c202ec65b00ba0acc28e405d8cb615bc148805d0eca43fc35ac0110c0915be32d856e8d671d4452e468f8e9e2f1c124465b8b520172326c2af24bd149e2da8526816302ac058405d80ba193428e456f961a18440a9451d852214720a9d12321ae44bc83784db0ad229fa02ec1530022003c31386290b5a165c2b7925f0c9a24a4302805c8c9b0acc0a9456f855e054e0a9862e87b30f6473e44dd945232dc51841538b0200442d684dd0b12295c5058a730892054c52686871496354c53544dd855a1a8c92f80110c2228ac26e8b6916a2181433390ce89bb13742b79093231e43a488987d3231115be2b78af487e702cc1f9463fa4660e8228ecb0d0022184428e863f145502e610580b88c7f193431f810b1e722244788463f9db23e9c01d863f1f1519367a0810b1f5518fe2b48fab11fe3e9a28ecaa32332462487588911f5103961d0851d11fd01768918dd71e3e435c8948f9122020e2c325864d00760174958912b01ca445a31ec0ad01b118ee7a183111dd11876325844a89bb44c489184dd220118568b59093061a46422e1c9c709c515be422856f148d03e620a80f926a516269588a13225115be2db90628a731bdc29d44738aea205a203c5430a9246921ffc5550b6104d609a91ec87db088499d434b8d7a1acc347864312c90bd6219840e85b34cec1c38bbb190d0b3e65f899d12410a6655a8ae2840318ac946946e83b32b3455b41cd96a22ac45b085dd16d1072e52b841d17f106ae3cb802e82e711cc0b98a9b083a31a20b9c419083e2a0208dc3670d2628e208ccc3115ba27f45fd409b8d0e2b7a04ad0b908b642fa047c15b02ae2a9a038c79d0f8901bea13935a80db07640e6821280d70fb4897400187a60002016c1ab097500060008095002201ac16c808f00de2444067802d0232046c024806d053205ca036c6bb144a0d12035c3cf00020254035806d1bae046408d82f480db01ac0168001012a046408d806f009202ec0678b950cf61ad449a88e90276323a035c0950002046408d834506fe0bd401683450d2a0dfc000848b012a046408d808f00de012406a80cf144a09040c2806b11d6249a035c53911de25fc5114001839600b424580950092026c0358071129201b40af800107021d141cb84150b96379a036c3cf012a012404d8d7b012a012404d806b00da02ec5ca813d83aa0724109406f805a0254024806f0136122c08c811b047a24441e784890792) (ReplayFast.packedGroup 6 0x2f9c3c18099000209a40be848b0686140c475897d0f2a118404a417d805e000400380b3019205742df8be7005e00040a1c2691301001e059860d056e05e40ae8c950a7a16fc5f387830e7200bc04c800104d20a040a186a1091612242e581d30f2a296c3a78007110d050e01780b302f2000414083470e621cfc0a1851103fa0abc1654143805e009c000809705020264007848d07fa050c184417982ba02cc2df8be70f061d1439c802f013205f424584890002139c26f8e1505020d0c0bc89890a060634205835309421e520c6c4bb13fe04e409141798b7e2f9c3c18739013218341b4834702f2172c18184bb02723a420bec15d016616fc5f38783005e026400780010502024404b818d073a07644c4840b00020a040ec80c9012e1d1404c807d12f605f410941e3a0e62e0489a417d92f6102c00794e102fa12143a18a23023105f624684df07d605f20ecd3f702f10636159802f000209a40ae80b30b7e2f9c0c680c9130106360178001050209a425e815d016616fc5f3873f013206342e993f7068e078c24282af29c20b2c1058349167a113c0ec8add0c4630e46ec8bfa83c7123426f8445190507660ec81e3108a27620f1ca230c9a07647ef81e90d81067e025873b28ee04dc32a40b3805e02640ae80b30d42122c363800104d20a041a1819f055e0b34281860f12de205408b419f816600bc0008343012e0a0413486c70912122c0ae8783013201f4a3b82af29c20b342818095023221143a740b382ba1e0ca0e852f005e000414082af059a0acc04b80910132003c0c680b3033e0da40d7834906fe1e0ca0e82f9090a08b40f1850b09b2112c1b0832d0dd90d867488361147a045a1b0ca230c9a076436088490a510be61a4896506c21232059c37106920dfc0008281059a09a404c86fb090a18246d6832d06560be41b18785129a19a4059850f042518261b889c7124a112c27286088df70dfc4b2876b065a0d8c334452f805e05743c186fb246e14ba37dc0010502025c04c800f069253840b083090fee074439785108d1b44fc5c0907a8cff0554273843c8a07290451e8a0700aa28443d4447791de44e21a9c1610e7604cc0e34347812e1e1417ec2a3117105e61a985ce82eb44fc422907a82bb0574017809909161b1c0008343091205e4017807d0e320dbc0b08a1702ea1e1c3ca4175940e1ea45478a3d0d1a05d49a881310f3210b4429847682f317b40c6815d005e02642f2800f126e122c363800104d20d0c0bc860d0b961c641b5836f02c226720bcc6a112e60e0410780610c1e10545208a070f5228f429a85cb0a061184752415d868e05740178001090a4d3c03e817901921c5438c8787023105e60008097050217b415782fd19f505761a3818d005e000404c800f0bda05e4064815d0b9610cc0008281128105e600082810132003c2f68917091a025c493817905461e120aec001050209a489c90db228a41dc3b387b902ba12321a3c02f0132003c1a343e7801e52ac1f3460f802601846fa8d671bfa1bec4214099813200021a3c5e50bda1c1438789b9069106361e4802e81fb1d8ca2a40f781ee3002061c34f06920a341988253019225ca04ac07b0cfe27ca044ca450cc2015607e8bb2805f4ddc00780c30d9a01541a385530b0200bc3c1948b192a13542e085c504d20a0c1668485078e0bdc17a89ef035e08b40e0844b05660224288860f0d2e1d244be8a45147a14d40c680950222092a044c6cd005e33ec1bf831b0f0612142e085532916070422582f7078e13541418c950b8a0b34134850b03be06ac196821123d628f448e810f19e202247ef49ef8d9a00bc17b83c709aa0a0c2a98c950b8a0b3413485c129161e0c4a6c161090a33ec1b8869325920ebc2728131147a084202ac347269e030c02a84ea920741fc870826d1e551c4e0fe851080ab0acc09080c30b3a003c4a685af05060d1c3b185e50aa60d244bb80550e2619241a081fb0a21015600787630bca154c2ce8903137216bc134816100aa0abc38c82fd019212143c384b512c229a408581188497295c539824b14d5278e088810d1db5267e138826b1e0102564cf88450129267e7a290a11f5e46c42a781091b4d25062468f0d069118260988a3c868f030c1e383470d9a1dac2a9848d069e0a0c2ce834906120dfc34f89411a850d1e159812106de182406186cd0aa64acc92a83470ae20dfc4b9460981860a0c00785e50aa616bc2ce890305660abc38a870f133e18244dc460f95b6282c565932d15c918260b0805505fa03243078609022d267e06185af06912676748843d28120f6a304c609091925c655d8329128d1ebe3d790d11d263c2a385c70b051925464cd85cb12a22aea4a3cd5d022d249e40f81791171248681a82ff11e922e645c82ca8d2340dc80e8fe91fba3fdc81685690a860ae434844c5950e2a6c2628a92893709f413c8f0485ff45547da81091e99030e17f83e101850efe772830b1e39030e17f80c3171a0efc061849b051a0e8a24dc49b0746030a48ecad10212193224dc2ff0566030c48e892109160f5447b8925035e126a492c161022d248648e82ff0186122c24283d50752043a48ec0c304a633ea453c2e717f511e61bf8344877f08bc4e883d5090a0efc092410f940e28f45228a8f0a6a1a1c0b8847910b6214c3d088a71dee))) (q (q (ReplayFast.packedGroup 6 0x15e424483730686007430792f31e9e001403a850f00fa0f2410881b30942046200ec06d021a003c2bc83430eca0dcc24585af0bc617a4244826905660abc9798f4f000a0a5c03a87450bfe143c31b80970792043c00e82db141629d45378a6928624b3a00ec2090c223a4487e83b9026252fc00e410f897a25ec2738e1509be0da40ae81a706023a442bf82db0a390436087810d05ed067e8499063053a3df2087c06d021e19e4086802a82f3170c1b8410d80da043433c810f882609a426040758a3601d41ea410d80da043408782810b5a211c1e48485128215ca087c06d021a19e415982af0b5a17a404b931905020824423861104d20f2424685732342067c300885f04223a2c250868d12c2078c2b388fd00f50436087806d0b5a19e4007848508f62ccc1e0828d0cf2184413482b30ba6003c1a491f704b6350c494844309be0bac1b4810d03d605e2086d1eb0cf2043425383030cda261a175c299142e0434285410f80da19e42f185e9055e003c24685ad051a082442391a105d61804287930306520f5435293190b7e005c00c837107e2070422640959e0a3d741868f32803b0254348810f098a28743bf858d1116203c00e831121410c0e086830315262a6c36a864c856316648fa415d912a0fc401386f080db0abc03682b102ba0dbc2f587150e1e1c1422f848b02c219ec1cb8473a64210aa22fc55308be1bdc1cb8dd6884b17ec894415d856201b4157800f084a0f1c26a86b90d92122c0ae442587a60f342a985e30b2e18a4313805d08e610942ce93230416276a158c00100da50f415982b08df727d4362c48504750f861f0802a831b17ac0c6463392b63d6224cc6c5261101b61a786c700da00aa0c6c715005501b637d855b0566178c1a785a90eca12641b482090c66268c30085ff16664c6400a946304c6122c0008abb09860d141bf86a1000232bc54a86c707823a440ab832b24b23fdc036818c89330d3c2d486fb091600042ad85e30412268c3b286330bfe4c6400a826315762ccc30085eb0566139c2618499124107ae08b81eb1d211bee0008007069e16a43b2848b0c660f543008603088e2aec26188208ddb0a4c14580910ee2099a360cacb15ca0b9c505467f87a60172287c28128963844287464d941e297c7f38a9a8227089499c811289670d3402e43b9896e239425980b507720fc2253ca53150e29642538a8c8533283414c8c008a17295c53984d314e90b6e75e82db0afd0c0e6518a0914c6268453242ff9dd204247b4410d85fe0434181407580ea143a23dc5ad051a0824423851b07aa24a423d91f70ca9058e0b194770a150d8e8ae845b22c506ae979820906c5001618f87650b5e0d0c00292f30412067c287415d8aa606ac0ae8381072e379a2bcc5e90bc616a449b857887cf35ec1f346238f5a208a304c2410f1117de007801113911716101893a8b7f113c51d459d8482250a2bec84d17f514be01d89688a53167429d451b8b3a0f542be828c8a1f224414640b992ee02e2086c111021a3b72285c13309050cf68918f9122023c7c89987d3225102e605c833c8a07292452b435386a6438226ec2531aa5136612982ca89a32a1428d919c898b46bc85e88871701130634b909f108a464225ac245095f2e94145449989a2055222fd2e50756207a228c0012879112ea1e92e50d450fae1f593df1cf24fb439b873f0b8a169c4dc442b8b965162209c3cd079e0a4a205cf431e72116c79e43fd94e60b9c62943eba7be094c1518289067e025c47d4361948a28f429a92428397103c20887310e25030e0e58c0281132f84589404d86223be2015c089091600aa017ca75180e0b9c62a402b800e0224157804d005e0fac1b08783095e156c98c801901860da401540c386e219fc9a283db08a2030a1f5c4af0ab6172c0ae8413078a0f0c068895086c30134003836101110e76653837086c3156c2f785c10f0612bc96c84e709be0064700848925910136044848b0e0a0dac044875f055e00bc003855b06c2172c9908363072e266c08b811f263201341e68aba86c70d0c2d783cf051a4c643b8908486c30d8400380890e320dac1b782af005e12d42ad9319002e4edc9908397068626721b0c7050e320dac1b7802f06c2045c92c84b307b63fec83c831122c50d86003808906c6172c2098397068616bc1e783c106c20a321b1c0070e0a1c641b782b3005e156c98c804d12420f6c99584b315ee3a42044c007079a02221b0c40f082201cca2543539fae0c4482741fd879e0a32087c10f007a010c7c0410f9f9a00fc7b7408981120d3a061c1fd23a6117c81a40898186001c2ad9319009a0a341228013005e0d24194825306620dbc2f787970ed6045c0448cf10b7614d47ea8485021e25742fb40c3800e156c98c804d051a0914009802f069247dc1298331018617bc3cb87490ed6121408b8a45140e022454785351a3635da061d1f7048a004c003855b2632013401780c3022d0c0e792810b1f2d0bd68ae8ffb08be458a0fed03b23ae11648ec41e985ce2c4a0c6ce41031a137417f845708563ee20c6cf4b2172470c24091d480ab28f402a8a07131a29020bec255123d05e626084c4805f2ccc003c02f11ce001a0aec00f0f06522c17a85ca816735242958d6a812b1f5c24c90ab0a82429a003c15d005e001c05981790b7e) (ReplayFast.packedGroup 6 0x19e226dc03b09b512d63da8dc7148504be0a681db025e1cf43a287350e820acc46e447984d200042dc434182f618b2130c5ad002609141bf83d3079a529c02e412f896a0d0423c82611c6a35b40098cb11bae04bc3cf44b586820002130c3410e7a1cd41c083d3079a1b0c130845c8683521c25a801281a720741a080d31955159e07882de8abf3df476c82771f21156e004834e8aa73d0c1868f2c8a830024149453d85660be229cc5b7248248ea292c03f04de1492297d2ff10c114b641e84828a3b1d5c1708ce28a1f042ca6f412f8ad223443dd87730f72482c2a8826b025e2b3c1c844dfa1224484287918304f2151426f8e9722dd137e26f912122f6044428e44dfa2424244287918304f2137c422916e89bf137c28ec3cf1e6d137e848850f23061f7426f450fa2420f4c79b850f212209dc2a883c722f645d428dc11124ad0f662a2827b07b114663c792468a1f0f348b7450b82f6001a272c5490bb1137e1e0917489b7186429f852f0a2e176226acdb701821eec28b8d7c89a3044453844c5814a219c9d0939686130a0c18444c1a5463482224c50318010e1e224838684c30dfca43826100b90ede27784ed18790d8e23d821281730edc05c836288ff248c38d446d807e526c44c445184d2114222ac6c728451136291851f10323522222c7610aaa1c042f086270e1214e21dec44d24e107ce0b781f287770b8c1c3439d84422b5a19dc5ad23410be69af82e58002048216fc00102490b3e5d88baf08322e9a14fc5b7053d0aa65798a00845308a4600822115c508a61148e26853b153c2a8919084b7448c837912d226611845c0425985020002108c65f254639b2045c039011505ee008800482f30a049fb4145a23a3c7413d906c82533dec76a827b1f31033e58b9140812b1d6c19d40098012048203ac129180900262388121012a0dac03a80090b5e0a0c1e382f8812b00242d7828306920f1c9e1930f02f6025203ac009045e274498793c300ea169c2d782b3019e0a0c1568c5d04d20d2404a80fd022a0f1c383926d0422032438885d1065a25dc0a082cf05721b8a067c3cd0011025615680d506920dc44de83670d2609044884075845e03cc092403797f630dc16e8ba88043300c94a8aca8013048406a828d00420ab41b5800923ee4cd421b811f0a464cdc30691ef1351002615682b3270a09a40048343006e122403a40378d4203fc1e093190a7a3a4408b8cf10b760b3c2eb847f071a25742b3923d006e3f544428fc305be0eea004c2b3051a08f498793c30042033c9c282690692096448888d3012a051407f83c126321484246846d088a13841ed9269053a304c7488cf1173a175c01c800905c902561468253261e4f0c008822f022a1d8c28c84850c39008604a828d06522054431801123ee1b2c4b7877108aa00841b880cf055a004499086070b9e24641ce8409087a1ddca088aa11569008647b944b004235249b783bd116d025615980ff02f20dc49e182ad06a20aa414689c706ce49a411e825b0e5a19dc2af83c109ca515404a4179a7860ab4067828d06920dc436586bb06a2271c1b38105052e52840bc822f198105e607f8179012b102404a44a78b662e3a22ac22f24e61152250c55b000d124616e8bb488ff11fc08b42978e7231f204ac5bb052e02521ddcfd320520eec824447f99e216ec2eb87dd1c1a2c1a1ddc4811de505161ea848d12aa0eec0a2447b88fe25fa239c5470a7e459a22fc6c308bb0eaca414455a7861c2a226c99f1e29108648b86b688270b8c58943eb96ba20821f0cb2905ba2c121eec9cf0525018e031918521a60c2c82643b98dca47021b9c3dd0f010d868c6852d202902d605a83f08607001c15a42eb8a9e31fa16dc49b0c650a5e2a285410a7e434a04ac29d012a0a5c2b387dd211641a4866892d21650a7686491e3061a45f214bd171215e0c348e44079913623b403c42098f3a215c9a886f3289d0436224810c83a711240e9821f14bd07ae0ed8ce883c725145938c4f1802270457141d38892043456941ab93da231477f826b1e25069e26d90710a8a44fa0cfc25327ed0636772804d1e5505764a0848d06920cbc241411b97f6046654e8c00821f0fdc210410d844e261205cc46108aa457a048d32313620b32036cf2102163e4a002c00f00da001438a85e50bda1c3c0c680910b5e255a048c005031a01b42098005031a1c541b7806d04d20acc157800f095e091404882b707d6058465994591316067c4228a6081230014036818d0e2a17ac1b7826902c20d84659401d819232ca002c06d000a104c036810d000a0f842ad85af0eca06aa002c06d021a16bc0028559003a001c5f38c950516170412280130a6501562488aa4803b01b4086876506e6003c18f85e3000a156432b85af04d20acc157805505260a2c2458091012e09149798209052e004c5a086ed0c92276c3c580b9040620ec0d9811b096e12f4087857f194623a416d801c821f46548c48a8508ba404202ac10d0d8e001200ec64d14aa2a6a002c06d021a16bc13485d3000a001c5c682930516248c244848b0122025c00e810f0af60154133872f0cf620ec3c982f0821f1e0c00382af2642172c0e984d0803b001400394e10cf6043400280070916538415785d308e60152002c06d021a16bc3508269055e003c2f4831f0eca)) (q (ReplayFast.packedGroup 6 0x129a054c00701d6021c0f982910236032434f80a9099a131c07b87630cd21b8419340eb810e04ac0f9849118a902a608d81f300ea021c67082f6810f07cc25a8acb0256301c043836f1626085c1178b9906f6026407e81150242049401b8485097a2ffc1db80bb01b62ff40cb817118cd021e0f984b51596300c5cc812b023601d414880c901ee0b7c45781e30c3e021c69e8bca810f2e640f98c03096a046c07b82290522032403a812b05be22bc0f1861f1c5621b4415837d010e2ff441b8bf91df60ea49cf80eb241a1a0c391885d0b0616143ec85f5132e264c134831b0b22350c162842d015221dc2de803727c612fc24e437d83e6046c03a8667006d078e60181e30dd10b7e565887510b210645fc8837001a0ea44ef41e38452300c2fa8acb132e264c34286830d0e2ff441b941117f238ac43984c110da1994415923f0b6a4e7a095c1f302361bbc16f80f706fa04ac17d81e282571bbc08d837d03e60a4425a88c104560b7c5658c03045203dc03a874b27e6504471584c1025621bc30c88c886fb07cc16f80f7096a356c1f0834181aa0be216ecc4105ba2eaa16fc1f3096a026409080d505be0bdc1f08d8d006d0c9e62482dd17590bde0f994d485bf07cc25a80990242035408d80750e962b2c5898217090a2ff49f88036859f17aca288272857700442d6800528a109ce00385eb0ec224fc316411b823607ce00882610521046e0f9836f04e6046c16e8ae5091231040b884ef03e608841bd8b29029e460427f836b0e3a1e645f787ef032a1df415d835c849305c43ae918083e709cc08d82dd15ca3154a16880110ea07cc620848701ee092461b41f3823609cc16e8ae518aa50b43fe879d044205c40c38157186d046e1398c031596122c07b8759059e50445fc8bfb1a3a21c4436879d109e20ac0f9939f1df62f2c1eb83a905be301c08d8501173e2f8c2168d43075e2c0a16fc48b01ee2fec601875906de2c4c297836b17c50b3e25a80f31596300c1488bfb02ae16bc04c93b502c214f4698427397320a4413784b5091609cc2458bb10eb62ae416784a909122c14a5b8baa84e72ae45d7875d04e50a4635a855684e712245d48327175509be0088261800a4d72052c0a50b6a0f9210cc62f0b95083e1348001157507fe134800083fb095c4c840f98c0250a407c40c181824e6c6db41278a921f2c093412f81e20a8426c406985ee00aa030c54b0a8a4592009d3a507a9001e0038013048a01a403081fc80d301a43a2820f0e6a07fc1c082df072e001431840558432346c02a40699ace01a4691812f1bfa527c1858dd4825f359c03483111a4501a66b3806900c2375c0038013048a0dfc0fe834c80d3004c0308df5025e33b4350852480c30f34003c0691bae0984008800704e60182130c273000a01860348df900c233b4130854300260df41c08d67056a09bc3b38dcf0f7a3784449846d28e6219a034c06904e702ec319406980d20d0404c829080d30e041be80691b9e0984009827300c2150c1bf82af06921a8436384751a1e366c746846d0ab211e60d7816088eb098400982730ad201842a186190b16223444487c1112623443094341800a09842c083810e8a1cd431684b48573001415a406980d20d046de406984c2004c13982b906820a4467a8d6d079211d40348e2886830c0c13085810e8a1cd41a0429184c21604009824507020a4402e927f072d098631f826108f22e5405d88e1070212d41c08b95017623842d6860488f309846918479293e37f41888d6688f337541858d6684c3018431f826108f2359a130c261025e23841c084b48c7f01846ca847988f22112319c12f172918a62a193d28ab33b3c1888d548a67156448685328c4f3e6c08591588c3b04240888fb684eb09d4447461b85c229422b6d04304fa3bba1c6c38d0ad9106620c8d20858717d4161460f810a0b8431c45fb8652323a2ecc5671e350eee11083ba8b931d8c2ec42498996092219dc60306750aa61cd82a883a70b242e4410d83a613ec08644a18bd212822f7c8ff0525039629f80e485b30e2416c434b8aaa0d2a225c269089517b632d89c281a3034414945c587022c7212ec4850b8908fe11f825c8bcb18fc3c645e3929e2e2a2ecc6e11631175e25e8c9e8493088c12445298b4e14a210cc2170432086c50445d192920d222e7c0090689170e25085ee8b770a341a7453d8a7a00122cec0f110d1163611986088af7088471b87c489b73c9c085915689a313443ad875118a91346601874d180d0ac615884d1078e412a268c57b209a16ec81282b10792136c77a42b1a05615ec82685bb204a40ec26883d320963f5430b82b089a316342bd904d2076167477a90010c3613422c6c58d0b7616fe04c83d48b1b0f4c77a85bb0b1a409226dc4db200115ee2dd90251faa011c2a8857b23ea1efc407843505663de22bdcfd5200209dc13c857a8b770f342dd83cf1de916ee80085bb022240ea2ddd04b0b761f747ea45bb878240aa2dcc121000916767ea859d204a16ce1e685988b3b40042ce88d71de916761e9859980221206002862e85634004023854504f20ac2045c27b00be00e404591f518fe12041ec821f0f721d4c6bb93a28b1b3f5446b90008af73bd41e9904a8183151430b87c3018115e63b48cac8a2b1454864414b900e052c40445738d86) (q (ReplayFast.packedGroup 6 0xbbc27880e302fa08541b787eb0fce00bc41981f70fe21ec40cd87d11fc107ce0f4807d0d8229c452b81e3134907a604b815502ca07ca0a9c4af0041025e01b80f50e7e00849ef81e9012e272a07ac021006e1eb407a825327c2188c34c85291cf103d6360803701ea054c1b7802f044e29c452b8a4b14a208841088bce844f054c1b7802f01ea1b0401b82b7043e089c1738bcb17c60bbc21c8c05047e091410a87eb0fce20cc3f88fe1280a0a4614a87d126420a263d88bf8847f19d40104227806e300c5ec8bef115a084617787fd0ff21fa43f7821527ce3f820a9c0f50d8205f41b8814f03e6054c1738bd917de05bc0ca82ef02060e6439093a882a7001c0a78bcb17c605bc1778a37020630146978e030ebe054a0f9c17d00aa1b045388a5703c6292c52884f3179d03d6360803705420da49b39321059a01540be80db01ea09140f9816514e2295c0f18a4b14ce0dd45e784f10ffa20040fb87e9032e085453681f585da271a0f9cc8d057107a612993df054624d20f1c021006e05bc0b88a4b09ba29aa0b2c15502fa078c36082e7029e0154010803702ca0a845f78289032a094c5ec816f05de040c1cc8721070905960aa817d03c61b04173814f004200dc99093df18562f64278816f02062fbc1b5816102c9078e0aa81e319d20ae40aa81e30d8205f40a78021006e0a845f1828904a62f2ca00816f05de380c08141e382ca1b040aa817d029e0dac5f181bd055a0bfa0dec6c1029e008401b932127be2fe49b18bca82cb1b040aa817d029e05920becb2903d2286a0b2c17d005d055601b8cc506de05540178165037a05f608c866b02f906f601b8cc502aa1b040ab811882fb0084158817d0cf105960108289004200dc6628253048a0dbc0ed81bd131619e40b241bd804205f62d7829282cb1a5c4714155a74e0082092c02705f9046608c8c3682370b9c4604119914e29a2040c17d11950086040816505ca000401b80f1276a0084350811b03c6046415682b326424cdc1f58425287a112c5168555097a08d40fa411b810200dc0b2822f0acd046601080cd8d420d3a048ce99019902060928155023600840088bd7037a295c1138761180e046404083690122414208cc761180e1b5c0088bd714ae089c3b08c070d423034460811904221a3c2c085d30c5d06f60088bd70ec20b8453a8d5b14360da4040890f1819055608d802116ca1d845b58b5113ea0da45a6890f16bd0496008800524a200da08dc011006e1da400292508103186c5f140218042046c04085a902c90206008808102aa026401b80f1276a07cc26881bd047e078c15d81250c1a1ddc1488b5c824b049401b42bb84361f8c43c8803070908fe245811a837b046c2458011013200dc07893b503e62b2c10b8c0305f202ec040815509a2078c0fa82bb17c606f411f42bb9596004401b93690c1a50446c4423fa8162f8a0aac155180d07d60f181f30122133c0aa41f3847e2bea0f1ca3316c9055662a82e316d5024617d8c008103046c01b8091002202641b7808116a2300c589836b17c6078c25e81f30c6a05520f9c0f10f5a0ab4413860b03e5078e0108091010200dc08d809906d62d443d681e305f227542ba8c7d03e71ce430382b30bc5078e0408091159600441b78b1316a22f8c0ca94130f4a1fbc42e81e317fe42ec21682f9010202440088b5100420dbc58981e317fe4984176803701e2046c3d682ad104e1cfc39c86070e2e19544b141e39806135c0aaca3317f61d642974081812200dc0408125a66e0ab417c408181220044040803702361eb4305860d0c0e253c245853d16ca2d742eb823481030244008836f023608fc092801105c62b940a780370c0e1eb4305894f091614f451982350eba0dac25e808117dd049600380910042046c01b87ad266e0b4415285750b4a2412048c11b004200dc3d681650c06167c2ca893d1346269c152809082372da40aa80110236314a010c12516d200840aaca7305c23012010c125004200dc0788001276a021c59541258042049400081e303e6122c0fa816102a90a4611f82e318aa505461b423f88262ca20aac4e702aa2c9c5908a0d02ae15b20aac4e7029e15b40aa8a0d12a507d60088ae505c62b2a0f9c001198a00da0f1c48b024a000401b80f1276a27d2092c165006e00140fa4021804221fc010812502ca00dc99b8295000203c43af836b276a078c0f98b6715622bec5a6875b042e06541c287f90fde0d741ab86d10df20bbc5a441f383c600dc1b5800101e24ed4a1e82e316522fbc003819505c600dc99b829512de1b44370835d18921fd43d5881b186d078e01b800105a24cdc5a8943d03c619c4339823f0689078e01b933706d650f416881e301e24ed4003896f24e61b8427041e3806e03c49da82af0ebe2e2c23f86dd086e04ae0b08946804300dc3018021024b314c5b4811b85c63012010c53d006e182c30387ad0c1a180c39c85e302ca000425e836f24e60fac5198ca31626328c01040eb857609ca054c3d7075d023e0ab82b0810f06bc0b080750d2e19e41584075835e053c0478adc806f07cc043803705ba03ac17b811b00ea0dbc43283e0806f07cc054803681ef053c8c083b103da01f491c948e8153021c17b8221023607cc03a87570152489407b40a981d6021c0f980a906de0f8207bc08703e6) (ReplayFast.packedGroup 6 0xa8403a8add0cd6507c18b81f515c102260498b13042e01940b78071004200dc0a783712922022204ac0991395024e038801100ca134411083850ffa1fa401b802106e202263d682a126d2317439c824504aa0854176836703520694488934680cb0224038836b0dde01940088037154e2ca45898b11044205bc5e782ef0ffa1fe43f487ef042a0c9412287230ef23172044c037004201c41b580110126067c129808d18ba0b4434d8295055e1cfc0448aa716522c4c5958b11163e08845e788010ff221d43f7841926b62c9c5928e1b0b92135c60b8e4e81270dac5e48095161d01c6038820502fa0226377806480e30844102809302ca02a4038817d0d820d240b483710e7200dc375936701122ffc06d84ed0d4d0846102809302ca02a40be84d112ce1b020b2c2050d8208140be8a5714e2024c0b28a4a81d703ac5284093840a05f40388021006e0d0c129837105422a0c0494205890216b401041fd800e1eb418f85ab119a1d9430186cf0c8624a412b828a83e7001446641d980ca2cb20cbc007119a17a43d6831f0c061d9433482a11322095c92f4169800e008401b87ad02d2180c3b2831f0cd105a603286ef0d82053c0b483710dde01c4015803705420ad467482b10cd604620b4c6c700e1024e01b80650dde024c038802b004205a41a4873f0542094c34992ef258e22e498a8b3900920a320b4c0650dde05840b4418f8dde23043308c2705ce29ca0b4c6970232056c158409380e200dc1508021059a094c034c349000e25ba015c00700d212840158c950d6d01960b4836b031e05a40498065004200dc3d68be317e2294410d8757166e0b9c3fe8bef1156180c16782730b021a04354866717d1063e0b4809300ca0dac5f18bf115921d5c07b416981260194010803717e6315c1508169005e31740c7825317b905a601b82a1180e008492f824504a62f740ce8ae88127001c0328021006e1eb4049816917e60a840c7802f0c061d94466831f24be19a42f481fc831f00dc1508c07043600449b48c5d18aa13445748739048a2f3c0a7816f0ffa1e743f487c5042a01f41768367031e4d1c05d948e82d3008401b91e706d62f8c5f78ac902cb1d6c4b341038ce619c42ce40eb85ce2fba049c08d17920dac5ee406582ca0194049808d012b2b14049808d006e00848f380a914962f2c5ec875b0129024e01080370f5a07640498bdb0692040c075807082072f2c3ab809581ee2f2a049c14f042e06540108269006e067c12981970122024c0c282ed012a1d5c59b948f07621ff43fc81090fc21fbc18b831306ae19946d2409598a60b9c3ad80f714e5024e0a7809318a602546214093842e008401b8865166e3104612880105ce21d4535841926ca30fa048c021006e094c0a7821704d21eb415b8c051806024452b82e918ba0b443ed829505461cfc3dd8093032a0d5c3f987f50fc21eac18b8313036e199444c4091804200dc0cf8bf909e2094c0a78217032a0d44081816902e22ff434f818524b2120c1d48431105e20b43ce92770121076656581e3032a008401b87ad158a2b9c1298b370ff21fbc0cb86c118ba0b4414a82a30e7e0d5c049c2ed01a6024c40e419784a6188c3d68603059e09cc2d1897680cb01940cb81d903c7086c56541d9832e06f41778195006e0adc0f181f3159629cc344872b166e517431081f110021fe412287250db620cc3f793f714da0d5c53382950fa2100c92f82cd0b9607641d341bd802206f20f9c195032e078c1778037056e03fc0f988010ff20e6441987ef03e20d5ca02835b052a1f44391872526420c8c122925f059a0b2c0ec820504220b9c1444211989230ac70d85cb080507ce0cb8acb166e2b9a0f4ce710861078e17787e70fca1fc43fc835b0e3a0e14565419785de06540108269042e053c0b78399032e1f9c0f187f102061c9c1ad41978e560c94602871f275101961778195004209a40cb806500e203fc0de8217029e05bc0f183250e461e6a0f1c2ef032a1fac3f387ab0fbe1fc40db845306262a441ab41bd85de065401b8acb15ca086c5e787fd0ff21fa43f7835706b60a543918c5d048a0c8a0cbc00705de0c6c0ca8037032e2b2c10d81bd03c6180c57286c1179e173c3fc82590fde1bfc62e41e3800e00840de803723c21b042e7825905a106f601080370f5a19cc33889170b3a47843604197800e0bbc18d8195006e1eb40a7816f0732058429e81970e0619cc3388420832f00dc01088cd042e16bc0cb81bd02061c846ab8d51070a186460141bd94ae2f3c5384197800e02642e7416586a20dc2046c021006e0d0c1298695113e4e2c046807082a7021c58740eb8c0603aa046c0f10f5a4f7c129833905460b4404689ca81eb00dc03881a1004102a65e582e717b1025e2438c0080e31b0401b80f50e72183404b815305420da402a817d029e01c40de8a5717962fe40b2837902de13c4071807d03061e8c3cc818f032e20ac1b38bff0f62497405441bd80e2054c1b584d106d205f436082e703c64602038c15306d613441b4817d012e1b045388c0317b205949d4816f00fa01c43fe4153812e00dc07a86070c161b0401087ad03d201f40a98245050a06f46018bd9033a05bc629898309a235820dec6c103e6087c01b80f502a60b2412280970c1a0adc1738bcb17c62fe41bc816f037a))))) (q (q (q (ReplayFast.packedGroup 6 0x224c42841d993560764158830b09bd07661868354838f0ca440a41c185ea1164232915e837b2db45bb8b530e5228ba047ce1d037a08340478056837b387451a86670419001e00385ce8367001c29941a9800e39920d2c0070765068600385408337001c2ad4197800e1112004c007001104d60038134831f001c23d4183800e0f720bec0070c7905e6003881682d3001c0e34165800e17b20aac0070bdd054e0038a7a827b001c1a5413b800e270a082c007020904be003813a8237001c09e4119800e171a088c007036503d6003871081df001c45140eb800e1d1a06dc0070ac102b600380ac8187001c32540a9800e190a053c0070dbd025e00386688123001c109408d81324b8a045c00706c5022633382b081033f047f98ffd1dca018404540718e721b649344065800e1cca01bcacb010a2d42017c00713a61c0c24c402b8446085c5934021805e00ac01085ab010100be017806506de301c60280db004200ac2d6802f00ca00ac1b78acb180e301401b807127ee2fe49ac8a57132e264c60180c30be60da45f18377014e2ff454484fc8103019407a86cd005501c6015806500420a0c1428154805700bc0328021006e02040388c05012200ac52b80f108524ed2015c02f004201c4602808d179600dc032802b06d22f8c1778089119a300c5658081180e09a415b809728a6085412293f7059a2fe414a8fe10fea20cc0f44097805e00840388c05011a2f2c01b806500560da45f182ef0112301c36b88cd18060adc3f587e710661fc4a02829106b100ae0178071180a0244044803702f6170c59f85c1005501c6032807101ea0044002807100ca18bc07a4071805e02246038065004200dc038862304a6036a038c02f0112301c0328037012e01c4601935914ae02a406dcbcb06d210e45f140a98d4202040178089180e265c4c98021006e067c1298bf9059a2b2c2f980e3052a0a845f18377014e2ff427e82ed24b23f846a184050fe901c6350803700420204038802f0112301c032817b0af251447e78c0106d22f8c21c8bcb033e094c4eb83f1159649644d08e0109e9025e032803726b212040178065006e4d6452b81110112008460185c3018605e442a4081805e019401b86030c1a025c60293590186020204bc02f0112301c01b806506d22f8c36b860309a217c40468bcb159605bc3f68bfd17f64b3c04b4081805e02240408c01005e00dc01080650c061a849ac8a57180e1ce41b48be30dae0ddc3068bf9180617c44cb8993023610e40548253024a2c2436081c1014e2ffc5fe819b09fa2fec17692af23f60d6a040c02f006e01949ac8a570112301c1b48be30dae03bc5fd4071802e009c040402f805e00842d68599005f036c03880370042019407a935907fa1b04110834904a604945848b370ffa1e741b7802f031e134c44b8619023219e40978ef70a4e43ea06dc0eb00e200dc032935907fa1b0444b80da81d701c401b806526b20ff4360822102a603ac02180391bd62cda0a9c03700ca4d640978118824b005c092412f80e200dc032935907fa1b04110831929962cda075c569006e008403280f504d20adc08087b924160934049c31b069101c60328021006e0684049807100ca1b04a1680db86de00ba049c0710042023401b801123ce065c40280db04420e14456871f17ba2fcc628816f05de402c04940db94162404574409180ca008401b81fd01e901c6010803700e24bcc0328021006e0684360407180e21ff43f08065004200dc04880eb034204640ab866b01b60c5a075c02125e600da06dc06505de0da4075409180e20224110816f18761ff43ce8021006e4bcc048409382de008401b8c3b067602460328037005e03c49da807d02ae060a044c36f00c901c60468021006e01c452581f3015101c60329359006d0196032808900e202345878bcb17ba36ac049808900e20234587821700ca2f7401b87fd10021f843d5809117920a840a78bd10cd6507c18b81f517a902463d58065011201c40468bdd161e024c0ca88b317a101c6049808900e2004403284d1006e024406d8377025e085c0ca815317962f745ed943117a61b5c6d584ef0d0e20043fc81f728d21fbc0f74153812601c400880650112024406d812f042e13440108037033e094c16885f102a61fbc3f887f902ca0e14602416586ee2cdc6038bf917fa1b5c27886871105054e03880370042094c62e829501b60044032808901260244097939303b104be2688021006e2ca45898b2d161e2cac5918221033e2cdc2778687163e50e43fc40db811201c4010803701b62c440978b0e81b702440498071004200dc06d825318ba0a845f18bf110ca2faa06dc091012602245e58bdb10ca2f4a048c093011201940388021006e059404880db05423174129815281b7008401b8b1117c62fc45e48dab04a606143fe82ed0fc2053c14d409182ca024c0448071002201942688021006e02445898221070a2c3c3fc8253030a1fbc4b58c5c81230594049808900e2036c048416580ca0762048c093011201c400880911795036e0ca8021006e36ac40087f90f561fbc4599393052a31741298bd0812702240388065004200dc5538acb158a2ba41298c5d052a0a8456493930fde1fe46d5408980e2004403284d1006e02245538acb15d2078c9d481bd0ffa200456487e10f56) (ReplayFast.packedGroup 6 0x4fc2f2835281eb01c49e180510f9a002404486e106de0dac0b091ef00220f0459a84bb01ea49644df409f811201c402887cd013e1b841598b8b0335027e04f80510f9a01c400483cd073627d414c88bb0936256c463409f81aa01c2044c0510f9a01c400483a300a21f3403883cd0782027c1b78161000e13841ed8088813f01c406a83c100e222dc02887cd001200448f783cd0a3e027c07a8b5d09c6058421e40f58a3e01443e6807100120f3410785d9089a08ac095409f944e1024107822b0bb1022645b8009002210f44b88b5c80e3014407a800501b202241e68071051a027c3e691ef0a3e148c0ed82ad06d210dc24681552642086474840f5879a01c404480ab01ea07ec04f811b046102260288005079a01c414687cd07821224317834912620ca419881630111027e245809e81eb02b45d18180813f01440f580710f9a0f3413081030ba2022608b8a3d148a14d40444071879a4f2c31791ef00a201c404f87cd01ea0dbc0ed83a302fa083c226894682fb1af44cd843c81eb0144038817d074608c204fc1e112f205f2038c0510f9a0f341e0820303f6082c0f591ef2796147c291862f19fe063c107807103c20ab409694ab01b20e5445c841104ba122c742818106660cac07a8117013e09c2038d1ef0a420a3c148841100e21052148c0bb07960a2a147c05101760ab409694ab11721044145c397038206f2144c4c3188a266a13fc009051d025e04b8ae68147028c2a884f6818309ec060427380423fba138c67916b20584158425f808200ec0238ed284af18ec77e4247829e3b841358ee283ab042c2a5889918fe1efc005851882ff05c473440978ed200440029251157207543b48011000a494455c8021141608941308ccd0ff21f543fe88ab0fd21f243ab809715720084122844701f249ec56d40978b0200441308ab10042025c5628689048e1aa4191830d04fd025e00885810d4209840bf86630d02025a0bfc17f211a2b7a0eac0111416008411286a104c233343fc87d5156200143b4862b28a24a342f88adb116a0b5c1228ac50cc605fc0d9cadf08022b7204bc5810d5d016e10b8e8080272c4c55381b300262c8c01085dd1641004e0d980210026286c2428b2716262a9c02d83e925b6106c5948b1f076a311404b81d5161d025e1da86010d3e350c1ed8299095a1d8404b41d58026286c2428b27162606cc0108aa707121ff4455879d25b62e5c0b788db19a21194590401383aa06cc0088b290ea62a9c04c86a100421214593802b12da0ed458992db07121ff469a8b0f1a862c841ed81610cce055c22182b12906004a0eacaa7036600842428b2700b62c4a0d9caa703662ca45898b2b09122c8459181710042055c01241b39656095c58f842f04ae2c7c58981d5165624bc01085a90d7e06cc50692da836724e42f085e70a5606cc59742578022286c0ea841b196e2c4a0eacb2709162caa0b3c1371051032e25b81670dce032a0cbd3150aaa1d840cb856e819323cc064415583aa07240aa42558cd6279a126cbf70d5d081e01c8a9682cb1874313413b82ca04ec07588df08fa081a120c0cb096e110c206423b8a9a22820a7c27704e23ef2081d1f70b7503fe91983f4803b1c0c386825f029e0dbc008801d0df2086c196869f066e1a74257809907fe50f411d401d8e1a1c5c0a794550e06097c1b780ff2926058400886491b5a026400e85210aaa19cc1ea8955091a15dc0b382b7126202541a783db06c100763248241122e115404c930f0e7e004419f877102061b0c1ff844b0039040e1498a7881ff053c07f9475024103fe010814f06de058407f86491b5a1c5c38a86ef020609340b3817325da034c4fb8fff1fc63d947f88549151509361b59258820719246d6871726562a6438b836f02c219246d6932b0205053e12f87170e1a19241b7825506d634a492c8307182e009c0a7832d020a0084081c1730205053e38a836b0e2e305c6948255049a0dbc37782b525da008412b8fef22463e448989127029e131212fc36b1abd095e55384b11fdd0956324836b060e00643e6424d86d619241b78ca8847f211483e42278022003c48641f78f9a006412f4003800607da111c00310f9086e3868703012d085610a89dd20e1085602380431fe1084e30482f0829715a40a54211822e0ca433d418981de09920b9c17303124022106d1a321320c348b6420589ea30020fec619208906ce38081b282f3121461840c3818605e4955847d0946025a0fac2f90009000e010800283e7155436185b0805f1264386802e80bf16240f991311e3e41bc659854b078631fc02f912483e70f340f983c703ea424c84a94a9213907d6422918f230e46242a5851a83e73ce44228efc82a7054c33c419d86160c4426f4141878e0f3407c867e824b16041074095975202540929321055a0b92092c095000200449398c09012a00049398011186a30dc0928bfb05c62862092c09516bd040e069843e812b026404a85af012a2ea40d081031a260a4a069c075164102565fd8ba926ca0254122825301a600442468b87181232da069c19d15e102560a08ba905a2049439f80950692026449880d30012169ca114095975203c41688095059506765ef819d18e9054e22e876102a507be892913122523c7c897906f0c2e0f620e0c2f503823fe422b82b083d3)) (q (ReplayFast.packedGroup 6 0x164c45489230a42105420794e1023a0fca057c0b9091616cc51f8b310123055c139408d80ea09ca037c55d08a900b6016803381320f9a016c00104d200cc04c802d00de0a1c0108cb280df00040198099005a09a40108845227d00b664683c507a202bc016808d050201ba046c021225d01be0109147229e441c4f590dc806702e40108099000e15140008269000a07ac10a884523ea44dc8a081e90f79006602781f50162012c0298021025e012c027805302c2005c1b780190cf202c40e881df038a0084019826904b500ce15a8cb320de01bc351808d0121006602980210162012c00a80db0b5e006494c86a319650066027816106d2071405882b501b616bc2cd8053004207440258019002e005409582ab0b8a32cc01986a281b7014c010804b025d02c6027816103a2077c0e2836f002e012c029802101b2142c15a806f19be02c4099848b09121b3406d8345025a4fdc107897d0b9a09541b940db809600541a1828d058e036a099c0530042058406c836f02860d3a058c83f069e16b42e8406f856a0a541b4836f29760d946e78531101a12e40588bfb17d22b74619822100de0e0a097d43d196504b61978091858e0242095c2b50a620a945a5826300ba32741f1411d8db24924472403584be20c477f80351efd046e0b0822b034900f65798f7f007a3f1a00fc6030bfe180400f946e821300442c085a903761912081c0211e3d00960b8802480bf017c3db40f586163b9206bc21106a502e60108022814f152c26a4023804609a407a83cd129502962ae86b08047008c05c80f5079a44e4052915508c204248ad40a58206008c56180a501ae16e2052c0f5014a1b3489440a5814a03d405383aa814b456408180f5079a44e401180d71e464aac68a848f229a2b0c64c80a51f29029e01180f50212029c32982d2814f0044007883d01ea16842cb80230212456c29d80a70d2d0426361948481eb03d4081c0b920ee44a45a28ff70206347c85a40f5a0ee035c47c811b00a60db205cc0f51fee042405c8053023751dc01140b981ae44e405c9076821344a407a8ff700462564366915b02c2041e1b7869681eb41dc0a38b4520ee035c07a855d0aaa44e405cc8f91701019e22692e48047008c83b8b4501ae3c8c83b80390172455c47c81010172455c011915b22a6035c79187bf101e041c0339138820f008c03882d28173008c16991530046456c1e6913908b6035c05c847704d2109436685088173456c1e6913908b6035c1de83cd08ed008e894802322a603647fb84590171008e06b8107225203647fb802311f1041e0838ff701b244a2083c4770207157407ad077061644a422a911a81b305841b78d1281af0f3c0008269129502e668f9154804702e483b830b2236007401140b98926456a058d08f255602e2047d07d061a447a02fc6830da619643a5822315dd00c611e81fb00ee00cc142820b006204bc2ef8203066a060c058830106d2041c2d6805f092a09cc047867a8163244466f4031806607ec142820b006204742ef805f84d2001402f40318062177c099802111d100c601985ad00ee177c11e8911006247b413988e9011f23d423482e712e900ce046857500ee099419a81770bbe082c0fd8001016206940b08495011e427c8378efd0066014c0d78f7d0c2a0424a70820d09f208ea058c57500ee099419a93530bbe0764058860308bd02c62ba823d027a054a046c57500ee099419a81770bbe082c0fd823d00020234047827311d20c2c7968277016200c44d740b180023cb408e8f9f021228bc0ab8a04811f05841b78572811b15d4000807704ca0cd40bb85df041607ec0ac81d90aa61254a7081a502c209dc1068053035e185414e808d08c2238c6d38fac811b15d403b826502ee177c24a8161011a06bc45f8b811022157c3c88589018d022e02380d6811301140218cea80e304dca5240578d42245418e865f185e106c6284051800e0f3c0904007879e001a016c02122ad001e02b81db00ae01443e68007005a122c1e68293287a02240e4808b045a01c41e084850a2247bc3968521011e113c0ec408f817612dc93481cb037a0a2c04781c0811700b402b80892799015e1e68071000a18bc03880052956001c1e683c123da015a044c007079a01c41e093cb0c5e07846748057a87a0a4c13981ef135a015a016c07100a20224a66808b005a0784096408b80e20224a66921f00a212940f080d9015608c4045402d805a12ac0f08394805b003c0168e011af502261e680890c5e01c40024089800e0f341498071011204b41b78007079a50f44cd80b0811303d41e08071000e0f34a1e828900a21f3404481db0466036207ac007079a0a4a044d3cb011202c635e9196811301441b7823501b22714058842a80e30acc008800700a21f341e683c1034250f4038836f02c209cc0f78d6f088101c600383cd287a01443e681a115b24f2c03883cd00a21f340d08007078249cca1e801103de0b546b780d516ee2c045c48d8d16ad01c602887cd06de001c1e6943d0342122c362400780a21f34044800700e20acc2e4407180e2001c11780510f9a00241e680f5041e176428f931881eb01c402887cd0012001c24580d50df5027e0108416800f027c1cf91ef0a4201c402887cd079a0f041b78161000e03d492d83f712e20c6c01082110042) (q (ReplayFast.packedGroup 6 0xdac00984f317d1020603f8ba9107e30dc02c8bfb0a7a02049ed83690142308c05d872881032fec0108059044a0e0c3fe87e9010501fe03f836917f60164112807f06de30ec45687f90fde1ff43f487e1000a09a40108be90dae0204176925924c2511404b8199010630e434b867905361acc1ce831522be152c21d8d9881072fa400f800506862f44a298489186102065fd8059044a007c03f836f187622b43fc87ef0ffa1fa429e800504d226cc4db802101021a842d78343012e2f440b782ef064a447c7f0911d0aca1a2c2db853f10f5020603f836f18761b5c5fd8059044a007c45687f90faa038400289b7004230e434b867908721acc26f8bd105e6025c1ce8c31030a091414182c30c820afc23985f901e101fe02c80e100fe000e5fd802100b20894009838310021eac1ba853d000a09a44d989b7012e034c0b080871ffe0dac5f48195000606dc0b6816b017a02fc3b687b91b6e3f0203fc01f17f6008402c822500260e0c40080e106ea14f40028269136626dc35085af0686025c069816117a23ffc7fe816f000615ec0ca81930322020c03f876d0eea22143e78513053e212a02cc01f0a7a00140108a69012a026400482b70cae039c1b780590b5e034c0b080d1010101660028a6901ce0dbc009801f0132002400e802117f6025c0088c3707da1fe43ea87fd0fc2195c04a853d04d230e41ce8c3101f6034c0b083491a063ffc0c2854b18fe091402c82c281cf007c0028099001219e4002853d003e026404a82b701ce0084245829909ce034c42040e780124ed406a880d01da52ea00fc09717f6008411080f7186a1d740739421003d039e07b8c35000a008404a8a1904de28fa00fc021003e09145fd80f7186a14f4002826907122864400887504de30dc51f8b4705860264073812122623c7c0038c732245007e5fd810717a203dc6a98c35000a26d40108a19091a1a541fd826f0cde07ec0bb8c09147e244400f410781ee30d4002802102de0e243fe879d143250d403e826f181228fc07993b5011903de010848b18721214618839d020e023200fc0992521001600f848b000203dc00f8b5f00422fec084810d068230d453481d7000a28fc35f831c821b139c14c8f2482130dbc07dc021021103de5fd801f16be025c0428a69091630d40088c37012a01f408d87ff113a03ec092862501ee302207dcb5f012e02145348011186e046c3fc87d5012a007c2458c3500fa0084122927b184603de98793c3091206a46188249002503a60438012803f02e4074859901d2007c0088a6901ee2d7c61c80970b02121461892290eae2fea07bc011063a05ec91140e9987230dc3a980b901d228fc6048001261e4f0c04b81a9002603dc5fd40e98b0e2d7c61c8c370ea603ea00fc0b9003e161c61b87310e9230e45af80e901f72fec07d87fd115642340bc40e9947e3024006809707520ed40748c30803f1d245af80110ed21d845348c3517f60894355880110ea32dc18e9307097a132400293ef003e18ba084c0d302c23b9207dc11b012d03e66208a6b083e30fa06dc15101b5015e5638f26803f16a42d085ad079a0f4c05a80570ed24e4431881fb044e007c28384b2816b20f42d485ad078e050407d929301f2082c331834c80af20f47d885a90b42015c31881190222089c05a8913096d015e2d480110c8a00843b0810d0afe015c08440f98b5a111c07c414f8a962eda02dc85b0f42016a0a1c00707a904fe60d827d04f23c2209ec03b008e3be207cc5ad01f104ce01d8274825b08dc1c6403d855200f2095c047040d047610b81e282371d6c1dd41058d9a0c22078c2390a71037e4b8943c81bb053c93e406d93c601b206dc87110de1e7493b818703da06e2065c0df01ba1db2057d2490032163204bc021012e032c57180af1595032e24580b78162004c04b808681632b2c0588341141502c62458ae7004202da04dc36f011b004c0b0808c812f026c058836f002614f404b40b7890a06ca04bcae703c62b2c04b8ae5004244c405c8617039a2b72058c0b1016e026c1a48a0b01362b9c565809715ca00841b78013267e1fe43ea87fd0fc22b7403a866708020c5c56f82ed09fa06149b08ab8816f2b2c010836f00260454570865d15b902c6565802115c60e24400887506de026c0098ae70eaa2b7204dc09b06d62b2204dc48b06de2b8c009821d00422b7426692d124ee1fec1c48aca812f2b2c04b8ae30eba026c0088a0b00420e24400887527322b6c300887f012e2b8c5658021015f4b6c57484cb15b9025e565848b012d026e05785a9013502be2d48acb15c61d742d68ab10022282c355880110ea02bc9cc8ada815f2b2c2d68ab10022282c5718ae70d561ff44558581121600842cb85a102f602c486792db015e195c25e88f081632b9c3b080af95c62b2c4858021049a4b6c34384bd2866127c56f81a30481026e2d68ab10b0200445058acb044a2b9c242809b0a3902461e68051879e014422882931456001c2c440538866003200dc0b9079a001c1e083cf0912122c057934700a602440068b35016e1cfc39888a90aba1f340fb80170036041449984e701950246008877701223022029c00719560044029931702c24c6c3c98cb9023602dc28f824f01e2099c13f8b0d16b902be24583c1079a02e400785b30b9602bc02993172636) (ReplayFast.packedGroup 6 0xf041e6853d00ea4324857861707be015410090b280eb000c00d80bd0e1a1c5c3e6801707820f34003853d262e01d410080550c2e3f4422c80a5218501d61b78013036a14547e580bf1f910186001853d262e3f4c05e87172196116400d80a52189017e1b780bc805f3e8c7b9830b1f0900b6045812b005d007e0108007003e07840ed805f0d8e00b202fc007003e0dbc0f081db0cf200b68478002803f008400f8269020e0ab406a853d005a00342d68283000e08541dc806123ea017c3dc87bf0ede203c1e3802301e60fdc05b929d226a1e3486c4061801a14f483e905f1f8241fc82785b701d5017e2428123010500b6003802c806701846cc402d8042007c08382ad01aa14f401682b7264202cc14680330f8e0adc1569321003e0a340198021020e0854134853d035a017c82f812720ea0fbc4e381bf0211017e083801f04d200841468033108a06b2019c1070042085400f8269055a03540678d4910c617ec2988a2324b601ec5c0905f024e41d2016c021034e041c10a801f04d20ab406a80db00ea033c086828d006600b4069906520ea359482f8fc120f641c482784e5071e049c11c88cf0ad201fc15e805f100d04368f9811e819f09a406a853d228241f45c0802d019e17ec14640758042007c1348107002606b442280751f81042610a80f9035a21144848da881f308fc8a040d38a7a00b483e905f19ae41c2059c281068d007e010801e81272e4c69d401f81a6024c0838007003e347c2fe409381a6041c15680d501b614f483e905f1f8216dc059800d291203e4049904e81f3003483f80eb878e41c429e907d0a8e41cc918830f100e41b4905812d04a218dc18240b38002041c7e080d3003e035406d80071df241c4059846701f102ce838853d20fa41ec29f87b31a3e41fc187906d0166052c82740d3803e034c07580f99a3e41fa075c10701a63f0406a80db01d6083c18780b320d903ae06986570002041c7e080db01f23be4a4480eb000503e62b5864e81a7041c00f8d1f01a503ae06e81ab08ce240a069c0db0002063413d80d30dfa024e2b58116803f001c29e81071a82007c1a786cb01aa0dc411a8b8b0dc203ac049401f86d63504083800700020d3c3668599074614f414c801f07262d9c4d7908f03fa06c2004c00901f102560048094820f0024674400f801e04ea082c009070d03fe004850281fb002412540fb8012323207bc009098503ce00485ca81e300244cd40ed801215fa074c00903b9036e0048d7a81ab0024a5540d18012509204cc009145502360048a72810300245354055801229c2015c00914ad00460048a74801f003c004c09902420354046853d0172026400880e905f2020400480550cae034404b802b0042004c6269493000616fc0a886c7091a313c1da94110376185c0b08ffe81a3023404c808100aa002417c80bb01d202e400894930b7e1b1c24683b512da1ddc29b8c09042e1d5426680da810302341a7808105f2023407686cd041e111c0684081811a0d1404c82f9261e235415693c301d202ec29e80b90022020499b8c5d2642181c3058329282225b43bb836706e2253c11a84bd12560fe444040ed81d2280c076801116ce0be405d80e901e21d645b5801300422d441b58a4f169903c65aa8ab315fe1d6c44040ed8dde27d4074c0e901fa026404680ed1a3e0022076c3a3011903a624580e881cf443c83a40e382a204d4139408d85f20354046405380a6000a05ec67900371b1c00d4047808e1bd423080bc81c316645b340d39206063418880dc81a302640a1405f8baa017a062d07b209e41f48388617111d02fe30b83de817b03fc1d240419f22448c0209125225e241c89140b7a2921e3486f40a184d2211204dc54f029d01e603c82b5054e3ada049c13100050226363809a80ab0034004405382ae025a01bc13f287d002e00580c4805f02247e340259dd60c2c797400d806e025c01785ad00421b0c32b8581001a1214001867901fa0dbc08a84bd002604740a8802503762c0c235400d806e00bc2d680b9078e1b0c2aa86570b0208a402a8c05180250444ca86ad001a014c457873f0c8e21d4282809302ba12342be93290119024e25e8c0105f611bc1024055806e08a401785ad017200841e386c30aaa195c2c082d90376200429b89cd189e21d402980f321e6192402a92bb064101569c78105011900de01785ad0172008436186570b0215cc01b94250d5a22c44018449219e0e245374037804212141b780b70006004c02a8151004a06ec601856317f900960108c5318860094602402f8ae61b0c2aa802f002207cc92a8571043500be01783d30206024c36186570b02008404b8229012a021401b81bb16d102560108a730376295a049c0950ae600bc1e986c30b02121407e836f0126000a04ac7170ae5024e04b809f0026040c0a88085049500be06c8021079a1b0c01786110bee065c3238d1f02e6000a041ca230005020614b926680ff15a431440599f8209ec7fe401f85b622ea001c07f17f60164112801f00420e0c4008833010230e400186970cf20d240108ba900b22fec002826904a6067c04b90e118460e74738843104de30da001c08100fe2ea402c800506de020c5e8819f0006038c61140838102024c00f4081803e2fec0108059044a0e0c0028343012e2f440b7808106de)))) (q (q (ReplayFast.packedGroup 6 0x14f4005802300de185c0ba403580120a4a00bc0092246040c01d912f09f6008c005806b253a04cc40483d521ae20e40878e3a801314f400580230012005c01f8ef920e241ec09e929d0c2e202c0998893209e00d41349289009a195c4a394e1048641e2026d07120fe03647e08d1f00b641e201ad07b0a7a002c838929d10121dcc30b80e5006a144c33080d920fd00fe01f8029002e14f40048aed009a2114134820f04f64a241df404d8a7a002c01186171e42030424b8f930f7a0ab4449923b220500d629e800b0c2e4a7407288090dde1dcc28986611a2600d201fc02912361bf400ec01d1a25005e1ea80098046005c29e8007007e3be47958015001100fe29e8007004601340148f7b20f6042c01f404d800e01347bd8f9d06223d92026c0230216013483d803f807e013a026c0230016030437e4009809a3b92002c005001101be0028b6680cf00141814065800a1342030c00501e5017e00280f080af00145dd4055800a0342027c00500a9012e4cc9072808f0c4401a4043879e50f41498043008e001c7cc404789b60262021c005287a0a4c5b38023007f14f401cc617001500d601c803512fa07fc3d74039806a450c83f80a1000a19ec29e800b20fe045c01a914311ce1b3479583c70046452c01b90e1120627a44af841d16cd00de0028066806b0f3429e800b056241fc021916707820f3c8a580230f5e47a2019c0210066013c29e800b00460f1c1e6800d055a1e4c01a8ef920fe41c4839905f00764a742db8807084e204c37a907901d2039a01ac02902b100ce29e800b00460f3400a80351df241c47bd810b253a20443c88479018d00a601481ff079e11c447383c90a7a002c4228f93227e44d401f91e9004500a629e8471002b002c0198657002a3b541608f9100e253847c98f9708c2011c5c08f8d04da059c7c4401580660c3432b800b002a00dc038911d007200a201bc01500660c340978037041e05140b382b4806f00cc00a812f001636dc3dd87730f7a224c32b854b108a44fc4f994e111d6528c46191030a2e059c2c7828d019900561e680330cae002c2a58023002a36dc3df878f101e00dc50f8435035e02bc4f940379b6e1efc4078f2109d253847924015800a00cc1868269006e040c78e86cd026e0eac00a4037800a09a401183cd0066195c005854b006e448c3518159067a13dc1af809d1a1a1e9c3288065075500de13484ea8067002c2a58033006e3cac025914300462294408879108f2287a025cf2b079a459c01cc0c1004500de06c800500160034a1e829316ce008c0ea8056806700140058f9d001a03640948f9905262d9c30b8022801700cc005916901b244c2005c00b1e5200cc0258060801744c401980d922d201bc7cd907d0072017c03e803722ca125c3df878f02ca002c175406f80be01f401b800701f1017e0198471079a450401180331f3644c4006907d22d2028c287805f221101863c9808e806700cc8b2800d22d23ffc188907c806701bc0198f2920fa018424b406fa0fa44c47ff83110f8e01bc8b4403387a60f3c039907d000209a47ff88110f8200ca039d1411ffe01149189169001a45944f083a080c31efc407877b2281017e047816721bd0016002826f069e1b342cc4005812200842cc800d000a29f4001405da24609cc896805b88c6000a018c26902e900be0178021224500be1e7810280570c441394027852650f4070401b80560dbc009801b17fa025c0b8805b004e301400d8bfd012e00440158687288610b401783ad17fe05fc001402f800607e400d8bfd012e009c602801100561d8c343817f17fe135c288402b8056004401780130162087c013801b180a301c3a58bfd27e2000a017c087004f122c008401b890a00460158c010172263c00880fe8033157433e40058a7a001200ac53d1695004629e80b50b31003e0468081005608249df40058b5a13ac1e983cd00ba0054002883d00bd00161e680150b5a0f4c02e8597001a02e401780050e5e1d8400c92b100e6006c0108b43002100162d685970b420f4c1e6805d005e005400283c7004e04e4061800e804f00c429640058b5216b41e983cd028e00342c0848d0ed2209404b8005013e530c07e8085081500562d683d3079a01742cb80150ed2009a00ac5ad07a60f3402e8597002a009e924925104c500561e685ad02820f4c02e83c70b2e16a40a3858101721d2439787310032005403b92070906025c07680f70c1e03f200cc26304ca006448f80270425017e02785750b5a073c0e18031031202b40778212805f180c65c8262803700c40b44017817a1574a3883cd262e0e6c32b8717002e00bc03080210036000c02f801300ea03040ad8ee480eb01d446381b51de101d6085811d0129018600b80bd003a4c5c1e083cd0a7a018403a8da280c302f438b855d28e214f498b8f5b1de6000c03084591ea901d603a9173061640a203ac95d0f8d00be00b80bd003a4c5c003853d005e3ddc1858fa4805f001c1e68017017a1c5c00e855d28e20f0498b807b00ea00ba03dd1eb1eda3b447ba827b23d101d60018007002e02f400e845900c20c2c7d040618036029200bc0bd0e2e001c98b80171f0a3d8c00d800308b202947c1401780c202f438b855d28e24c5c00d8003002e042c7828ee108b202947814017817a1c3438b87cd002e) (ReplayFast.packedGroup 4 0xca429e80671136074c0344017a1ee0c447ed401580023bac1888f488027004c000884504ae09dc33d401380564642008c093062234c2001c003003601bc5b283e90131003e00282728017026c8fa40058042000429e80350012008c013943d000a41ec00a80070015001629e80048007000c29e8001001e008400b400f8042002402140038916000400683cd00660084001834f14f9001630f803880030f241e783d3000a02e40008269001e14f41408021009603e4018886b111a1f04008803d13ca00a4838401195da47d4062400f800209a405c800507920f3c1e980210a7a01ac020400581720f4c1e783c90a7a00140088003012e00ec286800f01f6004c05580e2801f00ec0a68005012e006c11083d3079e0f2429e8011000612142458021017601f41b78065005e09cc53b800f0716101c4678045029226ec08980cb100d00ee024803b03b603540af403b879e0f4c1e4853d0022008402e4011800207fc12c802100210016010853d07920f3c1e9800504b207fc02f801188e203e40258215018a47a40184005800a01541e9807d012e01841fb80210a7a02ec008822900ae041431c802f080e1ff440088cf0f3a21d4404818b000620e40f884630a0a044c21140058912001403e809702e2008446c8010806b0f4c019400b806a)) (q (ReplayFast.packedGroup 3 0x1ef4449800b033a018c08b82b10c320c347b380a70cc2176a009c00b00020092008c00b0002079a005c013000e004c00b8013079a014429e801900260f340008005068a47ac06f800b00de1ee490580110636004c1e68001031a1bf441a80d68033004c1e680010526007c00983cd00020a4c1468329038e14f403c82b5059201a200bc649002b006404493a480270014009801d002600340008293287a000a009c015003e004a00ac017002a004c366884504d200dc00d80dd04ee011a00dc001031a09ac0f28246802f00540108001008e063402c8844802b004c00a853d0772000400d8017017201b41c8401b838e) (q (ReplayFast.packedGroup 2 0x9ec07a400f8016000408b82771179001e000800705260034005819d001d001e0028007004200260058117001a246a003c269000e0004002802d02021efc4078009108a004a004c545114a001400580210359001e00280010b020a3429e8269000e005c3638d13002a1c3405480c90011005e00091eb0202) (ReplayFast.packedGroup 1 0x1401080531f82000c00280008007001c0014001801e0034000827704f20042000c00f001a002c0008009028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31503 : (runProg 6 (evenMask 217) (s31503,get4 s31503 0) p31503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h76 h82 h86 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7094 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),Z4720,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2840 127),(R Z6402 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z147,Z3773,(R (R Z7215 u28 28) u82 82),Z147⟩,⟨Z1004,Z4882,Z1004,Z1004⟩,⟨Z2229,Z5858,Z2229,Z2229⟩,⟨Z3018,Z6600,Z3018,Z3018⟩⟩,⟨⟨Z354,Z4048,(R (R Z7399 u28 28) u88 88),Z354⟩,⟨(R Z1282 u90 90),Z5070,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2475 u44 44),Z6071,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3208,(R (R Z6757 u82 82) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z562 u76 76),Z4456,Z7630,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5307,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z6204 u82 82),Z2647,Z2647⟩,⟨Z3352,(R (R Z6910 u82 82) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7133,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),Z4764,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5752 u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2880,Z6448,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z199 1),Z3832,(R (R Z7250 u82 82) u104 104),(R u1 Z199 1)⟩,⟨(R u86 Z1051 86),Z4903,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2326,Z5959,Z2326,Z2326⟩,⟨Z3071,(R Z6648 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4114 u76 76),(R Z7500 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1362 u28 28),(R (R (R Z5158 u38 38) u102 102) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R Z6796 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4536 u96 96),(R Z7677 u28 28),(R u79 Z646 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5461 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2685 100),(R Z6231 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3439,Z6965,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z7162,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4809,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,(R (R Z5804 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3880,(R Z7279 u82 82),(R Z268 u22 22)⟩,⟨Z1153,(R Z4964 u76 76),Z1153,Z1153⟩,⟨Z2351,Z6000,Z2351,Z2351⟩,⟨Z3110,Z6696,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z450 65),Z4206,(R Z7529 u88 88),(R u65 Z450 65)⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R Z6144 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),(R Z6826 u28 28),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4602 u38 38) u102 102),Z7768,(R Z697 u30 30)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5505,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2731 113),Z6311,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R (R Z7039 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R Z7189 u82 82),(R u1 Z100 1)⟩,⟨Z965,(R Z4856 u96 96),Z965,Z965⟩,⟨Z2153,Z5824,Z2153,Z2153⟩,⟨(R u26 Z2978 26),Z6566,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4006 u96 96),(R Z7319 u88 88),(R u15 Z308 15)⟩,⟨Z1199,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1199,Z1199⟩,⟨(R (R Z2396 u102 102) u106 106),Z6031,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),(R Z6731 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4328 u96 96),(R Z7561 u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1479 94),(R (R Z5279 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2594,(R Z6172 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z6882,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4648,Z7841,(R u94 Z717 94)⟩,⟨(R Z1893 u38 38),Z5647,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6370 u88 88),Z2781,Z2781⟩,⟨Z3566,Z7067,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7100 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R (R Z4740 u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2016,(R Z5730 u96 96),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6412,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z164 u36 36),Z3795,(R (R Z7220 u82 82) u104 104),(R Z164 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4886 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5870,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3025 63),Z6619,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z365,(R (R Z4078 u76 76) u96 96),(R Z7409 u88 88),Z365⟩,⟨Z1287,Z5098,Z1287,Z1287⟩,⟨(R Z2479 u44 44),Z6088,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3214,(R Z6762 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4472 u96 96),(R (R Z7645 u28 28) u104 104),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1631 u28 28),Z5311,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R Z2668 u36 36),(R (R Z6208 u82 82) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3372,(R Z6918 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,Z7143,(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R Z4773 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2055 u36 36),(R (R Z5792 u38 38) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2896,(R Z6458 u28 28),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R Z7255 u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),(R Z4917 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2330,Z5972,Z2330,Z2330⟩,⟨(R Z3093 u28 28),Z6659,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z406,Z4124,(R (R (R Z7505 u28 28) u88 88) u104 104),Z406⟩,⟨Z1369,(R (R Z5162 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),(R Z6804 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4544 u96 96),Z7744,(R u79 Z658 79)⟩,⟨Z1765,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1765,Z1765⟩,⟨(R u100 Z2690 100),(R Z6246 u28 28),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3454,(R (R Z6975 u28 28) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,Z7170,(R u65 Z62 65)⟩,⟨Z935,(R Z4827 u96 96),Z935,Z935⟩,⟨Z2128,(R (R Z5808 u38 38) u102 102),Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R Z6542 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3885,(R Z7287 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1168,Z1168⟩,⟨Z2358,Z6015,Z2358,Z2358⟩,⟨(R u108 Z3114 108),Z6706,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z463,Z4224,(R Z7537 u88 88),Z463⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5238 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z6154,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3264,Z6847,Z3264,Z3264⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4610 u38 38) u102 102),Z7793,(R u94 Z705 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5589 u38 38) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2739 113),Z6334,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,(R Z7044 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R Z7198 u82 82),(R u1 Z104 1)⟩,⟨Z970,(R (R (R Z4869 u38 38) u102 102) u106 106),Z970,Z970⟩,⟨(R Z2157 u44 44),Z5834,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u26 Z2983 26),Z6572,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4018,(R Z7333 u28 28),(R u15 Z318 15)⟩,⟨(R Z1203 u22 22),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2401,(R Z6036 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3165 127),(R Z6736 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4348,(R Z7566 u88 88),Z512⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5283 u38 38) u102 102),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2598 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),(R Z6889 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4660 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1911,Z1911⟩,⟨(R u86 Z2792 86),(R (R Z6375 u88 88) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3575,(R Z7075 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R Z7111 u28 28) u104 104),(R u1 Z15 1)⟩,⟨(R u79 Z755 79),(R Z4748 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2025 u104 104),(R (R Z5737 u96 96) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6422 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u100 Z177 100),Z3811,(R Z7226 u82 82),(R u100 Z177 100)⟩,⟨(R Z1021 u88 88),Z4893,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2300,Z5915,Z2300,Z2300⟩,⟨(R u127 Z3049 127),Z6624,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z372,(R (R Z4096 u76 76) u106 106),Z7422,Z372⟩,⟨(R u26 Z1308 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2504 u104 104),Z6095,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u94 Z3219 94),(R Z6767 u28 28),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4502,(R Z7651 u28 28),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5440,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6219 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3380,(R (R Z6947 u28 28) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7151,(R u65 Z34 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4780,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2086,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2086,Z2086⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6472 u28 28),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R Z7264 u82 82),(R u65 Z227 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2340,(R Z5982 u28 28),Z2340,Z2340⟩,⟨(R (R Z3097 u28 28) u44 44),Z6667,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4156 u38 38) u102 102),(R (R Z7510 u28 28) u88 88),(R u1 Z426 1)⟩,⟨Z1376,Z5168,Z1376,Z1376⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),(R Z6811 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z680,(R (R Z4592 u38 38) u102 102),(R Z7753 u104 104),Z680⟩,⟨(R Z1788 u36 36),(R (R Z5478 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2695,Z6272,Z2695,Z2695⟩,⟨Z3462,Z6995,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R Z7175 u82 82),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4840 u38 38) u102 102),Z941,Z941⟩,⟨(R Z2134 u106 106),(R (R Z5813 u38 38) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),Z6555,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3976 u76 76),(R Z7291 u82 82),(R u86 Z281 86)⟩,⟨(R Z1180 u88 88),(R (R Z5007 u76 76) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2367,Z6020,Z2367,Z2367⟩,⟨Z3124,Z6713,Z3124,Z3124⟩⟩,⟨⟨Z472,Z4234,(R Z7545 u88 88),Z472⟩,⟨Z1447,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6159,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3268 63),(R Z6867 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4618 u38 38) u102 102),Z7814,(R u94 Z709 94)⟩,⟨(R u100 Z1860 100),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2750,Z6343,Z2750,Z2750⟩,⟨Z3524,(R Z7050 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R (R Z7205 u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z976,(R (R Z4873 u38 38) u102 102),Z976,Z976⟩,⟨Z2204,(R Z5843 u106 106),Z2204,Z2204⟩,⟨Z2992,Z6580,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z334 79),Z4030,(R Z7355 u104 104),(R u79 Z334 79)⟩,⟨(R u26 Z1239 26),(R (R Z5038 u76 76) u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3183,Z6745,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z519 15),Z4360,Z7601,(R u15 Z519 15)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),Z5289,(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u113 Z2622 113),(R Z6194 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1920 u102 102),(R (R Z5678 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R Z6387 u88 88),Z2806,Z2806⟩,⟨Z3591,(R Z7085 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7116 u28 28),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4757 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,(R Z5747 u96 96),Z2038,Z2038⟩,⟨Z2872,Z6438,Z2872,Z2872⟩⟩,⟨⟨(R u100 Z186 100),Z3823,(R (R Z7234 u28 28) u82 82),(R u100 Z186 100)⟩,⟨(R Z1044 u22 22),Z4898,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2304,Z5943,Z2304,Z2304⟩,⟨(R u127 Z3057 127),(R Z6632 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z380,(R Z4106 u76 76),(R Z7491 u88 88),Z380⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5145 u96 96),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2518 49),(R Z6104 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3223 94),Z6776,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z7670 u28 28) u104 104),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2680,(R Z6224 u82 82),Z2680,Z2680⟩,⟨Z3432,(R Z6956 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7156 u104 104),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2104,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z6486 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z3874,(R (R Z7272 u82 82) u104 104),Z244⟩,⟨Z1130,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1130,Z1130⟩,⟨Z2345,Z5994,Z2345,Z2345⟩,⟨(R u108 Z3105 108),Z6672,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R (R Z7524 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1388,Z5184,Z1388,Z1388⟩,⟨(R u113 Z2538 113),Z6136,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),(R Z6819 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R (R (R Z4596 u38 38) u102 102) u106 106),Z7763,Z693⟩,⟨(R u100 Z1798 100),(R Z5491 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2712 49),(R Z6295 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3488,(R Z7021 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R Z7184 u82 82),(R u1 Z89 1)⟩,⟨Z951,(R (R Z4852 u96 96) u106 106),Z951,Z951⟩,⟨Z2143,(R Z5817 u106 106),Z2143,Z2143⟩,⟨Z2966,Z6560,Z2966,Z2966⟩⟩,⟨⟨(R Z295 u102 102),Z3984,(R Z7310 u88 88),(R Z295 u102 102)⟩,⟨Z1189,(R (R Z5011 u76 76) u96 96),Z1189,Z1189⟩,⟨Z2378,Z6026,Z2378,Z2378⟩,⟨(R u63 Z3138 63),(R Z6719 u28 28),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4244,(R (R Z7550 u88 88) u104 104),(R u26 Z476 26)⟩,⟨(R Z1469 u30 30),(R Z5266 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2572 113),Z6164,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z6878,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4634,(R Z7829 u104 104),(R u94 Z713 94)⟩,⟨Z1885,(R (R Z5622 u38 38) u102 102),Z1885,Z1885⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6356 u28 28) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3542,Z7055,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R (R Z7211 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z983,Z4877,Z983,Z983⟩,⟨(R Z2214 u44 44),(R Z5851 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6592,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4038,(R Z7363 u104 104),(R u79 Z344 79)⟩,⟨Z1273,Z5058,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6063,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3199 u30 30),(R (R Z6750 u82 82) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4436 u38 38) u102 102),(R Z7615 u104 104),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5296 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6199 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4710,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1978,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1978,Z1978⟩,⟨(R u63 Z2824 63),(R Z6394 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3614,(R Z7089 u88 88),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7095 u28 28),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4733 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2001,Z2001⟩,⟨(R u127 Z2841 127),(R Z6403 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z152,Z3774,(R Z7217 u82 82),Z152⟩,⟨Z1005,(R Z4883 u106 106),Z1005,Z1005⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨(R u63 Z3019 63),(R Z6604 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z356,(R Z4056 u76 76),(R Z7401 u88 88),Z356⟩,⟨(R Z1283 u90 90),(R Z5091 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2476 u44 44),Z6072,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u94 Z3210 94),(R Z6758 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z586 u28 28),Z4458,Z7631,(R Z586 u28 28)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5308,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2652,(R (R Z6205 u82 82) u104 104),Z2652,Z2652⟩,⟨Z3353,(R Z6911 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7134,(R u65 Z26 65)⟩,⟨(R u15 Z765 15),Z4765,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5789 u38 38) u102 102) u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2883,(R Z6454 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7251 u82 82),(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R Z4906 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2327,Z5960,Z2327,Z2327⟩,⟨Z3073,(R Z6649 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4118 u76 76),(R (R Z7502 u28 28) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1363 u28 28),(R (R Z5159 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2527 113),(R Z6114 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4538 u96 96),(R Z7684 u28 28),(R u79 Z648 79)⟩,⟨(R Z1736 u36 36),(R Z5462 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2686,(R Z6232 u82 82),Z2686,Z2686⟩,⟨Z3445,Z6967,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,Z7167,(R u1 Z43 1)⟩,⟨(R Z887 u22 22),Z4810,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2121,(R (R Z5805 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6538,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z7280 u82 82),(R Z269 u38 38)⟩,⟨Z1154,(R Z4965 u76 76),Z1154,Z1154⟩,⟨Z2352,(R Z6002 u104 104),Z2352,Z2352⟩,⟨(R u108 Z3111 108),Z6700,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4210 u96 96),(R Z7530 u88 88),(R u65 Z452 65)⟩,⟨Z1429,(R Z5211 u96 96),Z1429,Z1429⟩,⟨(R u49 Z2544 49),Z6146,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),(R Z6828 u28 28),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R (R Z4604 u38 38) u102 102),(R Z7776 u104 104),Z702⟩,⟨(R u100 Z1847 100),Z5506,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2732 113),Z6312,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7040 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R (R Z7190 u28 28) u82 82),(R u1 Z101 1)⟩,⟨Z966,(R Z4857 u96 96),Z966,Z966⟩,⟨Z2154,Z5826,Z2154,Z2154⟩,⟨Z2979,Z6567,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),(R Z4008 u96 96),(R Z7320 u28 28),(R u15 Z309 15)⟩,⟨Z1200,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1200,Z1200⟩,⟨(R Z2398 u102 102),Z6032,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3162 127),Z6732,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4334 u38 38) u102 102),(R Z7563 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1480 94),(R (R Z5280 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2595 49),(R Z6174 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3293 127),(R Z6884 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z719,(R Z4652 u106 106),Z7850,Z719⟩,⟨(R Z1894 u38 38),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2783 86),(R Z6371 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3569,(R Z7068 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z7104,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2019,(R Z5731 u96 96),Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6414,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z165 u36 36),Z3799,(R Z7223 u82 82),(R Z165 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4887 u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5882,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3031 63),Z6620,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z366,(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7410 u88 88),Z366⟩,⟨(R u26 Z1296 26),Z5099,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2492 108),Z6091,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3215,(R Z6763 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4478 u38 38) u102 102),(R Z7646 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5312,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R Z6211 u82 82),Z2669,Z2669⟩,⟨Z3373,(R Z6920 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z7144,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R (R Z4775 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5793 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2906 u104 104),(R Z6460 u28 28),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R Z7256 u82 82),(R u65 Z221 65)⟩,⟨Z1075,(R Z4918 u76 76),Z1075,Z1075⟩,⟨Z2331,(R Z5974 u88 88),Z2331,Z2331⟩,⟨(R (R Z3094 u28 28) u44 44),Z6660,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4142,(R (R Z7506 u28 28) u88 88),(R u1 Z411 1)⟩,⟨Z1370,(R (R Z5163 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),(R Z6805 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4546 u96 96),Z7747,(R u79 Z659 79)⟩,⟨Z1783,(R (R Z5475 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2691,(R Z6248 u28 28),Z2691,Z2691⟩,⟨Z3456,(R Z6979 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,Z7171,(R u65 Z63 65)⟩,⟨Z938,(R (R Z4829 u38 38) u102 102),Z938,Z938⟩,⟨(R Z2130 u106 106),(R (R Z5810 u38 38) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6544 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3886,(R Z7288 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2360,Z6016,Z2360,Z2360⟩,⟨(R u108 Z3116 108),Z6707,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4226 u106 106),(R Z7538 u88 88),(R u26 Z465 26)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5243,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2548 49),Z6155,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3265 63),(R Z6863 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,(R (R Z4612 u38 38) u102 102),(R Z7802 u104 104),Z706⟩,⟨(R u100 Z1854 100),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2743 113),Z6336,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7045 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7201 u82 82),(R u65 Z115 65)⟩,⟨Z971,(R (R Z4870 u38 38) u102 102),Z971,Z971⟩,⟨(R Z2159 u44 44),Z5836,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2984 26),(R Z6574 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4024 u106 106),(R (R Z7336 u28 28) u104 104),(R u15 Z320 15)⟩,⟨(R Z1205 u22 22),(R Z5032 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),Z6738,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4352,(R Z7568 u28 28),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5284 u38 38) u102 102),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2608 49),(R Z6182 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R Z3316 u96 96),Z6891,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4664 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R (R Z5674 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u86 Z2794 86),(R (R Z6376 u88 88) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3578,Z7081,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7112 u28 28),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R Z4749 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2027 u104 104),(R Z5738 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,Z6426,Z2860,Z2860⟩⟩,⟨⟨Z179,Z3813,(R (R Z7228 u28 28) u82 82),Z179⟩,⟨(R (R Z1022 u82 82) u88 88),Z4894,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2301,Z5922,Z2301,Z2301⟩,⟨(R u127 Z3050 127),Z6626,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z374,(R Z4098 u76 76),(R Z7424 u28 28),Z374⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R Z5139 u38 38) u96 96) u102 102),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u49 Z2509 49),Z6098,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,Z6769,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4517 u38 38) u96 96) u102 102),(R (R Z7653 u28 28) u104 104),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6220 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3393,(R Z6949 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R Z7152 u104 104),Z35⟩,⟨Z811,Z4781,Z811,Z811⟩,⟨Z2089,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2089,Z2089⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6480 u28 28),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7268 u82 82),(R u65 Z233 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4933 u76 76),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2342,Z5990,Z2342,Z2342⟩,⟨Z3099,Z6668,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z434 65),Z4160,(R (R Z7511 u28 28) u88 88),(R u65 Z434 65)⟩,⟨Z1377,(R Z5173 u106 106),Z1377,Z1377⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3251 127),Z6814,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z686,(R (R (R Z4593 u38 38) u102 102) u106 106),Z7755,Z686⟩,⟨(R Z1789 u36 36),(R (R Z5479 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z6280,Z2700,Z2700⟩,⟨Z3463,Z7000,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R Z7176 u28 28) u82 82),(R u65 Z70 65)⟩,⟨Z948,(R Z4842 u106 106),Z948,Z948⟩,⟨Z2135,(R (R Z5814 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z6556,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3978,(R Z7292 u82 82),(R u86 Z285 86)⟩,⟨Z1181,(R (R Z5008 u76 76) u96 96),Z1181,Z1181⟩,⟨(R Z2369 u38 38),Z6022,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3125 63),(R Z6714 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4236,(R (R Z7546 u88 88) u104 104),(R u26 Z473 26)⟩,⟨Z1464,(R (R Z5261 u96 96) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2568 113),Z6160,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),(R Z6868 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R (R Z4620 u38 38) u102 102),(R Z7819 u104 104),Z710⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5619 u38 38) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2753,Z6346,Z2753,Z2753⟩,⟨Z3525,(R Z7051 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R (R Z7206 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z977,(R (R Z4874 u38 38) u102 102),Z977,Z977⟩,⟨Z2209,(R Z5847 u106 106),Z2209,Z2209⟩,⟨Z3002,Z6587,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),Z4032,Z7356,(R u79 Z335 79)⟩,⟨(R u26 Z1242 26),(R Z5047 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6050,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3189,Z6746,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z525 15),Z4368,Z7603,(R u15 Z525 15)⟩,⟨Z1553,(R Z5292 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R Z6195 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,Z6897,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4694,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1922 u102 102),(R (R Z5679 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6388 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,(R Z7086 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7117 u28 28),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R (R Z4759 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,(R Z5749 u96 96),Z2039,Z2039⟩,⟨Z2875,Z6440,Z2875,Z2875⟩⟩,⟨⟨(R Z188 u76 76),Z3828,(R (R Z7235 u28 28) u82 82),(R Z188 u76 76)⟩,⟨(R Z1045 u22 22),Z4900,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2312,Z5954,Z2312,Z2312⟩,⟨(R u127 Z3061 127),(R Z6640 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z390,(R Z4108 u76 76),(R (R Z7494 u88 88) u104 104),Z390⟩,⟨Z1341,(R Z5146 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2520 49),Z6106,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3224,Z6778,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4522 u96 96),(R (R Z7671 u28 28) u104 104),(R u15 Z634 15)⟩,⟨Z1712,(R (R Z5457 u96 96) u106 106),Z1712,Z1712⟩,⟨(R u100 Z2681 100),(R Z6226 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3433,(R Z6957 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7157 u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4804 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2105,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R Z6490 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3875,(R (R Z7274 u82 82) u104 104),Z247⟩,⟨Z1132,(R Z4958 u76 76),Z1132,Z1132⟩,⟨Z2347,Z5995,Z2347,Z2347⟩,⟨(R u108 Z3107 108),Z6691,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R Z7525 u88 88),(R u65 Z446 65)⟩,⟨Z1389,Z5187,Z1389,Z1389⟩,⟨(R u113 Z2540 113),Z6138,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R (R Z6822 u28 28) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4597 u38 38) u102 102),Z7765,(R Z694 u30 30)⟩,⟨(R u100 Z1800 100),(R Z5492 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2717 49),Z6298,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3489,Z7026,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R Z7185 u82 82),(R u1 Z90 1)⟩,⟨Z952,(R Z4853 u96 96),Z952,Z952⟩,⟨Z2144,(R Z5819 u106 106),Z2144,Z2144⟩,⟨Z2968,Z6562,Z2968,Z2968⟩⟩,⟨⟨Z300,Z3992,(R (R Z7313 u88 88) u104 104),Z300⟩,⟨Z1190,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1190,Z1190⟩,⟨Z2384,Z6027,Z2384,Z2384⟩,⟨(R u63 Z3140 63),Z6721,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4250,(R (R Z7551 u88 88) u104 104),(R u26 Z478 26)⟩,⟨(R Z1470 u30 30),(R Z5267 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2573 113),Z6166,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z6879,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4636,(R Z7831 u104 104),(R u94 Z714 94)⟩,⟨Z1886,(R (R Z5623 u38 38) u102 102),Z1886,Z1886⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6362 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3546,Z7058,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R (R Z7212 u82 82) u88 88),Z139⟩,⟨Z986,Z4878,Z986,Z986⟩,⟨(R u108 Z2217 108),Z5853,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6595,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4040,Z7376,(R u79 Z346 79)⟩,⟨Z1274,(R (R Z5064 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2454,Z6064,Z2454,Z2454⟩,⟨(R Z3200 u30 30),(R Z6751 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4444 u106 106),(R Z7617 u104 104),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5297 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6200 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R (R Z6903 u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4712,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1980,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1980,Z1980⟩,⟨(R u63 Z2826 63),(R Z6395 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R Z7091 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7097,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4734 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z6410,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z158,Z3793,(R Z7218 u82 82),Z158⟩,⟨Z1006,(R Z4884 u106 106),Z1006,Z1006⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5864,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3023 63),Z6608,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z359,(R Z4064 u76 76),(R (R Z7404 u88 88) u104 104),Z359⟩,⟨(R Z1285 u90 90),(R (R Z5093 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2477 u44 44),Z6079,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3212 94),(R Z6760 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z587 u44 44),Z4460,Z7632,(R Z587 u44 44)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5309,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2658,(R (R Z6206 u82 82) u104 104),Z2658,Z2658⟩,⟨Z3357,(R Z6913 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,Z7136,(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z4766,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5790 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2884,(R Z6455 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R Z7253 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),(R (R Z4910 u76 76) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2328,(R Z5962 u82 82),Z2328,Z2328⟩,⟨Z3082,(R Z6650 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4120 u76 76),(R (R Z7503 u28 28) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1364 u28 28),(R (R Z5160 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2528 113),(R Z6115 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z6802 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4540 u96 96),(R Z7685 u28 28),(R u79 Z656 79)⟩,⟨(R Z1737 u38 38),(R Z5463 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2687 100),Z6242,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3451,Z6969,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z7168,(R u1 Z44 1)⟩,⟨Z917,Z4811,Z917,Z917⟩,⟨Z2122,(R (R Z5806 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z6539,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3882,(R Z7281 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1155,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1155,Z1155⟩,⟨Z2354,Z6007,Z2354,Z2354⟩,⟨Z3112,Z6703,Z3112,Z3112⟩⟩,⟨⟨Z455,(R (R Z4218 u38 38) u102 102),(R (R Z7532 u88 88) u104 104),Z455⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5213 u38 38) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6147,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3261 127),(R Z6841 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4606 u38 38) u102 102),(R Z7781 u104 104),(R u94 Z703 94)⟩,⟨(R u100 Z1848 100),Z5507,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2733 113),Z6318,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R (R Z7041 u28 28) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R Z7194 u82 82),(R u1 Z102 1)⟩,⟨Z967,(R Z4858 u96 96),Z967,Z967⟩,⟨Z2155,Z5827,Z2155,Z2155⟩,⟨(R u26 Z2980 26),Z6568,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4014 u38 38) u102 102),(R Z7325 u104 104),(R u15 Z315 15)⟩,⟨Z1201,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1201,Z1201⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6034 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3163 127),(R Z6734 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4336 u38 38) u102 102),(R Z7564 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1482 94),(R (R Z5281 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2596 49),(R (R Z6177 u82 82) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3295 127),(R Z6887 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4656 u106 106),Z7851,(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),(R Z5660 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2788 86),(R Z6372 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3572,Z7069,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7105,(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z4744 u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2022,(R (R Z5735 u96 96) u106 106),Z2022,Z2022⟩,⟨(R u127 Z2852 127),Z6416,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z173,Z3800,(R Z7224 u82 82),Z173⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4888 u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z5887 u82 82),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u63 Z3037 63),Z6622,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z369,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7411 u28 28),Z369⟩,⟨(R u26 Z1297 26),Z5100,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2493 108),Z6092,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u94 Z3216 94),(R Z6765 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4480 u38 38) u102 102),(R Z7648 u28 28),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6212 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3375,(R Z6932 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R Z7145 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z4776,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,(R (R Z5794 u38 38) u102 102),Z2083,Z2083⟩,⟨(R Z2907 u88 88),(R (R Z6466 u28 28) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R (R Z7258 u82 82) u104 104),(R u65 Z225 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z4922 u76 76),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2338,(R Z5975 u88 88),Z2338,Z2338⟩,⟨(R (R Z3095 u28 28) u44 44),Z6663,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4146 u96 96),(R (R Z7508 u28 28) u88 88),(R u1 Z415 1)⟩,⟨Z1371,(R (R Z5164 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u113 Z2532 113),(R Z6122 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),(R Z6806 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4550 u96 96),(R Z7748 u104 104),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),(R (R Z5476 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2692 100),Z6256,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3458,(R Z6981 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z7172,(R u65 Z65 65)⟩,⟨Z939,Z4835,Z939,Z939⟩,⟨(R Z2131 u106 106),(R (R Z5811 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),Z6547,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,(R Z3931 u96 96),(R Z7289 u82 82),Z275⟩,⟨(R Z1177 u88 88),(R (R Z5004 u76 76) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,Z6018,Z2361,Z2361⟩,⟨(R u108 Z3117 108),Z6708,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4228 u106 106),(R (R Z7539 u88 88) u104 104),(R u26 Z469 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5249 u38 38) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2549 49),Z6156,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),(R Z6865 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4614 u38 38) u102 102),Z7804,(R u94 Z707 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5605 u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2744 113),Z6339,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3519,(R (R Z7046 u82 82) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R (R Z7202 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z973,(R (R Z4871 u38 38) u102 102),Z973,Z973⟩,⟨Z2189,(R Z5838 u106 106),Z2189,Z2189⟩,⟨(R u26 Z2985 26),Z6578,(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4026,(R Z7340 u28 28),(R u79 Z328 79)⟩,⟨Z1235,(R (R Z5036 u76 76) u106 106),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,Z6742,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),Z4354,(R Z7574 u28 28),(R u15 Z517 15)⟩,⟨(R u94 Z1536 94),(R Z5285 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2610 49),(R (R Z6186 u28 28) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1918 u102 102),(R (R Z5676 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2797 86),(R Z6379 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3579,(R Z7082 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7114 u28 28),(R u65 Z19 65)⟩,⟨Z758,Z4751,Z758,Z758⟩,⟨(R Z2028 u104 104),(R Z5740 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2866,Z6434,Z2866,Z2866⟩⟩,⟨⟨(R u100 Z180 100),Z3816,(R (R Z7229 u28 28) u82 82),(R u100 Z180 100)⟩,⟨Z1023,Z4895,Z1023,Z1023⟩,⟨Z2302,Z5930,Z2302,Z2302⟩,⟨(R u127 Z3051 127),Z6628,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z377,(R Z4100 u76 76),(R Z7433 u28 28),Z377⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R Z5141 u96 96) u106 106),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u49 Z2510 49),(R Z6102 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3221 94),(R Z6772 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4518 u38 38) u96 96) u102 102),(R (R Z7667 u28 28) u104 104),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5445 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R Z6222 u82 82),Z2678,Z2678⟩,⟨Z3395,(R (R Z6952 u88 88) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R Z7154 u104 104),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4782,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2095,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2095,Z2095⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6482 u28 28),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R Z7269 u82 82),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4934 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2343,Z5991,Z2343,Z2343⟩,⟨(R u108 Z3100 108),Z6669,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4170,(R Z7522 u88 88),(R u65 Z437 65)⟩,⟨Z1381,(R Z5175 u106 106),Z1381,Z1381⟩,⟨(R u113 Z2536 113),Z6132,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),Z6815,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R (R (R Z4594 u38 38) u102 102) u106 106),Z7756,Z689⟩,⟨(R u100 Z1796 100),(R (R Z5480 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6290,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z7018 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3718,(R Z7178 u82 82),(R Z87 u82 82)⟩,⟨Z949,Z4845,Z949,Z949⟩,⟨Z2141,(R (R Z5815 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2961,Z6558,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z287 86),Z3980,(R Z7307 u88 88),(R u86 Z287 86)⟩,⟨Z1187,(R (R Z5009 u76 76) u96 96),Z1187,Z1187⟩,⟨(R Z2370 u38 38),Z6023,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3127 63),(R Z6717 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z474,Z4238,(R (R Z7548 u88 88) u104 104),Z474⟩,⟨Z1465,(R Z5264 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2569 113),Z6162,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z6872,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4624 u106 106),(R Z7820 u104 104),(R u94 Z711 94)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5620 u38 38) u102 102),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2755,(R Z6350 u88 88),Z2755,Z2755⟩,⟨Z3536,(R Z7052 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R (R Z7207 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z980,(R (R Z4875 u38 38) u102 102),Z980,Z980⟩,⟨(R Z2210 u44 44),(R Z5848 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3012 u106 106),Z6588,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4034,Z7359,(R u79 Z340 79)⟩,⟨Z1251,(R Z5051 u76 76),Z1251,Z1251⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6054 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,Z6747,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R Z4426 u96 96),Z7604,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5294 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6196 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z739 15),Z4696,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,Z5693,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6390 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R Z7087 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7130 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R Z4761 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,(R Z5750 u96 96),Z2040,Z2040⟩,⟨Z2877,Z6442,Z2877,Z2877⟩⟩,⟨⟨Z194,Z3829,(R (R Z7236 u28 28) u82 82),Z194⟩,⟨(R Z1046 u22 22),Z4901,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2318,Z5955,Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R Z6642 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4110 u76 76),(R Z7498 u88 88),(R Z400 u88 88)⟩,⟨Z1355,(R Z5147 u96 96),Z1355,Z1355⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R Z6793 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z643,(R Z4530 u96 96),(R (R Z7672 u28 28) u104 104),Z643⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5458 u96 96),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2683 100),(R Z6227 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3434,(R Z6958 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,Z7159,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,(R (R Z5802 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u49 Z2927 49),Z6534,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z249,Z3878,(R (R Z7275 u82 82) u104 104),Z249⟩,⟨Z1142,(R Z4962 u76 76),Z1142,Z1142⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨Z3108,Z6692,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R Z7527 u88 88),(R u65 Z447 65)⟩,⟨Z1390,Z5190,Z1390,Z1390⟩,⟨Z2541,Z6140,Z2541,Z2541⟩,⟨(R u127 Z3256 127),(R Z6823 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4598 u38 38) u102 102),Z7766,(R Z695 u30 30)⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6302 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,(R Z7037 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z7187 u82 82),(R u1 Z91 1)⟩,⟨Z961,(R Z4854 u96 96),Z961,Z961⟩,⟨Z2145,(R Z5820 u106 106),Z2145,Z2145⟩,⟨(R u26 Z2972 26),Z6563,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z302 15),Z3998,(R Z7317 u88 88),(R u15 Z302 15)⟩,⟨Z1191,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z1191,Z1191⟩,⟨Z2390,Z6028,Z2390,Z2390⟩,⟨(R u127 Z3151 127),Z6727,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4320,(R Z7553 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),(R (R Z5277 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2575 113),Z6168,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),Z6880,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z715,Z4638,(R Z7832 u104 104),Z715⟩,⟨Z1887,(R (R Z5624 u38 38) u102 102),Z1887,Z1887⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6363 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3547,(R Z7061 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R (R Z7213 u82 82) u88 88),Z141⟩,⟨Z989,Z4879,Z989,Z989⟩,⟨(R u108 Z2218 108),Z5855,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6598,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z349,Z4042,(R Z7380 u104 104),Z349⟩,⟨Z1277,(R Z5066 u106 106),Z1277,Z1277⟩,⟨Z2468,Z6067,Z2468,Z2468⟩,⟨(R Z3201 u30 30),(R (R Z6752 u28 28) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4448,Z7627,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5299,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6202 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,(R (R Z6905 u28 28) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),Z4714,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1983,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1983,Z1983⟩,⟨(R u127 Z2834 127),(R Z6398 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,(R Z7092 u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7098,(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R Z4736 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2003,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2003,Z2003⟩,⟨(R u127 Z2847 127),Z6411,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z163 u36 36),Z3794,(R Z7219 u82 82),(R Z163 u36 36)⟩,⟨Z1016,(R Z4885 u106 106),Z1016,Z1016⟩,⟨(R u108 Z2274 108),Z5869,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3024 63),Z6616,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z364,(R Z4072 u76 76),(R Z7408 u88 88),Z364⟩,⟨(R Z1286 u90 90),Z5096,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2478,Z6087,Z2478,Z2478⟩,⟨(R u94 Z3213 94),(R Z6761 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4470 u96 96),(R Z7643 u28 28),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1630 u30 30),Z5310,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2665,(R (R Z6207 u82 82) u104 104),Z2665,Z2665⟩,⟨Z3359,(R Z6914 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,Z7139,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4769,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2054 u38 38),(R (R Z5791 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2886,(R Z6456 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z212 1),Z3858,(R Z7254 u82 82),(R u1 Z212 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2329,(R Z5963 u82 82),Z2329,Z2329⟩,⟨(R Z3092 u44 44),(R Z6652 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4122,(R (R Z7504 u28 28) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1366 u28 28),(R (R Z5161 u38 38) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2529 113),(R Z6116 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),(R Z6803 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4542 u96 96),(R Z7734 u104 104),(R u79 Z657 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5473 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u100 Z2689 100),Z6244,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3452,(R Z6972 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z7169,(R u1 Z45 1)⟩,⟨Z922,Z4812,Z922,Z922⟩,⟨Z2125,(R (R Z5807 u38 38) u102 102),Z2125,Z2125⟩,⟨(R u113 Z2946 113),Z6540,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3883,(R Z7282 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,(R (R Z4991 u76 76) u96 96),Z1167,Z1167⟩,⟨Z2355,Z6008,Z2355,Z2355⟩,⟨(R u108 Z3113 108),Z6704,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z459,(R (R Z4220 u38 38) u102 102),(R Z7536 u88 88),Z459⟩,⟨(R (R Z1442 u90 90) u96 96),Z5219,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),Z6148,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),Z6842,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,(R (R Z4608 u38 38) u102 102),Z7786,Z704⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5508,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2738 113),(R Z6322 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R Z7043 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R (R Z7195 u82 82) u104 104),(R u1 Z103 1)⟩,⟨Z969,(R (R Z4868 u38 38) u102 102),Z969,Z969⟩,⟨Z2156,Z5833,Z2156,Z2156⟩,⟨(R u26 Z2981 26),Z6571,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4016 u38 38) u102 102),Z7331,(R u15 Z317 15)⟩,⟨Z1202,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1202,Z1202⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6035 u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3164 127),Z6735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4344 u106 106),(R Z7565 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1499,(R (R Z5282 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z6888,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4658 u106 106),Z7852,(R u15 Z727 15)⟩,⟨Z1897,(R Z5661 u96 96),Z1897,Z1897⟩,⟨Z2790,(R (R Z6374 u88 88) u104 104),Z2790,Z2790⟩,⟨Z3574,(R Z7070 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7108 u28 28),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4747 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2024 u104 104),(R (R Z5736 u96 96) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6418,Z2855,Z2855⟩⟩,⟨⟨(R u100 Z174 100),Z3810,(R Z7225 u82 82),(R u100 Z174 100)⟩,⟨(R Z1020 u82 82),Z4891,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2295,Z5914,Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z6623,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z370,(R Z4092 u76 76),(R Z7416 u104 104),Z370⟩,⟨(R u26 Z1298 26),(R (R Z5118 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2499 108),Z6094,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u94 Z3218 94),Z6766,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z618,Z4498,(R Z7650 u28 28),Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5434 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6218 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3378,(R Z6946 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7146,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z4777 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2084,(R (R Z5795 u38 38) u102 102),Z2084,Z2084⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6468 u28 28) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7261 u82 82),(R u65 Z226 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z4926 u76 76) u96 96),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨(R (R Z3096 u28 28) u44 44),Z6664,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4154 u38 38) u102 102),(R (R Z7509 u28 28) u88 88),(R u1 Z424 1)⟩,⟨Z1375,Z5166,Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R Z6123 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),Z6808,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R Z4590 u38 38) u102 102),(R Z7751 u104 104),Z671⟩,⟨(R Z1787 u36 36),(R (R Z5477 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2693 100),Z6264,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3460,(R Z6994 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R Z7174 u82 82) u88 88),(R u65 Z66 65)⟩,⟨Z940,(R Z4838 u96 96),Z940,Z940⟩,⟨(R Z2133 u106 106),(R (R Z5812 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),Z6548,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3959,(R Z7290 u82 82),(R u86 Z276 86)⟩,⟨(R Z1179 u88 88),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3119,Z6710,Z3119,Z3119⟩⟩,⟨⟨(R u26 Z471 26),Z4232,(R Z7543 u88 88),(R u26 Z471 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5254,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6158,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3267 63),(R Z6866 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,(R (R Z4616 u38 38) u102 102),Z7807,Z708⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5606 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2745 113),Z6342,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,(R Z7047 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R (R (R Z7203 u28 28) u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z974,(R (R Z4872 u38 38) u102 102),Z974,Z974⟩,⟨Z2203,(R Z5841 u106 106),Z2203,Z2203⟩,⟨Z2986,Z6579,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R Z7342 u28 28),(R u79 Z331 79)⟩,⟨(R u26 Z1236 26),(R (R Z5037 u76 76) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6047 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,Z6744,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4356,Z7596,(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5288,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2621 113),(R (R Z6188 u28 28) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,(R Z6894 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1919 u102 102),(R (R Z5677 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6380 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3589,(R (R Z7083 u28 28) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7115 u28 28),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4753,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R Z5743 u96 96),Z2029,Z2029⟩,⟨Z2871,Z6436,Z2871,Z2871⟩⟩,⟨⟨(R u100 Z183 100),Z3817,(R (R (R Z7231 u28 28) u82 82) u104 104),(R u100 Z183 100)⟩,⟨Z1038,Z4897,Z1038,Z1038⟩,⟨Z2303,Z5939,Z2303,Z2303⟩,⟨(R u127 Z3056 127),(R Z6630 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z378,(R Z4104 u76 76),(R (R Z7489 u28 28) u88 88),Z378⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5144 u96 96),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2514 49),(R Z6103 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3222 94),Z6775,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R (R Z7669 u28 28) u104 104),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5451,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2679 100),(R Z6223 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3397,(R Z6955 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R Z7155 u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4800,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2096,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2096,Z2096⟩,⟨Z2912,(R Z6484 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R Z7271 u82 82),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z4955 u76 76) u96 96),Z1129,Z1129⟩,⟨Z2344,Z5992,Z2344,Z2344⟩,⟨Z3101,Z6670,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R Z7523 u88 88),(R u65 Z440 65)⟩,⟨Z1382,Z5180,Z1382,Z1382⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z6817,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4595 u38 38) u102 102) u106 106),Z7758,(R Z692 u30 30)⟩,⟨(R u100 Z1797 100),(R Z5490 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),Z6292,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R Z7020 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R Z7181 u82 82) u104 104),Z88⟩,⟨Z950,(R (R (R Z4850 u38 38) u96 96) u102 102),Z950,Z950⟩,⟨Z2142,(R (R Z5816 u38 38) u102 102),Z2142,Z2142⟩,⟨Z2965,Z6559,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z290 86),Z3982,(R (R Z7308 u28 28) u88 88),(R u86 Z290 86)⟩,⟨Z1188,(R (R Z5010 u76 76) u96 96),Z1188,Z1188⟩,⟨Z2377,Z6024,Z2377,Z2377⟩,⟨(R u63 Z3128 63),Z6718,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4242,(R (R Z7549 u88 88) u104 104),(R u26 Z475 26)⟩,⟨(R Z1468 u30 30),(R Z5265 u96 96),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2570 113),Z6163,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),Z6873,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,Z4628,(R Z7822 u104 104),Z712⟩,⟨Z1871,(R (R Z5621 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R (R Z6354 u28 28) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3539,(R Z7054 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z982,(R Z4876 u106 106),Z982,Z982⟩,⟨(R Z2212 u44 44),(R Z5849 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3013 u90 90),Z6591,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4036,Z7361,(R u79 Z343 79)⟩,⟨Z1254,(R Z5054 u76 76),Z1254,Z1254⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6062,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R Z6748 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4434 u38 38) u102 102),Z7611,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5295 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6198 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4706,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R Z6391 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3613,(R (R Z7088 u88 88) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z7131,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z4763,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2050,(R Z5751 u96 96),Z2050,Z2050⟩,⟨Z2878,Z6446,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R (R Z7237 u28 28) u82 82),(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),Z4902,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2319,Z5956,Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z6644 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4112 u76 76),(R Z7499 u88 88),(R Z401 u104 104)⟩,⟨Z1356,(R (R Z5157 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R (R Z6794 u28 28) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4534 u96 96),(R Z7674 u28 28),(R u79 Z645 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5460 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2684,(R Z6230 u82 82),Z2684,Z2684⟩,⟨Z3437,(R Z6959 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7160,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4807,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,(R (R Z5803 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u49 Z2930 49),Z6535,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,Z3879,(R (R Z7277 u82 82) u104 104),Z258⟩,⟨Z1150,(R Z4963 u76 76),Z1150,Z1150⟩,⟨Z2349,Z5999,Z2349,Z2349⟩,⟨(R u108 Z3109 108),Z6695,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4196,(R Z7528 u88 88),(R u65 Z449 65)⟩,⟨Z1392,Z5209,Z1392,Z1392⟩,⟨(R u49 Z2542 49),(R Z6142 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R Z6825 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4600 u38 38) u102 102),Z7767,(R Z696 u30 30)⟩,⟨Z1817,Z5503,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6310,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R Z7038 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R Z7188 u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z964,(R Z4855 u96 96),Z964,Z964⟩,⟨Z2146,(R Z5822 u106 106),Z2146,Z2146⟩,⟨Z2977,Z6564,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z305 15),Z4002,(R Z7318 u88 88),(R u15 Z305 15)⟩,⟨Z1192,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1192,Z1192⟩,⟨(R (R Z2395 u102 102) u106 106),Z6030,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3152 127),Z6730,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4324,(R Z7556 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1478 94),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2593 u82 82),(R Z6170 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3291 127),Z6881,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4640,Z7839,(R u94 Z716 94)⟩,⟨(R Z1892 u38 38),(R Z5634 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6367 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z146,Z3769,(R (R Z7214 u82 82) u88 88),Z146⟩,⟨(R Z992 u28 28),Z4880,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 Z2219 108),Z5857,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6599,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z353,Z4046,Z7387,Z353⟩,⟨Z1280,Z5069,Z1280,Z1280⟩,⟨Z2469,Z6068,Z2469,Z2469⟩,⟨(R Z3203 u30 30),(R Z6754 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,Z7628,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5303,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6203 u82 82),Z2645,Z2645⟩,⟨Z3351,(R Z6907 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),Z4718,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1984,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1984,Z1984⟩,⟨(R u127 Z2837 127),(R Z6399 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3617,(R Z7093 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31503 ok31503)
