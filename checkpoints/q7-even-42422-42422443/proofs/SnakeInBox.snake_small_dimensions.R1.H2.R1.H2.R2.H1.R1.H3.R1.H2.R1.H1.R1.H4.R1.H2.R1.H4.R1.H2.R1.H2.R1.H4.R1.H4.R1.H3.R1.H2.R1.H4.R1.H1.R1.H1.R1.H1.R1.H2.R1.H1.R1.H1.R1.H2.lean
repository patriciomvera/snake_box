import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 6641512492847125954576) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 13691191336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 122610311331932) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379382255801213173892) (lf 810737553325326360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856059404) (lf 819738698689347608) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 999912930287337614) (lf 1080981565829988396) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056315) (lf 120957419880486) (lf 2056315) (lf 2056315))) (node (node (lf 9731956873) (lf 95668450738220) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 112160387563544) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 112162669264954) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 13556645962) (lf 1056889) (lf 1056889))) (node (node (lf 12416393353) (lf 112162669617210) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 981894680399265820) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443580645) (lf 12818939916) (lf 16443580645) (lf 16443580645)) (node (lf 3473723) (lf 1044936275599753272) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 109960826781712) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 1135002771930857516) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679219) (lf 134149546344456) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 981891931351760920) (lf 13624270987) (lf 13624270987)) (node (lf 16107552912) (lf 109961363685400) (lf 16107552912) (lf 16107552912)) (node (lf 14430134419) (lf 900819993112264756) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 101167015591986) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 119857706909740) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 109961632088092) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766861) (lf 113257751363648) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178765) (lf 15570108504) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 119857706909760) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665309) (lf 98959536521256) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577781959) (lf 13154902084) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 1098981670956695612) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 819734301314039824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221707) (lf 100063611633708) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724918087124272316468) (lf 108861046964236) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 112709673787525) (lf 112161126055964) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816619585683) (lf 7896017195049270280216) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184259268) (lf 963882482523619380) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153060609606975708) (lf 12348751928) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1286277) (lf 981880387217866798) (lf 1286277) (lf 1286277)) (node (lf 66524816023577) (lf 981870486713892892) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337443753328672) (lf 1135020369217814606) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3473695) (lf 6936804527508742930474) (lf 3473695) (lf 3473695))) (node (node (lf 12684894365) (lf 131954818703472) (lf 12684894365) (lf 12684894365)) (node (lf 1564847) (lf 109963242799144) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 1564780) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 1099005860212703312) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541666164743) (lf 109964250185744) (lf 22541666164743) (lf 22541666164743)) (node (lf 90068884532267569981440010) (lf 1080976070419546128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 13691846700) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880247) (lf 8560117989505461846028) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 4295295011) (lf 13892722831) (lf 13892722831)) (node (lf 12416622771) (lf 963853888912883736) (lf 12416622771) (lf 12416622771)) (node (lf 5973401625) (lf 1080973873946427446) (lf 5973401625) (lf 5973401625)) (node (lf 2056439) (lf 111063828348996) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 837769597188259894) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 837755296893321244) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 1080981572004216918) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 8117414170323392626744) (lf 3506479) (lf 3506479))) (node (node (lf 10551816850932691550222) (lf 113260637388878) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 178127595151426) (lf 117653516058664) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429734148749317144620) (lf 1004418178778546244) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375457)))) (node (node (node (node (lf 548869) (lf 3342701) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 918817896531165200) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 1135020364117164072) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722695761) (lf 97865662087176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 900803498022609028) (lf 837759151089598488) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026049810471) (lf 112160386908184) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 119854821228588) (lf 7583965263) (lf 7583965263)) (node (lf 8255266907) (lf 97867943788586) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805715081) (lf 100066497314860) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 927825094175735832) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 9298239979323086733370) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056833) (lf 127556905664586) (lf 1056833) (lf 1056833))) (node (node (lf 3959660571) (lf 102265521111098) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 927853683893977116) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 14966636582) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 9003002001051137835064) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 79172890591248) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 109963242799148) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 828737104132898824) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 1135014318682636312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 981868287690637336) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 9297996781644673400884) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329235005) (lf 111062620389426) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147957907) (lf 13087211564) (lf 12147957907) (lf 12147957907)) (node (lf 66524816023607) (lf 1080949679992406044) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832738461) (lf 1135039055815114816) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 14764834908) (lf 3375377) (lf 3375377))) (node (node (lf 10478020867438799962124) (lf 10939727936) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916332548252) (lf 13422133288) (lf 103916332548252) (lf 103916332548252)) (node (lf 1908841) (lf 13557555274) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 990895279363031100) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 109960826978320) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206509461643) (lf 112162668757036) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662517) (lf 120955675049996) (lf 16443662517) (lf 16443662517))) (node (node (lf 7526974222789667537028) (lf 981874339434151964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929061901273753084066) (lf 9297969744653746339864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713788998) (lf 927840487338524724) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1139548161054572732) (lf 134152767569976) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 783712101364776988) (lf 12416630964) (lf 12416630964)) (node (lf 876645) (lf 1135024767264325718) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 828755795830571050) (lf 3326247) (lf 3326247))) (node (node (lf 12684861581) (lf 113263389204558) (lf 12684861581) (lf 12684861581)) (node (lf 11806492703664705601568) (lf 109963377033256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 122606687453222) (lf 7315742763) (lf 7315742763)) (node (lf 3342675) (lf 134148204101720) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740061023700435124228) (lf 963877532305375248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022219) (lf 1080943083460100112) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 131954818023468) (lf 1695823) (lf 1695823)) (node (lf 1112522164304265398) (lf 1044912086343876620) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892706439) (lf 13423108136) (lf 13892706439) (lf 13892706439)) (node (lf 16443154611) (lf 1134990677303099416) (lf 16443154611) (lf 16443154611)) (node (lf 1794139) (lf 927841586850152502) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 120959433146436) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846089) (lf 112162401181750) (lf 48932092846089) (lf 48932092846089)) (node (lf 102816351084699) (lf 8855274910680699322396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1135026966556016730) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 882806687403638840) (lf 3309875) (lf 3309875))) (node (node (lf 1564833) (lf 981902379597906006) (lf 1564833) (lf 1564833)) (node (lf 13758963909) (lf 138546787123240) (lf 13758963909) (lf 13758963909)) (node (lf 1957999) (lf 122608834936902) (lf 1957999) (lf 1957999)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 270353) (lf 684626316250775568) (lf 270353) (lf 270353)) (node (lf 127007486173319) (lf 1135026961187029032) (lf 127007486173319) (lf 127007486173319)) (node (lf 13577380161132323209296) (lf 108860778528776) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2885787659) (lf 109962102767640) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 1080947480969150488) (lf 11745452175) (lf 11745452175)) (node (lf 1513271052884099088) (lf 138546787581996) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980599003) (lf 108863060230186) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570256915) (lf 13423108140) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 8855419023669752184856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 119860189937728) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 720976) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 13423108160) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 112160655999004) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798631) (lf 12819251250) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 8117450201319434911804) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 109960826814480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 981883680853491756) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 74774039101448) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652990688889487364) (lf 810737553593761820) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92487031301390908245950482) (lf 783709902341521432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810643) (lf 1135006070465888308) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 11946262578) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1482899) (lf 837765199141748782) (lf 1482899) (lf 1482899)) (node (lf 35737953542185) (lf 810733698323677212) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827035) (lf 119860459274330) (lf 1827035) (lf 1827035)) (node (lf 3375385) (lf 16375513196) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020038606860) (lf 13691846819) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1135011022429913244) (lf 131948911886376) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282196222757368004648) (lf 14094426194) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359055) (lf 107759387934788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 89619861700624) (lf 13355786375) (lf 13355786375)) (node (lf 1333122667058085896) (lf 927851484065415184) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8634058123378647646346) (lf 1135009369000722476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443547829) (lf 6789149493632830849036) (lf 16443547829) (lf 16443547829))) (node (node (lf 918820095555379332) (lf 1134996726765027356) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482805) (lf 7600878297068635340824) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1135006070466347060) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 12617121852) (lf 1007727) (lf 1007727))) (node (node (lf 10268893331) (lf 837768497676632116) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 810733699129049116) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 131954818089072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 846770194340085802) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615939724) (lf 131955086876784) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 102258876825640) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187)) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 1135014318145765392) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 702645109048705048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806791) (lf 117661435084844) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528306077753) (lf 97867675353126) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 117658683621416) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443220149) (lf 981894680130830360) (lf 16443220149) (lf 16443220149)) (node (lf 12765561280206010400794) (lf 927843783054721082) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1958079) (lf 111063962566726) (lf 1958079) (lf 1958079))) (node (node (lf 10330573028832560988168) (lf 100066497855542) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150620029082) (lf 112160655540252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1080981566367072342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 891813887195267128) (lf 3424565) (lf 3424565))) (node (node (lf 1564827) (lf 1080983768276009050) (lf 1564827) (lf 1564827)) (node (lf 13490495621) (lf 119860189937704) (lf 13490495621) (lf 13490495621)) (node (lf 7449731119) (lf 122609103372362) (lf 7449731119) (lf 7449731119)) (lf 3228003)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 10805780625) (lf 900805697044971536) (lf 10805780625) (lf 10805780625)) (node (lf 8486466154191170060422) (lf 95661806960684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140753663541480) (lf 9127526408) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403029131) (lf 927831143637172248) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 810731499300421656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512451469747699730) (lf 112163609231406) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 120957688315946) (lf 16846250203) (lf 16846250203))) (node (node (lf 1466515) (lf 113260637044780) (lf 1466515) (lf 1466515)) (node (lf 9076653868811560468630) (lf 1134990677303558168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846287716380) (lf 113263388508224) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3178761) (lf 16375513168) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 113260637044800) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 1080949680529866780) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257863) (lf 12616982588) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 909830486070214716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 79172890624016) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 100059853537324) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867123) (lf 97865930522636) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321394720907) (lf 878304192388087836) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617462112403) (lf 810731500105793560) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482309) (lf 981894682009878580) (lf 16443482309) (lf 16443482309)) (node (lf 141304224719069) (lf 108863999754296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12147957893) (lf 112161864310830) (lf 12147957893) (lf 12147957893)) (node (lf 66524279119913) (lf 109961632120860) (lf 66524279119913) (lf 66524279119913)) (node (lf 8657805393) (lf 963883583377424462) (lf 8657805393) (lf 8657805393)) (node (lf 3391773) (lf 8560118003799113007142) (lf 3391773) (lf 3391773))) (node (node (lf 14832345243) (lf 117661167280214) (lf 14832345243) (lf 14832345243)) (node (lf 516151) (lf 112161863352360) (lf 516151) (lf 516151)) (node (lf 1080992019110461640) (lf 14765514844) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178833) (lf 134148203937872) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 13355901063) (lf 13355901063)) (node (lf 32438747504683) (lf 1135017066924834832) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849485) (lf 117653516058668) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 7305739392490930634764) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 107214463729704) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 837753101628162072) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 100063611715638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 127555966140476) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 981883685752750132) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 810733702887145500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 981897982155374670) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 1044928579018358826) (lf 3506477) (lf 3506477))) (node (node (lf 516129) (lf 138552156905596) (lf 516129) (lf 516129)) (node (lf 1630403) (lf 1135009369000722472) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 990896933999181884) (lf 62129722662957) (lf 62129722662957)) (lf 3490139))) (node (node (node (lf 110510650499205) (lf 89620398571544) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964941) (lf 702645112806801432) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920480632667160590) (lf 138552156323884) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 113643749955258445950812216) (lf 108862791794726) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035389081661512728588) (lf 10939727912) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 927853683625541656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 927851486883987514) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 120959567364166) (lf 8658067569) (lf 8658067569))) (node (node (lf 12416393367) (lf 102265520652346) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026805) (lf 1134992876326354972) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 9127321608) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 1044936275599687736) (lf 3424567) (lf 3424567))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 113263388508200) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 122609640243282) (lf 16175194287) (lf 16175194287)) (lf 3260777))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 2214830097) (lf 6715299469142098378768) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 138552156323880) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040714415) (lf 76974940848136) (lf 16040714415) (lf 16040714415))) (node (node (lf 900799099506311300) (lf 878300893584719896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351139265865949196) (lf 837753097467265048) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1071978770998050958) (lf 117655797940268) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615731) (lf 127554489745446) (lf 8389615731) (lf 8389615731))) (node (node (lf 88520417976457) (lf 107214061027372) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 1135019266484961304) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 1135019268766662714) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034753) (lf 115462277578826) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715631349897) (lf 927843788759089210) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504349) (lf 1080973872201596956) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241477) (lf 14966423564) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 101162318233656) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 112159850037264) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 819754091852234796) (lf 128106595131529) (lf 128106595131529)) (node (lf 7718199347) (lf 6789149491433807593480) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 1080971123154092056) (lf 11476885643) (lf 11476885643)) (node (lf 16107552912) (lf 112160386940952) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 819754096281436212) (lf 16309248211) (lf 16309248211)) (node (lf 68727732019261) (lf 103366038880306) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 131952334995500) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 112160655343644) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733389981) (lf 117655797940288) (lf 121510733389981) (lf 121510733389981)) (node (lf 3244301) (lf 884824) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 119859854393408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021045) (lf 100059182366760) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781927) (lf 14966882372) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 990895278289256508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 900819990696345616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243915) (lf 1135007169977434156) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724936101522781798452) (lf 111060070252556) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112710479126669) (lf 927831143905607708) (lf 112710479126669) (lf 112710479126669)) (node (lf 133603213631667) (lf 8043591147639215128600) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 981896881033134132) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975676) (lf 120958627840056) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1482909) (lf 1080959579020197934) (lf 1482909) (lf 1482909)) (node (lf 66524279021593) (lf 1080949679992438812) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585337443753263136) (lf 981902379933450326) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3490079) (lf 7231952432688632627242) (lf 3490079) (lf 3490079))) (node (node (lf 14832378013) (lf 13423108216) (lf 14832378013) (lf 14832378013)) (node (lf 11806208975238779568160) (lf 112162266054696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 1826924) (lf 7449976939) (lf 7449976939)) (node (lf 3162451) (lf 134148204101712) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541666164741) (lf 112161125957648) (lf 22541666164741) (lf 22541666164741)) (node (lf 102816082649227) (lf 112159850692624) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960038027404) (lf 113263120072748) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577781975) (lf 828739304498331660) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 10939269160) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 981868287690801176) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426882073) (lf 109963377573942) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056431) (lf 13153992772) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 100066497396790) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 900822190524940316) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 117661435363414) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 8560136028093227171896) (lf 3522863) (lf 3522863))) (node (node (lf 1319067) (lf 113262784872526) (lf 1319067) (lf 1319067)) (node (lf 178125514752004) (lf 119852807749672) (lf 178125514752004) (lf 178125514752004)) (node (lf 13429788193594314407980) (lf 122608700555332) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408225)))) (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 7600743184681767469072) (lf 4362346521) (lf 4362346521)) (node (lf 118210990497927) (lf 117655797940264) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242088) (lf 101164197019656) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 878304192119652376) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 927825091356852248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465169) (lf 1135026961187029036) (lf 5436465169) (lf 5436465169)) (node (lf 8255135803) (lf 101166478721066) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 102265520603180) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 9298086838244058185752) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1135009369001230394) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 13556875338) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 107214866939962) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 963882480913006620) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 11409023018) (lf 7986815079) (lf 7986815079)) (node (lf 3440961) (lf 1044936275868319800) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 810727101253910544) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 112162266054700) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880275) (lf 8117414143935113560072) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 89620666974236) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 1080947480969183256) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 109963242897460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 11946033202) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253523) (lf 138549404860460) (lf 1253523) (lf 1253523)) (node (lf 31339772715033) (lf 85769960357916) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 138546787582016) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 134155183489116) (lf 3457297) (lf 3457297))) (node (node (lf 10478164982626875817996) (lf 13087211584) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138551150198964) (lf 13690568744) (lf 138551150198964) (lf 138551150198964)) (node (lf 66528037642281) (lf 14966931530) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 9003002003250161090620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 734170311808974864) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 112159850233872) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 927843783054671916) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549861) (lf 127552744914956) (lf 16980549861) (lf 16980549861))) (node (node (lf 918813498284261508) (lf 981891931620196380) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 819738699360550936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713788950) (lf 963869284357554228) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153060609204125884) (lf 107764756545596) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3691192343) (lf 1135014320159031342) (lf 3691192343) (lf 3691192343)) (node (lf 101717040857240) (lf 900815593455075356) (lf 101717040857240) (lf 101717040857240)) (node (lf 876647) (lf 1080983770759037018) (lf 876647) (lf 876647)) (node (lf 3375401) (lf 8560118005998136262698) (lf 3375401) (lf 3375401))) (node (node (lf 14832345229) (lf 113263389466702) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705568800) (lf 112162400288808) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 1099005860212736104) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740061028098481635332) (lf 89619862323216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 837765199679471754) (lf 1134986279257047056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 13422755884) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926621122665) (lf 76973062357004) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 13423370280) (lf 13892968591) (lf 13892968591)) (node (lf 12685090997) (lf 112163609051160) (lf 12685090997) (lf 12685090997)) (node (lf 51133398278219) (lf 8855401025763917086774) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 127556503011396) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345598984) (lf 927841589735833654) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109979) (lf 837755300651417628) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 131955086524528) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 8117450199120411656248) (lf 3326259) (lf 3326259))) (node (node (lf 1826977) (lf 117658683899990) (lf 1826977) (lf 1826977)) (node (lf 125907840344261) (lf 13691846696) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211047) (lf 1099000917913403462) (lf 7584211047) (lf 7584211047)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 532513) (lf 9297843639466133225488) (lf 532513) (lf 532513)) (node (lf 8486466157489772093634) (lf 131949449314344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132188991568) (lf 111059801817096) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5033271307) (lf 109964250251288) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 83570937102360) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 6862999539014284247086) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 111062083518506) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 13423370284) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 981868289704280088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 131954818023488) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 14764703824) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 13423370304) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 1135019266753396764) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 14966734898) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 891816086218522684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 112159850070032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 1080962874132037676) (lf 58829979639883) (lf 58829979639883)) (node (lf 16309182643) (lf 1098953083654373384) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997286160605194) (lf 819744752848519196) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 92487031319405306755432466) (lf 918829991696121880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400389) (lf 112163609280564) (lf 16443400389) (lf 16443400389)) (node (lf 139105067245789) (lf 134152364916786) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537345157) (lf 95668450885678) (lf 10537345157) (lf 10537345157)) (node (lf 35737953542169) (lf 819740897712635932) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 131955087179888) (lf 1827031) (lf 1827031)) (node (lf 3408153) (lf 6789167522324991524902) (lf 3408153) (lf 3408153))) (node (node (lf 10478164998020239958028) (lf 13691846851) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138551150149788) (lf 8053424168) (lf 138551150149788) (lf 138551150149788)) (node (lf 132506789404873) (lf 14966997074) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457359) (lf 1098986069003206724) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 107212047745040) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 981894679593959440) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634058124478159274122) (lf 13422297132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135041812513980596) (lf 6789167508031340363788) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 819738703118647320) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 109963377115190) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 115461338054716) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 98966985769012) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 900818891990007836) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1135039060915486832) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 846770195682263082) (lf 3375405) (lf 3375405))) (node (node (lf 270363) (lf 131955087138928) (lf 270363) (lf 270363)) (node (lf 614467) (lf 109963645501480) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 909832140437930040) (lf 16846250155) (lf 16846250155)) (lf 3277145))) (node (node (node (lf 110510650499207) (lf 878287699444989976) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633913991695749628042) (lf 900805697581842456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523106831) (lf 119860458373164) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528305946681) (lf 101166210285606) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 117660831105064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675520925874) (lf 1080973871933161496) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12765696388745191374874) (lf 1080966172667019322) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445859000902036996286) (lf 13288210502) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210760) (lf 107214598504502) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 927827290380304412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1135024762164019286) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 909828287046959160) (lf 3473717) (lf 3473717))) (node (node (lf 1826971) (lf 119859854639194) (lf 1826971) (lf 1826971)) (node (lf 15369609413) (lf 131954818023464) (lf 15369609413) (lf 15369609413)) (node (lf 16175194347) (lf 1099000918181838922) (lf 16175194347) (lf 16175194347)) (lf 3260771)))) (node (node (node (node (lf 1138823) (lf 3228021) (lf 1138823) (lf 1138823)) (node (lf 88521156264080) (lf 918820095554453520) (lf 88521156264080) (lf 88521156264080)) (node (lf 8486466157489704943750) (lf 109962840096812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 120955406614536) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 927848735823216664) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 819738698689380376) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 1135017068938100782) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 127554758180906) (lf 16846250171) (lf 16846250171))) (node (node (lf 1728659) (lf 113262784528428) (lf 1728659) (lf 1728659)) (node (lf 1515577) (lf 85764860084252) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 131955086458944) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 14093582418) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 113262784528448) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 9298239962830412316700) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257831) (lf 12819333180) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 103359999246396) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 1134986279256424464) (lf 127005875298439) (lf 127005875298439)) (node (lf 129206509478091) (lf 109963377033260) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867061) (lf 101164465455116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112709673787531) (lf 89620667170844) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945179827) (lf 900818891721572376) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810629) (lf 1080973873812209716) (lf 1810629) (lf 1810629)) (node (lf 141304224719037) (lf 111063023042616) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253509) (lf 112163273687086) (lf 1253509) (lf 1253509)) (node (lf 66524279119897) (lf 112160655376412) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241787937) (lf 981897981886939214) (lf 6241787937) (lf 6241787937)) (node (lf 3490077) (lf 828753598149492774) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 117661167542358) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 819754091852234792) (lf 516143) (lf 516143)) (node (lf 128108541542600) (lf 14967079004) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211601) (lf 120953527566416) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 89619861864464) (lf 13356032135) (lf 13356032135)) (node (lf 58827831877675) (lf 927853683088670736) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 131948912050220) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896983) (lf 7453313345080875483148) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956875) (lf 100066497314856) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950966136882) (lf 109961363849240) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553853078) (lf 1135007169977516086) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 12617351228) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 98966986227764) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9297969746852769595420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 1080977173957705806) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 846774592386596914) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 963883580894396494) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 13422297128) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 105015977803836) (lf 68727060930605) (lf 68727060930605)) (lf 3539291))) (node (node (node (lf 110511187370117) (lf 107212584615960) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723149) (lf 9297861658262689251352) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717255) (lf 1080977167783411756) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643491687329514818043960) (lf 111061815083046) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10035389081661512728584) (lf 13087211560) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 963882480644571160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 109963646009402) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 127556637229126) (lf 1056893) (lf 1056893))) (node (node (lf 101715094462601) (lf 107214866481210) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026797) (lf 112163609083932) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 12818907144) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 101162318168120) (lf 3506487) (lf 3506487))) (node (node (lf 1564815) (lf 138551552344184) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 117661435084840) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943823) (lf 1099000918718709842) (lf 16040943823) (lf 16040943823)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 4362346525) (lf 684626312492679184) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 1080977167783411752) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855513644349823500462) (lf 91268592222216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 900803497552822404) (lf 819744752580083736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 83567179005976) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 1135024762163740716) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615707) (lf 11140956198) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 98966985670700) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 7896134288639582126104) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 981886981401952314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 13556711498) (lf 1056881) (lf 1056881))) (node (node (lf 828750302635278472) (lf 981886984287633466) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 109961632743452) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 860288693293219852) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8560280143281303289912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 927820693310341136) (lf 1400995) (lf 1400995)) (node (lf 127556839325892) (lf 837768490630152236) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 89620399194136) (lf 13624369291) (lf 13624369291)) (node (lf 16107552912) (lf 927825091356885016) (lf 16107552912) (lf 16107552912)) (node (lf 14698569875) (lf 837768491032854580) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366109) (lf 107764085456946) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 131954482479148) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 927827290380107804) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 119854821228608) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 16375513176) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 131952334995520) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 102258474057768) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 13289119814) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 1044938474623008828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 819734305072136208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 102258876825644) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549875) (lf 9395896332) (lf 16980549875) (lf 16980549875))) (node (node (lf 112710479093893) (lf 927848736091652124) (lf 112710479093893) (lf 112710479093893)) (node (lf 133603213598867) (lf 8855247886883911794712) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 112162266611764) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513900345000124) (lf 127555697705016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1482885) (lf 95668451344430) (lf 1482885) (lf 1482885)) (node (lf 101717107974297) (lf 85769960390684) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585337443484827680) (lf 1080981571735781462) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3162407) (lf 7453313361573549899818) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638221) (lf 13423370360) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601592) (lf 98964099989544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 16376127604) (lf 8255283307) (lf 8255283307)) (node (lf 3227987) (lf 1098993765584666706) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 112163273441296) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167055019) (lf 1135019265948090384) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 117661166649388) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 846753701128798220) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 4496818216) (lf 13892706443) (lf 13892706443)) (node (lf 12685058227) (lf 1080947480969347096) (lf 12685058227) (lf 12685058227)) (node (lf 8120901657) (lf 1135017069474971702) (lf 8120901657) (lf 8120901657)) (node (lf 2056415) (lf 115461874925636) (lf 2056415) (lf 2056415))) (node (node (lf 31337759301641) (lf 107214598045750) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393259) (lf 918836589034422300) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 1135024767532761174) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 846777892263657528) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 131948912050216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 1004423676336767044) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 270361) (lf 7895891089861657165840) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 1080983764853276712) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577312605488510992464) (lf 103363220307976) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 89620398735384) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 963853888912687128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434513) (lf 131949449314348) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599027) (lf 103365502009386) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 10939269164) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 8855401009271242670104) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956382669815962) (lf 13691846720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249042672) (lf 134153975529546) (lf 17249042672) (lf 17249042672))) (node (node (lf 6107127827) (lf 1135009371618508858) (lf 6107127827) (lf 6107127827)) (node (lf 35738221977645) (lf 981896879422521372) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274567) (lf 12819185706) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 9003056044246666379320) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841275035655) (lf 819734300642869264) (lf 25841275035655) (lf 25841275035655)) (node (lf 127556839325832) (lf 927840484519739436) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577880243) (lf 846751503984590856) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 89620667007004) (lf 24740957921293) (lf 24740957921293)) (node (lf 63225475784723) (lf 83570937135128) (lf 63225475784723) (lf 63225475784723)) (node (lf 14832787653) (lf 112162266153012) (lf 14832787653) (lf 14832787653)) (node (lf 114852675792889672658419772) (lf 11946098738) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147990675) (lf 138551552344108) (lf 12147990675) (lf 12147990675)) (node (lf 66524279136297) (lf 1134992876326158364) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053652125) (lf 113263389507662) (lf 139103053652125) (lf 139103053652125)) (node (lf 3490065) (lf 15570141288) (lf 3490065) (lf 3490065))) (node (node (lf 10478164998020239958042) (lf 138549404860480) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1135011022429913244) (lf 113254932512808) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282196226605860044900) (lf 1564752) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195211) (lf 1044938474891575356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 734172510832263184) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 79172890787856) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043708269824413548682) (lf 1080966172666970156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104664461493) (lf 9396125708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918820095555379338) (lf 1080953531236483100) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929061900174174208146) (lf 900819991233216536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104419557713690646) (lf 981883682867068980) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1056887) (lf 108864268189756) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 819754099167117364) (lf 5838675991) (lf 5838675991)) (node (lf 12416630936) (lf 918829991964557340) (lf 12416630936) (lf 12416630936)) (node (lf 942183) (lf 119860190183514) (lf 942183) (lf 942183)) (node (lf 3424553) (lf 828755797172748330) (lf 3424553) (lf 3424553))) (node (node (lf 14832607389) (lf 117661435715670) (lf 14832607389) (lf 14832607389)) (node (lf 1597507) (lf 1080963973643681832) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 828755794152849450) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 9740061028098951421958) (lf 107212048367632) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1053944579064422562) (lf 702645107438092312) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 138551887888428) (lf 61028331806795) (lf 61028331806795)) (node (lf 70926621122649) (lf 1044912086343942156) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1187857) (lf 13691543592) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 927851484602286104) (lf 134702859493557) (lf 134702859493557)) (node (lf 67626206978131) (lf 109963645550650) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023615) (lf 13154222148) (lf 2023615) (lf 2023615))) (node (node (lf 10330573015638421454856) (lf 963870386754863158) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 7010609527555859234970) (lf 9297996768450533867548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 138552156323960) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 8560172056890246201400) (lf 3375413) (lf 3375413))) (node (node (lf 1269911) (lf 117660831383638) (lf 1269911) (lf 1269911)) (node (lf 112713432342661) (lf 113263120072744) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584211023) (lf 122609103142986) (lf 7584211023) (lf 7584211023)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 10805813401) (lf 702640709660016656) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 1135039055815114792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194345) (lf 9127460872) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 112161126023192) (lf 5033517067) (lf 5033517067)) (node (lf 11745419407) (lf 1134990677302902808) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 810743598491795502) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 11409162282) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237139) (lf 13691543596) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925142) (lf 1080947481506611224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 13422755904) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 15570108496) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 13691543616) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 927827293198991388) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040927463) (lf 12819300408) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 891816087560699964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 927820693310373904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 98964099989548) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056519836713138) (lf 91268860657676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997285959254020) (lf 878301993364799516) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031319406406267060242) (lf 783709906099617816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728709) (lf 927851486481334324) (lf 1728709) (lf 1728709)) (node (lf 139105067245757) (lf 103366441533496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12147990681) (lf 107214061174830) (lf 12147990681) (lf 12147990681)) (node (lf 66524816023605) (lf 837755296490553372) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 13691846776) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 7453313359374526644262) (lf 3424537) (lf 3424537))) (node (node (lf 10537361549) (lf 113263120769102) (lf 10537361549) (lf 10537361549)) (node (lf 532543) (lf 138546786959400) (lf 532543) (lf 532543)) (node (lf 132506789388489) (lf 1564760) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490127) (lf 120952453791824) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 810737552788455440) (lf 13355835527) (lf 13355835527)) (node (lf 1333122668064743432) (lf 1080973871396290576) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 121509793849541) (lf 13690732588) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 765688907835981836) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 10939105320) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 837753097870065688) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 112162400370742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14093889000144529899582) (lf 12617187388) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282175639) (lf 109964250480692) (lf 12282175639) (lf 12282175639)) (node (lf 33539064422427) (lf 918833290499489820) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 138551887888504) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 1044928579018293290) (lf 3391789) (lf 3391789))) (node (node (lf 270359) (lf 13691543672) (lf 270359) (lf 270359)) (node (lf 680003) (lf 112162668757032) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 122607895248952) (lf 15772246187) (lf 15772246187)) (lf 3359067))) (node (node (node (lf 110511187370119) (lf 89620398538776) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124898317) (lf 918820096091324440) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920481182758551566) (lf 131955086458924) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66527500640313) (lf 103365233573926) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 82209907356971112272592904) (lf 119857706909736) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 109961364307992) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191309338) (lf 102262634971194) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105473) (lf 115462009143366) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028833030774792) (lf 1135007172595253302) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9224227823600260169882) (lf 1080949679992602652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1135039055815180400) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 101160975990840) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 1135026963804553306) (lf 1237135) (lf 1237135)) (node (lf 13758931077) (lf 13422755880) (lf 13758931077) (lf 13758931077)) (node (lf 16175194343) (lf 14965997648) (lf 16175194343) (lf 16175194343)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 79167790317584) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 112161863352364) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986913395) (lf 127552476479496) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624254603) (lf 963859940656201752) (lf 13624254603) (lf 13624254603)) (node (lf 1425552) (lf 837753097467297816) (lf 1425552) (lf 1425552)) (node (lf 14698602707) (lf 6863008549512073887796) (lf 14698602707) (lf 14698602707)) (node (lf 16846119099) (lf 11409391658) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 117658683621420) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 837755296490520604) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 13691191360) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 14093746258) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 117658683621440) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 1134992876326813724) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 14966816828) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 990895278289190972) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 819750800901554310) (lf 900818891184701456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455051) (lf 112162400288812) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724936103172250681444) (lf 103363488743436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 112710479093899) (lf 107212853215260) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816485367955) (lf 918833290231054360) (lf 102816485367955) (lf 102816485367955)) (node (lf 2007261) (lf 109963243356212) (lf 2007261) (lf 2007261)) (node (lf 141304224522429) (lf 12348686392) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1482905) (lf 927837191689322542) (lf 1482905) (lf 1482905)) (node (lf 35737953443865) (lf 927827290380140572) (lf 35737953443865) (lf 35737953443865)) (node (lf 8657772625) (lf 1080977173689270350) (lf 8657772625) (lf 8657772625)) (node (lf 3522845) (lf 846767995316830246) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 119860190797914) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 837768490630152232) (lf 1564859) (lf 1564859)) (node (lf 131957033582792) (lf 15570821224) (lf 131957033582792) (lf 131957033582792)) (node (lf 3244369) (lf 1098999263142838352) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7305658333200028598407) (lf 107212047908880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 963882480107700240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027460) (lf 8053588012) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986667575) (lf 828739302619283468) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 107214597963816) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460931514421) (lf 112160387104792) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 9076798001593970114710) (lf 112163609296950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 134153036005436) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 107214464286772) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 918834390011133980) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 113263388852302) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 990889780731117618) (lf 3408175) (lf 3408175))) (node (node (lf 221199) (lf 963883583041880142) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 13690732584) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1098983325056270396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 783715955561054232) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351112876580225036) (lf 83565836828696) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 113813078204559) (lf 113257751363628) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445145505848) (lf 11140726822) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035389081661512712200) (lf 138549404860456) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 981896879154085912) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1135017069743407162) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067521) (lf 13288439878) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805780617) (lf 109963646361658) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026781) (lf 927851484870721564) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 14966390792) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 1098979471933440056) (lf 3359035) (lf 3359035))) (node (node (lf 1826959) (lf 684626310882066448) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 119860458373160) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 14966161496) (lf 16040943791) (lf 16040943791)) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 270365) (lf 900803498021683216) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 113257751363624) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974385) (lf 93467615510536) (lf 1974385) (lf 1974385))) (node (node (lf 900803498022609030) (lf 878301993096364056) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 25841409253391) (lf 109961363652632) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1080983764853276716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615675) (lf 134151559610406) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 107214463729708) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 8855364980474223640600) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 9298140900131284402234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 120959835799626) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 1135017067730141212) (lf 33539064438813) (lf 33539064438813)) (node (lf 134155989721284) (lf 12819152934) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375425) (lf 990893080339775544) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1080943082922639376) (lf 1466531) (lf 1466531)) (node (lf 110514207752328) (lf 98960341893164) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846332147) (lf 828737103596027912) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 107212585238552) (lf 13624500363) (lf 13624500363)) (node (lf 1966224) (lf 963853888912719896) (lf 1966224) (lf 1966224)) (node (lf 133605361377491) (lf 837768494790950964) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329366077) (lf 108863597101106) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537345171) (lf 10939727916) (lf 10537345171) (lf 10537345171)) (node (lf 35737953558553) (lf 981870486713860124) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353229) (lf 131949449314368) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 127558113624156) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521677) (lf 131954482479168) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971869) (lf 4295327784) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870068535266164902) (lf 14966898758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 1098981670956761148) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 900822189719633936) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 109963645501484) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104664576181) (lf 9395961868) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6863008549520194945170) (lf 810731503863889944) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587159) (lf 1135019268364009524) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606779068) (lf 12348915768) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 810733705035399300) (lf 107214061633582) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 101717040857240) (lf 1134992876326191132) (lf 101717040857240) (lf 101717040857240)) (node (lf 843877) (lf 117661166927958) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 828755795293700138) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 138551888207996) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 100059853537320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 16376389748) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 127550597431384) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9739988966106397196292) (lf 963859940119330832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 963849493148254224) (lf 129204361715851) (lf 129204361715851)) (node (lf 120960037978252) (lf 119860189937708) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577650871) (lf 8117414146134136815628) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 13086752808) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460787) (lf 83570937298968) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549304248486510616) (lf 112162400829494) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056383) (lf 13154058308) (lf 2056383) (lf 2056383))) (node (node (lf 48929945346057) (lf 109963377926198) (lf 48929945346057) (lf 48929945346057)) (node (lf 138001394393243) (lf 7600896313666168111132) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925315) (lf 119860458618970) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 9002857885863061717048) (lf 3277107) (lf 3277107))) (node (node (lf 1319055) (lf 1135020368882270286) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 8053588008) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314358828) (lf 122608834773062) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 8855121781696298680336) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 119854821228584) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323242064) (lf 107761266884616) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1812045835) (lf 107212584779800) (lf 1812045835) (lf 1812045835)) (node (lf 11745452199) (lf 981868287690604568) (lf 11745452199) (lf 11745452199)) (node (lf 7583965201) (lf 1135039055815114796) (lf 7583965201) (lf 7583965201)) (node (lf 16980599019) (lf 107763548586026) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570224147) (lf 13086752812) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 9298122867041077215256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 113263120072768) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 14093533264) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 1135014320964337722) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 1080976071224852508) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 14966669354) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 1098979471933669432) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 79169132527632) (lf 56628540203047) (lf 56628540203047)) (node (lf 127556839309448) (lf 963869282075574316) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846315731) (lf 990866690986868744) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 783715955829489692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319406406334308386) (lf 1134990677302935576) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443482323) (lf 98964100087860) (lf 16443482323) (lf 16443482323)) (node (lf 114852675792889672658288700) (lf 120958225186866) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286291) (lf 810743601377476654) (lf 1286291) (lf 1286291)) (node (lf 66524279136281) (lf 783712100156801052) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763637916) (lf 117661436018774) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522833) (lf 134155988795496) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 138551552344128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 117653515894824) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282160193960349040680) (lf 1826896) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244363) (lf 9003056046445689634876) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 89619861667856) (lf 11208302727) (lf 11208302727)) (node (lf 1333122668064743462) (lf 112163608985616) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8634004080183119200394) (lf 102262634922028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980549813) (lf 134149814779916) (lf 16980549813) (lf 16980549813))) (node (node (lf 918820095354028164) (lf 107212853674012) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929061901273685835922) (lf 918834389742698520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 1080962874669400116) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056879) (lf 111063291478076) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 878301994975412276) (lf 5838921751) (lf 5838921751)) (node (lf 12416614552) (lf 6862999529118679597084) (lf 12416614552) (lf 12416614552)) (node (lf 942187) (lf 1135026966287581274) (lf 942187) (lf 942187)) (node (lf 3457321) (lf 846770193803214890) (lf 3457321) (lf 3457321))) (node (node (lf 121508719730829) (lf 117661435977814) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 100063611633704) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 860288695306485802) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 9740061028098951421956) (lf 1134996725959720976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1053937981793255562) (lf 702645107706527768) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523139599) (lf 113263388508204) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528306077785) (lf 93469628776486) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361898509) (lf 113260637044776) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443187381) (lf 963880281621315608) (lf 16443187381) (lf 16443187381)) (node (lf 12765696388745191374922) (lf 112162668806202) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1958111) (lf 134153572876356) (lf 1958111) (lf 1958111))) (node (node (lf 10330573028833030774806) (lf 981884785264377910) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9224227824150620029098) (lf 109961632284700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1597603) (lf 963883578008715342) (lf 1597603) (lf 1597603)) (node (lf 3391797) (lf 882806689282687032) (lf 3391797) (lf 3391797))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 15369576645) (lf 117661166649384) (lf 15369576645) (lf 15369576645)) (node (lf 7584210991) (lf 122609103208522) (lf 7584210991) (lf 7584210991)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 702640711002193936) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 138546787581992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248952553) (lf 115457848393736) (lf 17248952553) (lf 17248952553))) (node (node (lf 9597722763) (lf 112163273506840) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 783709901133545496) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 109962840244270) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315707) (lf 11409227818) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269907) (lf 13691805740) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 9298239960631389061144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 138551887888448) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 884816) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 13691805760) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 963856090218020892) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 14966784056) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 909830484728037436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 1080943082922672144) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 1135006070465789996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2007157) (lf 93467883945996) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997286160605188) (lf 837759151358033948) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816619602099) (lf 6715425574329711493144) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007251) (lf 963880283500363828) (lf 2007251) (lf 2007251)) (node (lf 139105067049149) (lf 107764488110136) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286297) (lf 109962841055278) (lf 1286297) (lf 1286297)) (node (lf 31339638497305) (lf 85766202294300) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241853521) (lf 138552156946556) (lf 6241853521) (lf 6241853521)) (node (lf 3490073) (lf 828753596807315494) (lf 3490073) (lf 3490073))) (node (node (lf 12684861595) (lf 113263121031246) (lf 12684861595) (lf 12684861595)) (node (lf 516155) (lf 109962840096808) (lf 516155) (lf 516155)) (node (lf 131957033582820) (lf 1826904) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539279) (lf 127550328864848) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 819744752043212816) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 109960827437072) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 113254932676652) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 6936804511016068513804) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 95668450738216) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 918836588765986840) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 927841584031465526) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 120958896275516) (lf 2105595) (lf 2105595))) (node (node (lf 14429659287) (lf 963877534721294388) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949035) (lf 8043591149838238384156) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 963883583645859918) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 93465736773674) (lf 3457325) (lf 3457325))) (node (node (lf 270351) (lf 13691805816) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 102262634922024) (lf 1614019) (lf 1614019)) (node (lf 1126030764498567338) (lf 1099000916973879352) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391835))) (node (node (node (lf 84122371432581) (lf 107212584583192) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723179) (lf 7895909108658213191704) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322920481182758518798) (lf 13691191340) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 113643749955258445950943288) (lf 107763280150566) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389073414974177288) (lf 131952334995496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772796967) (lf 1135017067461705752) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388194831515674) (lf 1135009369000771642) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8658067577) (lf 13288276038) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893321) (lf 1135014320695902262) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 85769960554524) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1826879) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 990893079265935416) (lf 3408183) (lf 3408183))) (node (node (lf 1564823) (lf 1135026965952036954) (lf 1564823) (lf 1564823)) (node (lf 8412634141899923931268) (lf 138551887888424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194319) (lf 122609640079442) (lf 16175194319) (lf 16175194319)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 79169132494864) (lf 352291) (lf 352291)) (node (lf 110514274869385) (lf 95665565057068) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679251) (lf 9127690248) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 11476787339) (lf 11476787339)) (node (lf 1966254) (lf 83567179038744) (lf 1966254) (lf 1966254)) (node (lf 16309215443) (lf 819754092523339828) (lf 16309215443) (lf 16309215443)) (node (lf 9298289549712696230074) (lf 134151828045866) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 117660831105068) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 85766202261532) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 138552156323904) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 14764703832) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 117660831105088) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 95660598984744) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 13153894463) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 103361341423676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 810727105817378832) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314784459) (lf 1080963973643681836) (lf 129207314784459) (lf 129207314784459)) (node (lf 112434676557187077582389300) (lf 107761535320076) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321394720901) (lf 109964250284060) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213615283) (lf 7600869289869380583448) (lf 133603213615283) (lf 133603213615283)) (node (lf 2007237) (lf 1135017069340753972) (lf 2007237) (lf 2007237)) (node (lf 139104664395965) (lf 115461069619256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12147990661) (lf 963877534318641198) (lf 12147990661) (lf 12147990661)) (node (lf 66524816023593) (lf 963856087935975452) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973352481) (lf 113263120416846) (lf 5973352481) (lf 5973352481)) (node (lf 3359007) (lf 846767996659007526) (lf 3359007) (lf 3359007))) (node (node (lf 10805813389) (lf 131954818441328) (lf 10805813389) (lf 10805813389)) (node (lf 1564855) (lf 98960341893160) (lf 1564855) (lf 1564855)) (node (lf 131957033566408) (lf 15571083368) (lf 131957033566408) (lf 131957033566408)) (node (lf 3293521) (lf 127550597431376) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 109962102702096) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 981896878617214992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990904631520952460) (lf 138546787123244) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880279) (lf 828739303156154380) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 102265520603176) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447603) (lf 927825091357048856) (lf 103916265447603) (lf 103916265447603)) (node (lf 8120901719) (lf 927851486615552054) (lf 8120901719) (lf 8120901719)) (node (lf 2105535) (lf 108864805060676) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 1135014320561684532) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 819740902141902876) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 981902380201885782) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 846777890921480248) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 981897979403911246) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 113254932676648) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 1004413780731969604) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3318163))) (node (node (node (lf 684626317392527492) (lf 878297595049787416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351139265865949226) (lf 810731499300388888) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1071978770998051014) (lf 1135020364117164076) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643749955257345633878072) (lf 11140792358) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731956877) (lf 138551552344104) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 1080976070956417048) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 1080976073238118458) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 134153707094086) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416458905) (lf 109964250529850) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 963880281889751068) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 122604674023432) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 990893079266000952) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627507527822) (lf 684626311150501904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 131955086458920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 134155384815704) (lf 16040911055) (lf 16040911055)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p41100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de64138778a2171904884c3e7220f1e7440f51058522027c137510380a643f41205101809e016c21550ff80b6169420d468d844e1a4c34682cea1fb039c071802ca1f715840108240a1f31c242a050f7891231f2566d0f7159a2a1c1938bc8959b0cf456650f795b6334c1958bdaa1eb08141be90f3831206b2878c19f01b607fa877c2070fda06b439ec7930e79434610990d0a1db1a4c1b750eb84ca0dba874c59b0b75439e2fa85f30ae12f1e1df815506212b2e0c8802c95031f94412c8271049239e4738acb150a0ca45404acb86820cbc5e348e786860cb419f8aca90ef439c43b834111cd439e1a1833f111d43962cd85b6a1c7013c870c03900fd437e147826ca1bb0a5c30a829ea1b7423c3ca4bcf8db21b843604ad3979e2b4a627cc4f16ee2dac1bd8b44a1b314cc7f490c30cc6136a86bcaf500ca295a86ac70b209643042b850d391f626ac19e88a6a1a31c242a090591fc942fe1ed85d50ae1313e85f8c5d06fa313a867c03d201933662b0802104850dc61de8370979f336419e8327179d33665f3832b19b12b4e5698a93064a2b9a866c019004201fa865d0c12185432600e807ea18f0b3c0168263033a0dca862c6db0d8d430e0278242a183168c2cf86f28563088415850bf870e0e4c67a50bd8d260dc2680cd1d17220df4680504b8e16412a566cacd064a2b6a3fdc7fb0e3b1f7c38e50bb8432061285cc31702aa057404250b78446166c11f50b581aa0a32859c217074a14b48574373877a0dca858c3bd0d260dca857c19503a142b62ea80a704e142ae37b863b0d5d08d610e8045046942a630085fd0ae1429e26284e69947293c5bd80ad18c11c4613c8710956f172410f8091212e097c390d0030e410c861908ab7214e327c1a08ca2a14f0c9c1978cae956f0c845638ab706522ae2852c15709b1428e1de86270c520dd21f2c03507c91c462be85c9079e087c04880350e211e763ef879ca143078c0f68184a13f185c30a86f2a13b15742af869e9fd316947f443c98df60ed410983950791426e37e83c6a1330f3c1f2c57d07c9425e0489036a12b15ec35385e4a1270f6429a85330835424614c80a101d6113a847c82f0ec9423610c908b81c2042a844ceb7048e39da7d9ceed0af63bba7d8cfb31f6215fc7e14fb38af615f47d95087824a12aa17cc3b905f1421601983e500ce1c6e38d8796a0ab0ed482a508380660f92840c3d900aa03ac20d507f85fa3fa283ec09d089941ee0cb8193089941e6299815f005a06440ff4a5b891e122452d50778f0e1d6e41f875a83f707a40fd810aa0eb1f8c39cc8370e7141ce0ab8184a0e3139480e506f8d1e1a342b840d18a2631ca066c0cd00260342120c223048141b604e844e9fd3088c7f4506b8ba2113c22580250d2a15c2834c5810b6d419e0ee80f8a0cb062c27a50638bde1842241c53501d6120a830c09d08a1417e34a84a30a114176109905520b7150c82cc78f0fd31fac3f4505787720c9482ac2130795414e10c810b013a414601e81150059413e345818f06b141361de869b209717cc37950498a620ef434e86f2a08f01041fb50458c6604941655043867a0cac66a50418b260124200471b90621c6a81fc6930de540f638586c0a0771f2c41f8730a0731a942f25037806203c405850358f421e521f0c3cf07c140ce2e385e0a06300dc08280ca87cf0f3c1f3502f8b9209e42f0502d818e06d40df81fea0570f942f288038f321d4641088028207071408180c68e2b1c5440e86428e23097c3a887110f2a0f9a814c66702c20c523d5c7ab105e1e52813c17d02ee07fa812c66702c21362811c03f07ed40860a6865702e619f480fc7370fd620aa80ec3b90296196417d867d0eea20fc411501b8d221422806c09b018d02261128e06810f022400880868bcf0f6c80645e38b360c0c02b82428a93179c2a485e2a033405c0bf8146a02f04540ff8179028d40362ea80a7089d001e00380052019405604d828f04dd404e0a38023022a041c0634115822e04540ff500789a619a23a2d0070e89120e3018482a02309dc74c46cb9d2609dc76746c98d921b5c365500f80b200b27efc22705d23f7a7fec00900063ff2806c62105611d2629a84828e2f1c5c3a447a98fbe1ea27fdcffb0ea1402e41787aa8f431c443d050098f42401e41787f4a00b17242e38e92a00720bc3a847a38f461eb2800c15703fd1f1e38a87c69fff002400087f78b1a0ffa389c7130fed1d9e38a87668f471c4c3d14ffd8b8e10d27fdc82f0ffd3fe62c085831ddd3fde75b82eb1d953fd641787449fe7163c2d84ff18fce1cae409872a82bf056c0af802c9fdf05740ac802c9fdb14c407080dd005a129428485070ba2113a0a8c15302a200b27f5c691032e14227f4c05b04853f9e298843909053f961da83c89fc70b8408c82ca81e702b40794fe19fc20cd418e8331179d3f867f08cd9063e2f9a7f0c32306722f1a190cfe106420cec1918aca86433f8466c832115cd3f8619a831d06662b4a7efc1190c520b2a7eec1e503da07427edcb0109c2358a7ecc21502aa06127eac193032e11427e9c1e703de0742759ceb31fa63f527ebcebd1da20b4c7554fd39fae3b72759cfd305b20b4c7594fd785aa3a8a7eaceb51fa73b2416b8ea09fa3123c5274fcf8dbe1b747e6c05300ae07fa1f1c3cf07c5) (q (ReplayFast.packedGroup 6 0x2f14657807d158e0d3c8899148a2c3034c06f8c950bde0964145515f8e5a1e3a8acc533093a14928a1cfe505061d5c3c6483fa24625744ad8b59107e143c2898cc5199a1a448ad9143054e1b043229159197945763848fe4a2b3439c1f4845d0c3210fc2d98570a287448c41f850f16b233142898ccd0d22456c298895d12b6450c36083a90c8a0ef40d090e70a161864379843f0b2e15c28a1d123107e143c5ac8cc50a263334348914322b232f28adc64b0d81456603e83e9084e10bc2cc90690d8120fe5ac820706ee20fc8ac5111a0ea06ba41fcb59107e28fc662820706ee122c2478cc9199e32bc3848fe50f1e1cec61a829d015a03ac0d790ff222120fe65e8b5922b6448c5ac82072286331403e821906ee149c65783a90e123f941a8878f0f0e1cec3ad915f0536325441f8cc901c2422c87f80ab22b920fe2f880d9051606cc794883f1c35457e1038ccf053e122406f8cc90216120c055843922bb44440d7515b840e0ddc8acccaf22af1c2482d8fe4a2ab00f4067515381ae11d28a8c72b01f5453e07090fea29b2044308514b831206ba8a1d143178a2b1c657834f2225450e8a19149958e2f14657834f067a3b0a8a3c46319b23a628a2c09d019d450e89185271989205e3c88816a283003c3ca47338e721cca89fc8150a891cde39b878ea27b446c041513b8bda184289cc543102b1fa440a51378f621ca289ac5f1051944ce2cd90c2a2631f1c3cd512f8d0a13ca896c607054d44ae666843120c944a60fa8184a24f20743f151259fe203ea891c3b3224604dc5635123876632bc8638bc52246444e19e91131d81448e5e2833d1d8614a466250978bee43fc84b8748a24305340b7511f832e333288ec70f0fc1446e025804d03fd442e0a09103825e00b2878c1e10fe51cbe07c860f0e5e205a875c5f70909437e01b80c721b3006c03f50d58bb63b1a869c57f2215432e2589024a18f0d3c85cc137076542d62fb8618a137100c26d5097999a10c4848c68520c9421606b80faa1071bec838c5170a8141ae09286330599414e1ed9052a0bb088c86a5057844e431a7f6c0db1fd9404e01e9012a05b00f4816502b879e40aa825c3bf217140e611190caa0430f3c842501d87b6424280ac4e320412b4e1119102956f088c86c48e7865e407243bc57b207121261da905c908f0cbc83840f3840603ca422c53121e1210e1e090ea907f09e455b48378d1e412a41ac87721a520c611190de905f0eec85a482791ce2b4a410c3b52135204e1e790828fef09e484b47eb87a21fda3efc70920ad040e01b81028fb30f6c8354793844a40521e5c3b507950a2e1dd828a84bf087c12f4261843e098212ec21f04b910061e8840085f70ee417d4233843a08ca118c21d04610a361dd828c886b0f4c21a42b584420ad2159c22105650abe11082ae878f0ed41e343c5876a0f121e1c3b5078512661ea849887fb0f441fe43ff87a20ffa3c8c7930f211d8e3c987628e5f1e4c39741e18fd6078239dc7eb0e751ed63f587b48f0b1fac3ec472d8fd61cb239bc7eb0e6d1c9e3c287268e3f1e1438f476b8f0a1daa3dfc7df0f7d1c963ef87249023204c40847b390261eca3afc8130ebd1d5e40987568e9f204c3a74771904e1dc23e6c8270f99207641b88348faf20dc3eb477f906e1dfa3b7c8370edd1d5641b87548fdf20fc3f7470f907e1c3a3eac83f0fa91f2e41f87ca8f6320fc3d8477d907e1df23bac83f0ee9202e405881c8fa7202c3e947dd90421f723dec8210f791ebe41087ae8e47208439147bb90621eea3a0c82f0e81003e417800e8f8720bc3e146d5908a1b52420c8490da920f642086d48fe7211c36a47f190861b523f7c83d0da915463f985508e871fc42a847418fde15420f0c74303c11cfe3a081e08e1f1cfc0f0400f8e1e003a1acc3b706b10d6e1db835a886f0f4c21b449b87aa126a882c225220943e610990f8a1db0ef4876501b8a62406a862c6e32189430e11190c2a14b14cc85250bf844a42fa85ec3bd217942ce06190b2a0ff169483f50878e12415283dc3db20f541f61ed907ca0db18cc843506187b64182827c3b7209d417e1ed906ca0830f44820504787ae411a811c3d720453fae298905e8a4b14947f5429987820a62243c535090d09ae112826a84df0894137426d844a09b21fbc3d707ed1416298850488a70f6c229444d87b61132225c3db08953f8e1138fe2890314d4240447f8a6a11fa242c53509090c4e1df8312862f0efc18b4319877e0c621bac3bd06e90dbe1de836e86db0ef41b642438446090a11fc223047d0916111824484e3089413842c7844e0b1a165c227059512ae1ee84aa847b088c11e441987b2106226ec53309b9136e29984da89b314cc26c4311877e0c4218ac3bf06290b3e11382ce8593089c16442cd844e0b32139c22504e5106e1ec841a882f0f6420b441387b2104a20ac3d90829113e1ed844e88a30f6c22844d58a66135226bc53309ad43fe2fb8fe68a1b14c428645098a621422283c5310a0d142e298850a9fab0f6c7ea50ad87b243fa66cc225215915be2b78cd8a04b14cc8125045844e4112814c3bf2051178e11185e2a2331604329511782de44563f28735904e1cd2889c5371d7944460c58ccca21f16042db910d8abe194a3b2c765105e2064320474d904e1d323e7c7eb0f9d) (ReplayFast.packedGroup 6 0x42440558c35072645743c7873b1996333c38586c7239a1a4c8eb8ca6999732bc5ac8ccb212230d41c980ab192a334438491e7040a2b1c2448cc901c2448c9008513199a10e43a486db239942466578b59239e325466891e716b232bc102883f22ba1e3c3c29091199e1c2c3638463239a1a04348912aa123479c5ac8ac7091232f466490910a2644b2848cac70912332465e8caf16b208148ae878f0e76479c1f4845f0872479264accc516b232bc10291630f1e1cec1cb8517192a02ac0d94c9596b232bc10291630f0e1d6c41f91e70a2e0e5c6658ac71cce42446648489199e0a6c64a8c3501b2477c13c8fa8a1232d64657820522c61e3c3c28cbd0a2e479c8489096a3cf479c662520f87264802906c7350f160f2a8f3c52723ce3312903c5d50e91479e5ac8caf040a33448b1878f0e760e5c287851b23cb33348c7c18b0359460e2478ac69997332c51f9157958e123c66790af8e1642ba665ccd1199628fa896cccd0872425e1f4845e99972d64657820522c61e3c3c287e9076a2b1c247848b0a2e43e46678cbd1992331484b85f72122034c23f840319960fa42638ccd0a361172263c78503161a140f084c709e542be563883f12ba256c2458cbd199233142fb86190b6616d48379156a0cf3fa42164ac7a0ce44b456380c319892b1e657912d186a419c10b883f158e42bc653837b1da12b1e8c18cd1195e30d48968213158d460e295912d96b230d48968393195d455e29386c6a25b20fc7684bc584de09ac2ea8bc4a0cf33146578a3f20ce455c1088c3523060dec653869323ca44b46675183a3ce455c6578709231e481c0558a3f042220fc4ae895b233a034c06b8cc90906180c242843b0d9232f432586452305479e8ab8caf0e12463c90380ab147e08448f382a2a417101c24252098e161b1a903ccc5107e463c8ea9156a31f419c8ab852d1989455e61a8a3f19a232bc10786fd072a481c055919f233a325406b8cc90906455c288918f1989481e61a8cd1195e28fc1078ac720cf30d451f8b590406419c6689207199e1c2c6578393239a455a903cc35147e2d640568203195e0e4c3839147233a1e3c0ee92058e7606a2833cc35147e2d640569067195d480e3eb87e2a4033f948ffc1af23fb1cec3c751fb81ae03e28fcc52708cd475636484bf08cd419e51f820322c61e3c39d872d072e475407c9067192a035c28a8cc9198a45ac666472f8bda035c39751f78f961f842a251f5846e0b0401651f38c5a19a283cc0bf20f147c60c88193005947be0ff8309053147b6406860ea163065485851eb8db21b8436351e98bca1c9c40451e78e1630d441f8c95233e0dec65386930d8d4796385883f23ca1b1a563c709158d4796287852d22ae0e5466851e38cbe1bca8f0c62d0de5477e2f8828a958f0e541e49157158e47763c787e90a892b1e41f850f1fba447c28881e3042a333456384e11996476e24e85090dc2136288fc83f0a1e144488f81d0a3b303542f7872ea3af06241be81aea2c70e5c8b151a5871646928eac0d501f1474e3748298a3a3145c831c6fb0a8520be3f388110e561f843ad80d50bde418c417824b01f5473e1c98c34a3570e5c8d551cd907e143c28986c70d2233328e5c1890d0e0d6a800c5332001472637e91c79fca471635891c3903a1e228e0c133024e00b28dfc3e9085d46f687f843901d2039428384a5005945ce0cb9172a377084c8ab51b9a27e183a8dbc545222a05ca891c18b031233346538691224511d62188474a3371c1c8cd51b59fe215128d9c3c723631cdc0b951af9fde0c5a8d6c0d908ed46ae1028517234546a634e850ca34f19740a784cca34b062428b90eea347123c8ab51a182aa0c528a9c5ed22a5467e06a919d9fca457c07c42c58d2e06641628374a337451c40b860ea24710e45e2c1a10a151cf639e883a907f2f14891870b107d46660c7868b06b5465e32286c0a32b0fa421344ef886210e4666868509de1abc24986370a520fa42605193831e13d28c8c52922c1463e21c8ccca31b0fa42305091886210e48488ccca317055418b51898b3646028c3c3e9230b10e422e5183880a15c28c0c04f0481419e83381aea2ff17e430c517d8b3609028bdc14d02e5458e37e8fe4978b0a9c41f91630e1a0e9465386bd198a030c10b8bc4a2df065c2855163998a20fc36d8ccf0e1a1af465e837716b232bc8a3878f0e761ed4103916322ae144c66683e908ce11740558431087206a466481dd0bda11d28b1c37716b232bc8a3878f0e76123c2448a3f1992458c0708749087245ba8bcc5a5083145de0f7810aa2eb062c28a868509e920e63c28838a2c72d64657820507521a4c8b18187031633348b9c4390a15458e1bb9163035d45c603e908ca2df144c666516d887a02a28b5c439090545a621c916783421a74285516588061202309c403090a1ba426d460d8c261b3c3065149840e150a8a3c20522271c1c7f2483f997a448c6629147222628fc41f8caf06ee14b410987091fca1e3c396895d12b60a742fc86190b6a16cc83786c12292332424580d701f2458e055916187d2119a8a4c3c10a6a120c379843b0c4a15c28a3c2a72227448c41f8c35198a14b41d28ca7042e030c5e2846319b20a6c64a8259228e3a5429b8e96978b32bc1bb8213186a1c247f287870eb6333c8b0810b197a))) (q (ReplayFast.packedGroup 6 0x12c46dc52f186a61884159908f1032190c3538dc0a5df20b43c883caa5971c0c1e552c3872e3142946c81b1b424a146ca8d81077a0bac9465285a5de36446c092f1258637149428db1259636b2942c6211b0e0bdc089928505614b0e6c382f7096e36c408992c2a5e30ef416882d3251a366a965c4b11b7214dc6da52c3896e36c431182b121b60f82942d08f103219043398db48e2f1c5c3cf481ba50a206c1748dc4a5374a446c6481ba5e2360494292cb1b8215949618d8d0b924a6c6d8861f05a20b946cd86a704ee190c40d875121294bce7fa8230a5e33684977c57d1b814bb600a802301954bae2e485e0a5d3006c06552e787ce200c2f052e5a2621262971c04525a14b0e1de83c125854b86338864090ef172443b528789d610da6c3c6f10dbe361c94352df8b1a4b7630485aea5b701a496cc7fb0b5d3ffe3d083fe8f4711ac7fe87a31ffd4b5e2c685aea5ab1e8c21a52d38392033a968c03307ce1c6c03447158e2a1e9a967c32f068230e2954c3bd077e0f0413692a904d54b361e0829ca5970ef41df8119059d4b260a69241258f407c0b752c58aca194a961c09b04e54b062ae858920be11a41ff52bf812202c295ec3bd078217540538272a55717243a0523fa56a48fc57d4d87a556361a95dc01107ed4ae62e58434a56f2c04959d2b319cd4ad626184df1fb54ace193832f1a394ac63e387a694cf299c2708a10a55f03640f052ad94060ca450252ab877e0f0485b52a98aba006c12252a7a3fa06b2952c16900d54a8e0288418a54302542e58436a06f024c81b529f8cde190294ec38b18894a1e1e09286a5370ef41df9299824a18cc167529788464a5601d83f6a527050c1d748418ec62102948c3bd07824a2a947cc5d064e3102946c1c907512d3e5a88b4f06fe2d6a945c09b04d510062c6804708014a26311811309314a1e30c829ea50b0ef41df9156a5070efc1e09281809e08f292dc4e324b549fe1c88820a4fb0edc34387eea4f71dd43c352798e0e4676107919c94a349e4247848914a149e652a848b1a79478631891e0a4ef1a1c35852758c8a192c8544cd18b52334421552738a822a0433f51238a221a1437d820723a20e7489152718142025c230526f8186085c0e8526d8e360f8a807c1ff247a403a935c1a10d3a1422893c6fb224d49a606d80dd005906460c9819124cf01dc038802c81e703cc932d15f0795498e3328318a4c31bec2888542a3f7084424591faa4bf19740a782faa3970e7c12c91caa4bb145c0d7525b829a195c265525989122a926b9c4e509c235ca92bcfef005a0ae418a50518136089482852559aa2122469f525389122e0a888c2070316144c8888540a4a30cbc0a5865905f5493e9278f8b0ce63f2a927c66f0cea3e3a645d24d1916144c5a3524d8a22145c5a0524b99b2089428680a3033609c42b3802ca27716ac89d524982c213728dbc20d236d491e106817295df49146a384e515dd491626f84e115e9490e106917aa483195c33c523f89ca3f6a91ec123023e07fa91dc49d09a948e6581851714e948de17291a0a46b0ef40ca81fea41703a42fb920aa46706541b952318a5203141fa8466a45f1c142ed86850a221ac2903c26f0bf6481a916c60301d61212910d221191948ae0c9916d81ca45b2914c37b04b24662913c2d122ae3aca912c35b24463f928aec21304b20dec345818f22ba0d6c911c77f0f1148862478a3892bb25741f347538bde0dec12c82810ea61d5c3ad878d0516075c889521fa0ee0a2a858c3a521614876109915ca4371a2c8c9521994ae122c69f5215a42a298a90bc195217948562478d6a978b42bc0d08bc506e547b61f48527230916fe3f791ec8b7b16f42a985bea427035c101848b23a248467f880f88e5f1c14108872ea3cf04ac09d802ca3cb00dc06351d7893a13620b5c73502d50b26164819b058d47360228232859341148e682c8a3ab174c13851cf8d0a1ac28e6c6310a11020601c8080a363056418847b38f661f9a8c1c2ab209d455e08c82c6a25b058426d512b82ae136a893c5412247449c3575103a20612743708508a23f0f741ed850683bf077c07d5103893a141c26c844102bd42be220819f0a153f4e00e8146999f10e466747338e6606a2715c19b03fd334602f80fa999f1b5c36d8ccd8a1607bc3a44ccb8e7a06ba41cc68520ca20e43584cc9807a031a662c157213532f60f7850a995f12748124c35806a0f9c5acc0b1147f1c9c3cf495d8b6220fe389879689df13bc41f8a3e89df455c6688c35107e13ba4adc0c323a920fe5ac8217199620fc4ae895b197a33140618ac79fa60744895810a89df333c51f84ef215e3342277ca3f158e079c2778cae958f2b1c5ac8a3f09163324662895d12b638ac06280bd195e440c277cac716b2333c108915d0f1220743c787850df6122c66485f7197a331487f8749199a1444277510381d2440a565c535090a07fc2038aca9c57333c5638b591996122c66485f7197a20fc4ae895b1fa6074488f8e67090a06440c980f1080e00b401c8e2a999f333c8c18a3f224633245ac8217199620fc4ae895b198a32f4061908b03a244ae01c807323e1448e2448ac69997332c6625091a3620f2a665c52916b130d665783951869329e01c911b0059325688d807e96b3331464a8cd123ce2d646578205107e) (q (ReplayFast.packedGroup 6 0x4d8e10381aea6c31c04920535f8fda1e4484351f78e0208348fb925aa6bb0fa4042535b8a222c0a972c62302264b929a9c4c525114cfe25e8dbaa6631224631532b8c52194a98ac1c9219d4c1e147835d23024b9e2ae826c964b122459252ab8f96208a946c2ed069d4a1e0118015018d49161478372a4030fa40654dd58a6614d46ea51b585fa0d22890c1c9199141b684782210e820acc2e09306a05700dc08280829fb70bf4165801d2401380601d8d6e9bff1e643a885dc9bf73fd438c4dd78a6614d46eb4df9813609ba6fbc1c91bbd37d6082807e9583137c2728ac09bdf04148714d078f424102402c21f0aea4aaa388c333034f05bc39b83c6816b370c0d3933b1b7e363c6fa8dbb016a368c25a8db31b6e1c4425f8dc68e2315d4337861f10ee20146f940b59bde371c01a85c904f202442ba902b07ce1c443ca879f06a21f0c3938de1016a364c28a8d07096e36ca6fad33b1b1e172413c85750976368c01a83e70f321d449468dae9be71a9431e4def879e21dc40183e49bdb4a3440183e69bd704640a34de982260aca36ec46b26a5069e0d38dbf0dba370c6f48dab0976368c97386091b5d08c62c78045049608c26b0c4bb1b451b766e1827b1b5e069c28780ab1b7e1bbc0fe86dd0a6607ac29a86090c3212ec2308d611ab6122c6998a61021601f499884e121a2346a6f4c4bb006a368a6f3c18100fd377e17583b29baf163c2c68dd59b1242b46d34d7f974e351e10987090796416487c4a3f947e0f9a5cac4df0b59125e00784970e8119ae230852e8867144c5c241a79b7610cc6f481a7096a19ac2998b951a8e0fa47ed81371abf144c5c84b958a62359c1f48d468cd714c46fb84eb1ace0fa46a641a79b76377c2198de9096a36fc29985311baa375c337866b1bee13ac5ca81a71afe357c6f585449aff14c429a8d5908d635fc6f34deb8a62069c18d87e50e6a37ac8908afc9bd714c437286dd026e2e3428b86c11ad1069e0d3820d171a04dc57e4d7f815607f40f58531267e35fc6fa810b01e2297a5cac4eb015607f40f585310a6a0fa469d8b951bce4cfc6bf8df5021603c45294dd79bfe37ec27585330a62137c6a183e91abd37566eb86710cde37526ebcdff0cea375a6f4cde91bdd351e29985311a9a351c9228513026e2e126f4c5371bd9379624580d7042246d407d4dd187f210a26e5cff5046510ce6d18ddf1b7636fc6e384330cde36da5cac46b1be910ce5ca84329b9300e40c08d6f809e02125cac5790a9a163c2c68b95006a14cc29a83e70f36202c31e86a51b9242b46f44b958a6614d46e590ad1bd510ce01a8579079e02ac29985311bca37cc6ff83e70f2a402c6fc84c107ba41b46e882210e8210cc22f8d66886714cc29a84331ade144c2708b95026e4caa6fec5330a624c526fcc5330a62153c30d9287262a37ea6f2c0350af20f9c3cd880b1bca13026f8c119059937962bc85330a62046c255861b0c7a1a946e14de389d6341a6f0c62902320ba41664ddf896e12fc05585330a6211946f88df91bc637846ef935b1bc937e66dd83cf07ca1e548058dab0b8e4a1c6d94df18156119429985311be238046fe8df926b713ac6af84df1acd4d6617e8fdea19300548645357891235129aac45920f94d4e024859307fd4d462728d6ea69f08349a6c70126971504540ca810cf94d260e683b2a68f053410684e10df6445c2a05345868640529a1c5c70f8a1f1c3d7879b086e000c84c509380a2424a9a0c57d07c14cfe2998535267d330e5aa851319854cfe028841f082921de13c8876a67b12f4361533b8a6214d499cc0a70baa114a99bc62905994cd600d80c6a65714d499553318dde1b7430c93312667122457f53318a6a2be2367c4770d9e150a997c80b0c794cb6412867ca657137c584532986ba0ea2993caa90a222aba8efc0d923bd4c9632786c0a64718dc3605321840e4c642a1531f8e12415490fc0d90be2487a8a0c04522814c762998a5d0a6614d42458d56a63745341e55319902a18428a6d14d0f194c5e8e186aea62b046c255531390161fe2988c143189d4c3e0288414903f1a740d08372800f15fc40c881f211e1e7400383e6a38f1bf434291c6a5cf171c2be92e6a2f3016c8bc530d874642f2929d25316f940fe385903ea61720fc2d753098af219d412485b0a2ef078c8bb4a6789ca299a983c35104e14c162cd9200a6070a3c120528781264a1a980c599082d4bfe2b28270a5fb0d7466c52fb8dc6141297cc6e90c314bde3488504a5eb09bc978c55d04814a6e2ea8450a51b18242f052858126171c21a52498b1a011c1ff520185fa090a8e6c58f239944c617e82caa21319343614dc5814a029c1b94db98cce49226d8d13107cd364610287032401360610292009a0f044c311849a99b700341594c9386fe309a5dec7911059206e40d8da11b024a149468db11b3636546c886e70dbe0efc5de82d71b8a324c1c282ab06f2336c25e86c69927366c16b8dc50dce0ef436f81f1096e12f42848db9192604dc68386c71939341e1de8391073a2d8264ecd070a262db2649c3bf068d2ef61de928d1b36206c6c88da11b024a146d892911b1a0d4c1df8c9d1b0e0f04649822b177936c66c88db12535201640588049b6336541778dc50c4215fc1688d9b25e200140898db125ea442432152f58d52) (ReplayFast.packedGroup 6 0x52be447832f12c952b632786c29503195c54054ab922624442b854a9a1622e92a53c22b24bd52961bc8ba4a94716542dc54a1803e105aa4fc205071e0f1aa33c34528cd5276108848b0a89526e1d486c6a58f052c32c92c6a9330ccc27746c58c9e1b12a4bc6f10dc61bbc37490e720ba08941139486a92b0c54189815d0481524e0ce826ea9231b8c36d948ea84b1bec28b9424a91f149c360548d8dc61ba41619487a90e0c62a45c1ed2035522688a8540a90f07b41ba44a3894610e42825485807a051aa41c19507420adc1b854818446089c189547f8b9e37e2a12c2010a821f943f187350e7250940b7547d8dc61b6c1d386c2a8f716542db53738bfe4dcaa3cd46d0ae151de00c8027019d069e19981a6a8eb0e7459b547389464e2aa38c1a1075d407e80f9360834f082c1c781a6a8df0bac361546d87ba0f6426a528fa59e4a3aa35c22707ba18cc2b8487b90f221ec2b84929924e24a42b85469865202daa33c2bb23411b360af84da8cff127c852467b8cfe1b3433d5465893e1352a31c49f2049285e1038a16a8c3055c8eb503b813e09ba39ed03b248d06b6342818b0d5e1cf40d6545f829a46caa2ec52908cd374602f8dd0a8b7516c1a083351531516e54f833b184d4b1e9638678a8b30d7413654578e021512a2ac2b72051514e0b0831891cf08ac4735451829e132aa27c181085d51368778542946b123c2448a34a0eb41d42a0544b8e02304aa24c4e118151cce0a68732a88f085c9ba54458a2e0e5c87c46c58a561b12a21c2b7261951060f68318a297081c1c3914aa0b71c2482d93aaa87f195c266543d8e0a1512a1dc14b02dd1cce100873302dd50a6a14873085f71de417d47fb808e1fec96b543986d207faa1bc4e51a2950d61f786510b0d18162018604a86719441f98586a86304840ff542f89ca1c040b9901f0cf150b60b083169fe30e9436340f59fe203d2a15c4e5190550a63ba82faa84f0484a034821840a0e5c41051098fae1e22665c18b1996473a0d8c1b103a606ca0eac6e30db644220bac4af204905c60ba81d502e150960ed81aca847503c02d8603270120fe41f83e09ae32c542708d70a8432bac68683411a69507e2948464a83b1c0c8d94a278a1e119a512ca2709122892a0dc34315c9506602b8242a367082c8d953eb81324faaa0bd06b0631505629086c0a82713846a2541183420dd2a07c05b04811c6e38d806ea7d3015c9f442318b1e08c43a2c7450b5d49ee381820b24f55036105940b878e50265de867ca80f0d7c166540589ca3542a01c20d09ca052c3809116a803146c24e84c0a7ff1cd40b753fd895e13529fdc6f70c7619e29fcc26f27ef004c00d8084a7eb013c0268318a7e71c0410684e50a894fc60089334a7df3c6416a8eaaa7c34f84620831d18b92a9e26f8aa6a7db3fa42134c83955a138464153eb8376031a9eac03d27a91ea640190988e8f1d1c3d49040a7d30c0c12151dd842647729f3c0990376033a9f2cc6b0682314a93dd25124f60f1a95fc25d0e424afa9f1c36304e14f8619183351871445e88b8544a7bf05bc0ed81a8a7bb046416553db839e03329ecc115028d4f5e293852b019943e687c90592755477638491dd27551fee3fd80689f9319c47e453d58392051c01180c6a7a748f425553d1a78e3b0a9e7ca810a894f3653e84e1175d02de32c867c816702dc00180b2a7971084028930098f7122c63d53c9811602c29e3c45920bd31469e3839106f231429e3cc45070a317a9e2c09b01954f0e01b80caa783188486953bf829a46da9dec051082d4eee5f4839f163d4ee65da8b1b072e2e9a9dbc01b04dd4ed6051826e9fdb07bc7f6495d8af22572079c20f01e54b2627192c8a3eb089c8fa495b8a5a256a970c57725c137ce2bd8df2a5bb15d496e472f891a1cba92ec20724b94ece1a29236978b1a745e2519f841e467a81cd283207140761e0901ca6f304849bc489f840e227a9b1c51326c54ec608291e4a3ef137c8fb503f877a40fa984c58f26114ebe01a83e6a5bf15d496f52af87764aba8adc52722b5468e10891a2908f1c04423425d84f209729d6c393228d473612591cca2c708148b151d1840e47428b9c52322e5210e34d884287cb0f3c1f253ab8e120f129d4c0e121d514962988524a74f4e9c9d4898d06fa23429d4c37f072e22da9d3c979135a0e2c45d53a5844e08949d1c3ab27430ecc9cfc19506e94e762bc8812a73700fc22b9144a733122c5fc425d8122172412e53978afe0f9a563c217158d4e5621e80e5090144b6333912ca72716542cb86f2a607166c98152978b064a5a811c58320454e3e28f938ea723196417c47b38a861ecc23b538f893a4e2a9c6ca53091634ea9c5c1970a114e2637486e30c6a439a9c3c45308b94e1602c8414a707173422953818b3a105a9bfc05503fd4df62478d3288f303642f88478a6f7085c06e81fea6f307cc0f89377a3c20b329bac53501c207fa9b0c20b02dd227e2898540913b227444f8570a56b4ad42728afa8fbb137c9b0451989d6378c28c87dd0f8927ae27089ea85b70aac16d53738bf615c29b8c6e30e91483e1038709241d21263848848a6df035c24685ed08ed4db604d8270a6d71b6c37186c0a6d3086442292671c5714c47155367842e030c845536383164d8a9b2c20703594986108848b24c1)))) (q (q (ReplayFast.packedGroup 6 0x561e10c810aaa6b54d488954b3a9662bcaa9bd5371a6554d640b9534a573025495c5585989a316aac1cb4309122cf2ac0c34d1d0555de725824b1c6955be793824b1d0123c65fd84e11511191e43a84e111e1075632381d52aee193cab7557f951230041a08bdcaafb3c241258e7aaaf73a141258f2caaf301140238e78aaef1b8c37486f10dde427c2175575867e0cb461c557380664f02ab8c6c309721b1a0eac64f03aa55be36d86e309761b020eac1d528f610bc3234e839d06387470282491c153a0eab7824d048e3a0aab7ce7304963b12ab6c57d0af23cb2ab4c59f048151f62cf82970481450601990d283ab191c1f785550db61b8c32686c1053e180c083955901fe07541d1936d06ee51f42ad85590c8e1bc437786e9084e55a4a7c803d05d60b9408a802d285a41cc04588270962382c7fb8e8b1d923afc7508e73079e00cc9cb821f02264502ab4c6f10dde006c00e8059298207fcaa3c521034555160239020a9c3188432154b9862e209aa3bceeb1cee092c70750fb9c1a3b641258e749a0b1eac21a46c58b562ef2323d54f0d8a43ec1d394af28ee341432686469a0b1b6c37186c109761b142fb86e30dd21bc4377909f21f60e9ca6080ab06ee0e8c36d86c10a1e34349c094af0b0e084c868921d0f1e1474a5c94e11a0943ee4d989b12a89417637886e30dde1ba487d905caa8b1b8c36d86c303aa191e32390e6a95b1b8ca564b5f86fa551a362c29f052e180c37186db0dd216f432786c50d861b04a60837727022d7c9d9912b1a665514ab4956b97ea137c5f75545aa8a2faa5afc50f0d8a1ba45af8d0caad35574a709254aacf558c75e55459a6a33745bd8d0d0b565512ab2cd0d067a2baaab1ce15048e39f2ab0c34d05be514aaafc5fb20c253d2aaed5551c29548ea918d34aab72fd42728a86aab30a5c14f55579d36092c73755559e2a092c73e555386522b42a98ce4b0c1239122e7c5cf04da54c42b8550f82a2061238dc81300661c6a8f4c2272a1d02c601a85c904f202448f480b0aaa315f47d9554f8dc61b6ca47c64f291d5536326858696c72d8c5b78c53070e33b2aa5c70526314536383914d228d55263ad91de96c72d8c1c9837d188d2d8e59c837b16c5551e0c48d80aa8b08149564cd7865e335aaa1cc7709ca2a8a8dcc705041a46e27abc75f23bd39ae7358f9f04ea3d5aaa0c37d072631225dec703177a0f2aa78c38719dd31366268b4306f62da2a57c017004a033aa56c6db29592d7ea768b5f0f1e1fa438490d12a4653c25afd4ed16be1c0c7f253e5a7ca2a82685d4af1a1554fe0c5851326c954cea998d12aa7b11ac4db553b919a144c4f855398e0e0f2aa9bc4891a5954061948341159d52bea808341295d54d6383860e8d8b0e9c37186db0d8954ce2448d0eaa630e8c15f90bcaa5f1c148dc42818eaa0a02a96c2130e12151482c921caa571c1c305552988721202a93c7070c16549640b9112989b0e4c1be8c4ca92702ec0608feea51f34ec2448d4aa17b43b4a4990bc973307940fa810a96bf53b45cc831b16be4c34627921c96bf2d7c90e8393251e2ab25ccc3c307961c1c5cc552389ca2baa264c657099154862728a72aa3f13945504b9997320e4c646551d87b20f5c21354318dc60664a18837496bf2d7c1938a78a9ff082c1028a789a0b1cec5c88d05035d53c62a194eba9e235aa685d4ff114d2dae685837f072e2daa685cb9d06fa342a302c59d0c0951e633f947884e71bc437785cf04e653ac04f81feaa374e440ed8358aa33147436055178916343a5decbbd0cf554565de93fa8093012411950718dee1394838542586761394a12551387060e145bc4fb98d9a2bba7becbbd24813de67bc866f1ef93ede7ba8fb90ce23edaa88c2130a8949ce31b850f24e5543ea18802c81eb03d42a153cf8e02195c26f93ceaa1b071410d54c5856e53141b852ad8cb20ca4a054a45891e346a520ca45255a0d041978a40948b293450883271489542e207805ca7bf08049ef55098e7606c2a83c205071e502a533c16314cd541608d84c0aa07101c02e4de98c4237a28cbc6e30db6465aa5cc6e909aa51b4a5c5501a95e0ca444354ff93560c9c4b954078de21bbc374831903fe50c4a0354fd85c20dc2a18c6f10dde0474a1854eb814653aaa7dc703078d35c61bf8b62961b35c427284df161953e62ce841aa9ef18a416554f581c21202540ca810a8153ce2898d24a9e312246ae540b8e06502aa77c0dd00b94b8e2be92e2a81b1c0ca064ceb8cae196467554ed8426081c1068a70a9d7173c13954e9a25a2bbaa73c0dd02ba0172694cd2916ea0e2c67946cda8da1b32a72c379071e0e445b654e3938a137c4dd549f866a338a0d9c38f293e47f40d954e189be34baa6fcd1b09123462682c18b03123412a6ec64b26d5536e2be92d0a9b308141c7949f23fa06a28ffc205071e47fca4f54d78b9a113a4c9c993117e0e3c4aa54d58132025c0ff5399a732288aa69c03f018d534602a8416a99f173c13754cd814607faa65c1290059532626f9444a98f06d4067530d856e4c34a62c1ed0629530e1ee83d709815306008801b019d52fe0b0946b063152f60f78374a977006c20b54b9893e439aa5bc149063149761ee926b13ed41d628b907524b952d62e7826ca967122457654738a3e51caa58c14b27fd) (q (ReplayFast.packedGroup 6 0x491c39b9086a0c30534271943e8a4b1c142924fd58e020cd497787dc9597100c91645258422123c2a244d18682421a037d3a9159601bc02884d10a4a14b4233803b026e0212292c5f70e16186407093a900de014456583d90bee1d2429a870b0b32149401c8085204e06442b48fd48a4b1b9c29286c1039a1b0a292c5810b751346082806f959603842fb8749275214d410b810b26ce01bc29a85f72bf61c2c268406f8dda1684aff8fd520c207fc0378524abff1c2c2aa85bb0c312b2e07093a907b217dc3a485350e16085c20184050c3216d4210810b26ce02e405f84d12bf657fc2b285690cd23fbc56555ff9faa41840ff85250c56403c334830702aa5734afed57f1d8157ee38588370de61a4483044d18dce072c0e486c680df134402c8418800301bc000806cabf3314c19f8c6aabef168437955f58a4a1a4425b86c0abe704cc09383c121fa07fc0c991c0abe3088c14c55ef99b20a62af6d1d3063157ae1078fe490830eec2f88841051957a693280f8abcf083c5de55e587b60f5c22e55e380aa11faa50c56329415786aef8c2918a60e4463655dfabbe32ac1ca8cbeabbf0e341cd8d16abab2444489802cab53020c0258051090949e62469278992709dc76c4055883201543a44c25984a324c61b55a180a2020a362c33f0d895026a0483caaa9f14ac364554d8dc61b5c30c554b8b6616d4837541782c244b481291ef282d489632786c8a22705541a7428b869e0c520eec37b04b21c1c2f791130516075c0ee9224a2271d743ad877f0f0e0d6c0e99112a43f487c90e53218e0a4c8258ec37f163919361ec864caa632c7c5f4838b17a12e6e1bf8b9aa8e705449b4546f8af24ebaa32c65f28c946b62f891aca8cf00cc9cb542d8cc2519aa07c69528e519fe32f867ea42f199ca1651ef8b4a503a8dec3a5242d33463048cd0892f0f5424b500f87b2403a881d11f2205245e1e091ee83ab447c8de40b181621bc437186ef0dd2075484f85bc83ab04f4a3780b103aa1ba49fb95b7122e00ec042804f00a2412c3668827261b2bbc760491783aa02c4986891727ee119c2308521287a4e0a48bc1d5016256dc986946f0dd250f4ad9957f1d822bbca3684d5093e55348738916a87b180c2fb829e97972f2ca98943d1a3954c6192833f19cd50f61968cd4a857552ca1e4d6bab52338e671832d067e334a671cce3064a34526a5cd4b0a262e0a41acf21049239fa058c1d50162108c1eb946f00e601f43748d6b104e5204a3e8313057620d4a1a90e6906b0a7ca1a88349ad702c40ea946f00fa553c20f86e30db61ba432786c1095a1354641d23f1d812a9e641942b154d02c60ea807d0162553cabf464d8b3a15c2058d54f0161173eaea8d6a816351bc98681d500fa1a840768ec70c9a1094aa683d90b3a02c411282930b9d02c605895a08c9b1b8c36d86e90c2a1084a3d864d1d821b0491f84b109a902c62ba80b10c1254c42ee95d18b923a2aa98c8070f3a54c475b557faafe577cae88d1cabbf0cfc1a18adcab433db42be95a0816339747a380b11ed156867308f4b01623db2a98c3e713a700d471d4917853e56844e99531122e245485455dd8e021502aedc5dd1007200c1f055d98bba1eec4005531ab8e3b1c3049530abaf065c93748358dd2209c41a948106260aec85455d589ca2bfaae9c2491d01357e6af8d669a0b172c04a846b1a09574619e8b00ab9f005400e8084ab9b572c4f588a4ab97139426f889cab9356ec76d55c7ab2a3c5aae2c57110f6138448e514588b24512ae1ce3f04f23a3aadecc6f091231d268dc74d0f152f565ea8b2299ff346c67f837d171d2f565ea837d17b956eeade95baab831734225554198aa550459d5531aa6256fe13c8e9a93a7274c4e890a8ab7b09ec13b8e36ab77566c71e55b98c123b62a5fd4bf204956de00b801f010956d624489beab6701449c040078afe001aad8c403225956460b987370785508e0279568a64b07b42844d07814a14040d14bb19a0e1e52321d5911761001e00386428fef1fdc5ff530d820a07560ea9403173251bc85d86e90c2a17e42fa9325261a0c5c4138e8327cb556c760530d8dd2508c2cf912d261a2bbca5a8ec127ca565eacb8f22a64b4c94a018615097610baad7ca7d2b5b13945d955a3ab463b1aa37c6e30db60bbca3755abab3255eaab7d56f1c35167e2cf823e902f205ca9c51398e0a44e430755a997b62fd41948bc8ab4f2f6c5fa8341150d5696a248a9309be2a32a24c4e528913d162e385c91e89568e74582791c754c9637186db26494cc69988c68ab33564cacc9556ab3b2124629558985c60c62aaccba717660ca45d14bcb98022f741948bcaa95b2e9c53e83411765500eace94ad03aa1ba45cc9559053e568418b82850c06037c08582192b12500cab395a31c15500ea0195932b2a568e74587211c75500e5d88ba3176629f4ac89402ab430a4c14f559f9d8e567c70f559da95a5564ace8ec6ab3f091c742559d8dd20754ac4559b84f209ec746559984f255daac9d5931c05565e74b82791c8d565672282791d29564e13c8e06ab2312245d647f789122fe2390c7f70e420972a56c1d52ab21ba4ac894acaaf755ec70f559197320b7c14f831901be561c1a6558f97da12245f9558d9652562e1c98bb0902f205ca95558997320a7c18b80df104e) (ReplayFast.packedGroup 6 0x23eab7cc48922715bde4cb96f587ae0f6c293845ca83f507cb6e56f38a52265aa0fc99707ae0f6c061941eade3030c4cb56ef87ae0f6c2328996addb18ec76e56eb89ca278a4bfc3db07ba25fc8d489bc8cd70f5c1ed866aa4ef176c93b56db8ad615641eb83dd2db61302866d0cd2a395ba645a8db9118d5b9e28989f6adcb138443956e39e563abc16a8ec2adc30f6c1ee92f6aa5f17b4a9756dfa34a4742465c5170a22232a4b2c3d907ba196432b89651b72267ab6ec99707b60f5cb6e845cada35b444d156dd8a52009c1eb801907b6031c23056db8286194ab6cc3d907ba5b5e0ab84d6acdb0f5c1ec966d08495b5630196d492f725ec34291a913455b561ec83db01d6121a808d0111e515b4e2fb847eada3065c88f56cf842a48d2b66c343067e2ba2b65c4e515755836b068490ad93511459056c79646511460156c5856e0d3ab61c5a10cce4a8ab60c2070a265132b5fc52108a551ce03b9472ad7b029422955b38bee56ca881c51b22055aee272814b065e491ab5cc7cd20c15ade19d8bbea84b0e74a1256b5881252fe33394bea873122c7884d29861250e2684c2ef069d31ee53e8ba716362ecc5da84e528892e6e241966896d334a45cd8b69072e34225cdc37d173528de63d8a36a58b15549624c0589163012b59d4532d63049481256af8a42406a224c0e5089155b6ab68eed0aea3baab56cf210ce23c927e4cfc91f8d5aae2728aaaabe70854af956a98782038c05281fead4f2a242728c00ad4b174c1b856a3814e1182b50c1c92909518e1ec840928c615c27c6c4e51521336e2bf85791f190d4e762866f1d91097e1a98cdb04bd11262248748960f122c583473d89be0d0c0a6873d20c15a7e2fb94f8ad3b0384b2144f3831613cab4dc5b308495a668568426ad2f081c28985428d9f122c06b86ce993f0cb464f54578422515ab4ac15528315a4e5d48a3100ca2a82a29c66728a55a462019640acd359a485652a5848e4a92b47c28504b9587e2e884fb08a1544e05385d504dd05ae0b5878aa28f0df48a354e58a2a332a901c5f7081e1212279c2070a26587c90184f2969f2d3ca72951316c15a362af85570b7511d63c787b5091a17b406b847501ae12343c7872d01f202ac23151e38a66478ab45d1e1059d5a261a790288337066c2528506ad0f0a5412044d389a6106ab13c35f059d4bc6070861308062e64213845729e9075e01c962681fb0a3c978879281ef03dc0eb80fca6674ccc57c568583da0dc2b41c6fd031614546c0527981ae49e2b40c661062e0c6415d834e8edb08fc11e855d276d0e161c2876ca99b09ac04f94cc8d130cfc84344f189e613c43448434a63317bc3828525091e4c62b3fc2e1069d59f64cb89950059225e44b8895005959ee2d58252acf359e4a4c8b00acf30cd41a08abca41b05c4105920c8563044c1584d038dd2508c18b4c499a0631e41bf8c489a070e541bd8d02acef51b426c81ff023649a27e5c57d0af215fc7e54a3f947e02caa0dc33f283559d658a833d1a4d59ce14c829eace30cf458c566f8aba15542db566d8ac215642db566b8ac6156c2db55f1844a57c2b34d0251fd1599e89691ef242d599615c8310acc7160c2cc841d0b75407e381814d203e57eaae1d5c31dd940261de83bf05c20b1a39bc4e50f1620943e687350682084c82c870120c20534afd87dd0e6e491c2bb804720114b860aa83bf0de64b848c5566182aa0efc33392170de64b8618c834506d64de22f2c5c90bc9441e1f0910725c1597e10f8091001d59760b19020a7931c9c9e44b5996b2204ab2dc4c50801546e30f849a8eeb115c01f80c88edb0c8c15586870c761dd43b682da8eeb1dd43be951aacb347bc0759618a0b3149482c95388c030f0430086f2acaf0b9c814564d8b32104ab16c19f2c9953ee01b962ca387127428346af8d5e470ca7d56558d2a15c4222850aaca7068434e837083670ccc0d956518b324a8ab27c40321d550fe36d86d9287d59360cd802cac9710fc290845cac9317dca51537183da07d49b8850cac8f135c26a81f50dd21212b22c217211547168e283c6a3fb47f41e34cbd88fe12043718cbca35306848d446958d2a1a642b856438bee1d22b20c0e1090958fe2cb865f0ae11ef614791ee8f4b1ef43d247ad8f761eb2b1ec051083e0212b1dc7d30ff158e601d841f2b4158de01e9144ac6b100c9d45633813a032ab18c7c70f360f82b17c1cb199158b604e802c8f4f1f4c3d3562b812e02743a4562980d21c7c3e05627823600b2158c6230561589603890baac47171c21b5621806201a2b0fc7050a85177e353857b0bbd416e109905aac3b293c2458d2ca68b08240329344a537029c94d561980b65862b0dc3a70d913f3600b8025019509167e68244ac33169420b56178cc6136a8eac36523a958562ae85550b75584e317862b0de558462cd8242ac1f2bac527806517d558363de87989efb189c31286f28407083c3818f7d079506be101839f015a06ba251c6950945582e3498374ac130e547f25607841e0dec7f2513581b244d2b02c3972a7d580e0a683410e12580610995ff87961e2c39a9360a0131e2c3c787cd0fd24184a4e92d720121faa39bc33d0e6d183e2f6848d0c1d49961079264abf7195c271867ca87f100c84d81f509094bbe107806524cb499407d473780ca))) (q (ReplayFast.packedGroup 6 0xaae25e814305550ace1a086f68557051c1ed83dd10a60acc17482f11eba3d6c28b88cb071246a445c414780560f5c00c83d907b60f7417b85611b7251b4b6c86e10a0a130415581470c9e0bbcb738d0b1d850aae17b81432db61584b6c83d907ba36e417b856b00560f5c16584c1237a18dc19083d907ba158426b82f728da5b6437483db03ea121c44d86e10a0a052432a8db90772229c4b989f309de262c106818f05560be43bd8777255e1dbc4a382db06f207621dcc3d907ba158426b82f728da5b6437483db03ea121c44d86e10a0a052432a8db909ca1c0444388a11106222c1dc868b05564e443bb87790ede1fc416d85f106f2076443f456191261f2435782f70ad615642b383d70ac20f7426f88cf098204f427786532dc227cc45183991251228ea9f87390f121bdc9d5833111f5227618f94a690e321c445e89e691271f2446386af040e0f7417b83d7027a255c260856b0ab227b432994e30e025b844f4818b0a2621b4a268399123d21b61eb83d9084e59b403e890f127d1f2609b86af934e227217bc93b0d5e1f2417b84e111250bde3e482f70dee04f405582130e1221b41e5878f0e7626cc294851b117e264c9b189bc90db25fc4aa47c98f920bdc3b580270032032c01380190a52031a3e4c86d12761abc27088a3219a22f444d85ed0912143c1eb83d90f9210942d4932090db24ec357886d134f137c27088a691375bac44d486d8ed624ec35782f7015621b426f89d70a4e14a44fd88cf121e484c4f1486d92761abc26f886c929f0e5cb41493b92760f5c1ec8427129e0bdc0139030929f269c0d296d9129d269e1ec82f7004e0f5c49d93b1084d24eeb6c89a711251abe37b889d05ee02ac287813d12ae1c244f683350396231c35791ff127627ba357c3910c760cd438183db07ba08148ff86af030e062c340850d13d124fe434848b13b924ee0c5851d13d123ae274852e913b15ac2ac85670ac2227427289ec85ef23ac17b84df13ad19ae06b80d512750bde17b96d90cd600ac01080270032253c49f8896929f253c272852910e5253e29488ce8cd70f64a3683db07ba135c0f686e10a1a06944a7866a934f13944e2494fadb200ac01080270032253c2938896929f149c49fc4e513ad249639c878924390f3639d83cc923714a429589d88f9300ac010802700325b9429484e1112d1f160ec893e8ed701f4a8e4765a54e57aa263c3b5098e1e3c8b14519805600840138019112d126e37e83c4879b08148c742f787ae0f6c23089ce85a707cc37942b385ee0acc1698771063618dc1ec83dd05de06044418701041a4b1c964894f1b72255a169c2b30ee215ac015855900320b4432986a10302051c0d283db07ba3c1478d85191e3d0ace17b8853004e159c1eb801907b63b04159833505a6076476a826f079a565a159c0270ace0f6c1ee8f051e363c7c089862309d6126c3e487c50ed61ebc15992a106a209c474b43cd8392117406742f785ee246c1e68ec105de13ba1e6d4c3123608843b88027079a0f5c2b083d907b60f7425e89251dce3c1478d8ef71e4a044c2bf87650c820bd440c90c31cfe164c3a0906d0b963a5a492c6230c423f1248dc85307b60f747828f1b12363b541cc839b05ae146479284bd1e3d246e17b8ec105a21dc40158019123606040e6814692370f7478d83db1e0a0f5c48d8ee685ef0f5c1ed83dd05ee3b9c7828f1b1e4a12f448dcf1f134e378c9a18f228adf041481642f787ae0b5417b856f05ea246c3b28ee692370f7478d47658afe18843b242f785aa18841eb83dd1dce15fc73f82f71e361d963b282b08f5711ac9d787ab2509240e0ca836c90a70f641ed89ab0b523c1477b8f1108d6246cb6a88bd121e240c4299319124926ae013802b00420064aea83d707b210924d3c3db07ba3c142758f1a93471bec83a499f856e0c4c18886e12d0923ae1eb83db08c11dc6a8e87710ade386447585592a3a15842dd48eb9e4223ac4cdc24b1cfd1dc63b88e18932f082c38190908ee354741ec83dd1b7226ec3b8899713360d1437b8893138a082c0a687032bfd266ea8e8ec1132f23ac2ac856107b20f6c1268f051dee3c842dc8f11121e54f23b8d51d12aa1dc437b897f866223aa3b8c3dd07ae1dc431b84c10dee25ee2878d468ee30f7478d83db1e0a25543b886f706f2351c275897e8ee3255437b82dd0ee21e2c90e49778afa204a49dc93b2daa272a4b2c20b067a54e2024c593009124d64bb8db913dd22f61ec83db29e9217628e96e08def1bdcb7b89ae8def217449a86f7117a143c28896d090bb0f5c1ed896510ba25ec230899692cb123c24589a7121e266a49ac6f7117a5bcc37d81d9126a5bbc055897b12ca21724bdc6f72de222f24b2c0d5111f084490885428def267c4d586f712ca076449a83bb07b60f741038517111e15043f087e90fe649f44bd499f83b224d41ec83db0bd217c423f899a911f137c272899f2db2223a487c3d907b65b4a0ecd6f7283e26bc0ec96fd2dba269cb6a899b07b20f6c48783af0bb63e547cc846b1f3d0766b7e96f7283e26bcb6e89a70df25b544cd85ed117a00ac010802707ae00641ed83dd2352268c34285152cfa243c2ed91cf106611840558ccb03b21fbc4b289aaadfb507cb7b89af117a0e7c48756dd85365b72b73c8cb2dce234ab7dc3370676) (q (ReplayFast.packedGroup 6 0x122429b88c32222277a45fc1a910c226644d288bb134212242898207227122e60d488bf1171231e46388cd13e2062c9078922918f06a4430921d23761e3c244873b11864d8c4ef48bf818622bc05580250ad2218422988c708ba143c29388be918f030c457810501be57c4113855b0446158c11283e90b723a0c87d8ddf01620ea41a4889b2c1522e60d480250ad22184229855b0ac6089423184610a1e149c29484b907d222bc2dc89112b8e565ca999255117209e474d866f1d3d2316ae28ed4917f22e44d2890d0bb626b245cc8b9119a27e4b4189f091731c1c45c88d113ea22f60c58d809173176c4569683124122d6105833d07ad22be1bb88931152243445d838712f122a645488ad06fa242a454c37b072622da453c22505ed228e1128893274e5722450c20f2a71226e1138223044a07b40f795ec912f24344d6838912f1224e113822506da0dbc0f786e32be1222eabb8e0290fb089c11182250db21b6c18c81f5053121c611295c7122921a619e92ee90c303ac30195f0835324e40d489368fe30894ae34321844a565a0d4c1a90fe224cc19090d10a1e4582190c32110fa13944a24321864206a44a18901044a571c151848922e224f2190c32103521fc44808933044a571c29b921d0f1e1e14430852706421c2c0d484631b762f3c360936b086240fc34086911262464c4a04861864206a443486bf22c10c8643889410642148c0d4886090e3252428889490d0a24cc37e87f110e23f943c4881d0f1e1e141908869111624c41d0892f21562512445c9490d0a0c840d491930862221e29484629107050c9d24321915e2524190893290ff14641d741a98fe224cc4928873115e02ac43887f126c6250428c8931031206a2439c0c3053921c6109893290db084ca9a4869853a21a43f8822512025724061893890d30a7c3f882251202572400b8025018e02ac457886d1292089c2b490bd126204147068933040a088c73a88d721f6091c30b83c30f1e1cec8a593630a1e21a2436c7f112661bf4b4189410a3224c428b8b5e8fe32404499837b072a0e3449889490fe224ba434c6c70d222502432c0ab16bd21868b0893690bb1be42ed86ac90a71be493b4321a2c61e3c39d83208a33068428c4321872e145c10383212c0a4d944988941030e14623f8c227044a0e8c87647eb887233323eec5fd05311f2e38192648267006410c8133238249a405c810a8f9316ac3b747c5840e145caee477b85820dd23bbc701016d1dc61b8836d0ba637e23b7c213091217b41eb476babf64aac830455989c21562398c28f053d1c5656285db15911c3e8bc86f7ad86462a357c03b010519e637e9317078919ae38492648ad70e445c945678a2e212228cc227044a1a741ba44dd8a2e1ac21eec0eb01c20a721ecd43f21690f5e383931a8567084424791d8804f1c2401341d981ae122c892949c828f1bec2a040fb8cb20ca433c402b8b56502a010c20b2a71006600c81d92dea275a00cc14700320084b6c802b0ed61dc4436886900be0844a2b88f30fce1fb4395879101f61a2406a87c48057006401096d9137500860ec96f50a32051c010877107b20f7426b814928da195402f81d9041a159c31b864f09ba50ba013d35f2a21008600c81d92dea273a00cc0210056006401081d9004e0f5c1598527026e332423342b3828e1dc402f814710ca19ac108912528ad00ae0ec802b2cda243cb7a88650916272a015c8610916123c4db890f1381008600c81d9027a1c043b5885d028e0f5c4aa89bd026e22fc4898399222226cc05591f880330764159802b0042009c00c96f5112d0be6380889e85670be415986f7029a051c4cb4567841a051c1eb83dd0ee2130402f850f02da4454aee45618aee1c543f543db841a445a17bd5931c3d07661ed892d03b20f6c4af89fb0ac222a417b81470dee1c0c105838d0e2115860ec83db13f6257c0a386f7066a1dc44298181071a04dc1d98f5e8ab305349b044dd89ba5bec46c44dd88e2229c19c888288e30cdc1a184ee87b707641ed86f707220e5448343db8dee07642b585590ca6051ca6183b98a1e434216dc51721a1076609e81d885570cfca2241d983b20b6c1554321871643ca16dc1470a2e1bec10385410fda1e448b186f685570aac0a1887285570aac0a188ce855708340ec86fb028e0f641ed83dd05561cc439a87cb0fca4fcc2a0850f02860b6c46591a9223e141465e88b903da1b84462927d09ba11c483088c685570f641ee83211b720acc0a18147118e0534155924686430c841a1832f11b90c861068147028605bc0a588b485f3051c155c05f0ee107660ec814311a507661ed83dd03b2062c0c489f72352263a0ecc147115208344fd87010556143c2a087ed0f221f8445482f713f6083417c894b09a2076217cc3bb0e1e035406c887085570aaca6142f787b20f740a6814b12690aae15582f7123657944ec42f7855627ec38088a9041a18dc0a388d305ee143c2a087e5104a0be217bc2f703b2252c190882b05f30be41a188fe86431c04106814707b20f6c1ee87e9113e27dc88f8505197a061c0f686e113ce4abc26e814d13dd0be6380814707b20f7417c42f78e0208340a383d907ba0d0417b82f98cf21f7432c893485ef051c415882d0fd21e4444f83c724ba0df44c742db87b20f7432b86592dd1) (ReplayFast.packedGroup 6 0x39d224dc7db11a221f437e8227044a0db41b78681032a146444b95bb09ba47243588205107622ac3c883250935137637e921d0f12207426e88d98a222322468c86912c6225c1118e7501e608ac471489790fa1f6c1138225072a0e7c44b8903117521f63ed8227044a26b443e837b0726263448188d090fb1f6c07988fd10fa08ac4ba8869131a235e12c8860909b1bf4af5916310992316109820d1119228e079828505391f6e45187db01e60a142b6855b0ad2158c486892b11aa22b448586fd06fe48743c3875b110e0a7446b913512324ea446284032955231646293671229231600c801f0ac610642b6855b0ad201f446248d7844a3a34113822301e608ac4849453123a15b42ad85690ac60a2493e86571251234e32a94b6919f2634288898491471f6c0d293a71256243448591630312145c3c7873b26c9221e0798285053d1f6e4958227044a0db40ca888711591d8e3b187da910f221c1cb890c910f03cc443887d112708ac46a488790d2242243ec2231ce921be10291c890d709dcaab4869844e088c112836f06da1b84a204867829a1bec1a18657285e491c354948890c7096446f4861844a3a3242bc2252b91215641a8ec0909f091c73f484b8ada089c2ad85690446158ca29872f068a5732397c2270446514c2b6855b0ad2158c5e395cc879b092474241a98c9e586a079c1a901e60f34397884b0916213a397c861053623bc24488f6879b03cc0d48225079a213c14d80df2be2235447188f70bd21b6c37182130e5e237c1bd91bb2a6a143caca85db11da041406188fd2806526a397c5191126221c47a83771156144c8dd43cd879a03cc47143cd8e5e06a4079884b01ae1c2411288d506f60f348ce472f81e606a439783771126237a397c1a901e61cbc42580d70e12089c1118225243a46743c780ab0fd221542fc88df053214640f788f52c16498447e4855844a571c491484b90c223ba397c70904222184113872f2376487442589830a32277c2898511118646f44f2484b8f1a20443c787b50e5a143c2f68475210a4dbc308805f07f216a421689b08e5f21841bb88931306242c112884b0e5e09dc74a484b844a09d474a43cd8156571a079c84b01e6088c11281a9079a17e414c80d30422215438488571092150cab187e700be454242bc29b044a21842b6855b004a15a42b1801710ae031cae388ad0a2e245449594ab10bf0fa446b4857844608942fc829901a61c24434885f2b8e215c055889306ee467242fc56d0ab615a42b1813710f5215e11295c7015646741bd838d111204d44a8485583520f3414d822501e6212c4308025002e2434ae380ab018e26648fd872b0fce04dc44693f31351212e0798223044a06a41e685f9053207bc14d8861044e216c428884b10de582c42c837b2376143c385821310a200942b48225002e571c30c8fcd018e16a442f886b067e4f3c433915907d24e1a425c29b10b621441ca91bb0a2e212c42640f383520f3407982230536217c43182250bf20a640f788d310de215c425c29b10d6215409b82230536216c435833f210e1e2c41285f91096233c2d48e830c3221f41a648578536214443080250ad2005c06388a3075e1464229918c90ab088c14d801f002e01fc112885b0bf20a640f7822711b2186436b887d06ea215c42c838510a9236602f833f210e1e2c3a685a904a9215609a885491a7216c435833f210e1e3c39d878b104a089c112960b118e21642d488cf11a6212a46bc0250ad21184b5f846691a7214442d8025044a005c09b80c7109a43d429b9596919f1c2411382232bf61394433946928a6215a079c223044a06a41e685f9053207d40f380d30536218407948cb9bbe0bac3efd60b075103ce00f80170916272448c8999136a1f7c03f89e100be1c2419f80f3026e230a463c70b0c311f7e4cc8709044e088c3ef945306220c644ed831b0caa421c4f0878b09be209433e85a9237d1f7e4cc896b0fbe22640c28871827a0d223efc7df0f161cd403296bb13c10f361e688cb0352231c7e68870918f274443089c90bda088c4ca88c710e2084c18d810507ae16a4aae48cb835221844e4848913a1231e1119567020a21c245cc88d09c22672457c0d724c9220e1f48424879b0f3415346ef891646ea1e6c1a9044a037caf886e3079a146446388af0dde248c43280c311065722432c9a50e1227e44c38923044a0ebc46695c90a2e2192377c1a9115e146443088cb0dde0ebc45c8919121a22b449584890a2e46ea45cc1a901be57c42f4886104460894add85db020a26b44f288d121f612242d4914c8ddf06a406f95f10dde0f0406182170a46065c08588b908cd22be1bb88ae9197037caf886e311963b6c457c8af0a46575a465c51911060eba463c3cd0a3206a406f95f10dc61b6c0588521118e1b1c23380c30751231e1e685210352037caf880b10a321b8c37786db07821b1c1d480c3042e065c08588b9803e005c813935c910f089c112939e879b06a445c83cd018600942b4886108a6221a45fc2132df10f360d480df2be217a445788bf118e232c46789f1243a0f343c748cf840a06a406f95f10bd2549c2d585e9233606a4430848913c1232e0d488611186233424491ba918f231c05580250ad206a443084530a1e118a463c1a901be57c42f48861118e54ec38382132a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x235c12c88ff11ba240e4818885066e2532481c32b063e2202480c88509c225b247fc017003e088c741807f020a236246bc22511fe0d3c46b8e8a91ff06bc11288d705d63a2a47ec0b1118d23ee28a91c691e7081428a894f04f2471a477c20b2b2123760798285044e088c2b18225062252540f686e106ea26241a1888891af088c11288dc8937088c113945301e6235c4138ec11ce608ac24d48dd9cde092474d48d9844a568a46bc223044e233a469c311292a07b4370837491a303cc111822b064a39ca446c0f30446258c446822b065639ca423c22b108d07763dd8490829f053c0618017003e077409b84dda322021217dc2fb08c1053e0a781dd026e041426e48cfa8a60d3226ec225112a13744ea48cd844e3b947528113118b188c15a47819b0e36f41248d948ebf392c74d82791e590b4e0f882d2878f089c11183490f0222da0eec137044623343af8e83063606bc1bb81dd042e089c1a69453119e422c9d49367039e0fe4ab78539132a23141e3878b112a2754b5c89cc919f088c7418227069a514c00f8563083610b2466c14f044608943ed95ab018626c2464c2071345214e1c488528f930cfc3e447ab8afa1eaa461c6912a3122ee1099058916f4e940d7477b83321dea454c7092a21134e2d084d2914b03a490148998242589a44bc1532c491dd604e877491270564b3244a38a36128a224c5fb089121f608c900890e7006414280f321f903d610880f4835b14540d64869864652c20eac51b03a921962fc905c90c3557cb2041b3841606ca42fc3412819216e19a950690b30d04a0e4857840241c2426c0e92a0520ee193927a8fe31c0ca3447db8ab6158c2dd475f826e1d7a3c1c2eb06911e0637083188ebf16a40a781af06ee1d7c90e878b0f0e20943ad878104261c240d78377044e088c44a89d52afe139495695fb12d2514c4e6478181e6089c111822501864d9cacb878113c222944f5913528a608ac4b8478181e615b4113855b0ad2088c2b184e52b962264a299135045622123afc225132a030c4d4888d09bb1394acb42fb88ce148c22941dd835e07243f8814f835e0ddc0a781dd243a24320eec0f3044e088ca298909045615b42ad85690ac61e1c3ad9135123217dcb4894aa829f07740d7837701e62474484822b029e1974486921d064a0bec3c541dd83ba06bc1bb84dd121a084c90e878f0fd224ac485875d028e1464288892089bb0d440ee81af02860eaa0eec1af06ee03cc0ee88a300de137412c890d123217c406c828d045624243ae90d10a1e244448a80c322c11d76113822328a624742b6855b0ad2158c26f892889bb228c11391bd130214b4061916112f90a1e2be85dc83bb03cc142829d035e0ddc079806f03ba243490f891883bb01bc38581af06ee03cc0ee899923be1d743aa827d132202ac42f899483bb089c8de81af06ee03cc90e87870eb6477c4c189c922ba14b4afa89de835f03cc0ee81af11ae1e0a0d7c8a3050e1d7c06181dd044e08940d790ed09b907761438227044a06bc87688a30f060774061878106f626023c0c8a3050e0774061899483bb1e0c0798781035e089c11290ed130209640ee4783922a1e0614381af12b6228a0eec22503b91d7e1138225035e43b44c046b181c21d22159c70505651376ae4890a893725c4272888486af143c912428da43a41dc14642898a4e47aa143c4dd050e089c11281af21da22a4486428789ba22b41038227044a06bc876890b0312126c1138225035e43b44858ea306ae03cc1118e75050e0a243588909121a03cc1dd822704461c2490e878f0f0e078446987ee8d63224c07944f58a26419226ec49b09ba089c11281af21da03cc12c88b710ae02aca5784f5243a25e227aced1044e08940d790ed0f1e1cec9b189850d221484363870b199e261c244898289bb089c11281af21da03cc12c88b7072625e224dc49b044e08940d790ed09ba243224dc227044a06bc876849b12f2137645488608937126c1c388608937089c11281af21da22ec4548e8c83bb56ec1128e9c835f03cc142829d03ba06bc24d887d0fb603cc27a875f04b21374358475f8a2e22da27ac5171175137643e81dd035e13743af849b112e13d43ed475f83ba225c3ed8225295e5722358c1dd0936225c43e87db044a3d4c2ed886489eb03cc90e87870eb61df48ef914f1306472c46141dd83ba126c4c087db01e6126c4bc887d0dfa06bc2878897044a572405580c310b2467c467848b1306461c4be41af89361f6c0798285044a06bc0ee84f52b7621cc4c044f58fb606bc44b82252b92072c7d441dd8fb6225c46b80f2835f06bc44b87db044a0774add94af0a363b5a0eec8971db506be3ed887d112e126c0d780f31176232445b868504b248a40c781dd0f061e043be88cd0f0a1d7c3c384f523be2134218969d118506be24d88970fb603cc11281af130a096474641af8936225c43e87db01e61a140c586b112f209648e587830f021df439d87850ebe20cc0d784f510a6216c21889a52d3a477c4cc46b18316225c43e87db044a1bf410286b11b01126e44b887d0fb6089c112851906da21a40ca88d1093625bc45982050a2a5a0c358d59b238d126e113822506da065428c887d0936137628b88d88937089c112836d032a126c05580f311a221f437e8187112e088c6c088ab0456) (q (ReplayFast.packedGroup 6 0xc6245bc6d70e1622da4a5c6912829252674482791d61251e13c8f308ecb083c0c587648e230534388494591861b64494494389c6517a308c7050c21208628a88209283005c476493f893a135a024c14b029a012249ec01711a924ee02c937e92731c148a44937815a467249ac7ed0f221342499c0e9005924c61c991ba925f149c364492d817202fc0a8492b8a222fc2494c49d23ae1474a454821831644bc8848820924f47bc2419618924b115c82f907d0d324e6c28f84b52715248600b88e2923f158c2cd859900ba00b248ec1f32cc1246e1b383ac92330264a634133824e04ca3a3c0bb021501263a38048922b1674afb49138a52065c0ea8439018a117a488c3352a2a49fa00cc01928e5243e00c95f283af00640eb490d803253ea485c0192ca91a5600c869492130064b1f4907803258b2482c01920f1240e00c91f0920300648d748ff8032552a479c0192a1d237600c91e891b30064a4948d38032532a468c01926e5233600c9368916700649c448b180322b1a453c01924e9227600c9266832300640c8488d803249a2444c01924ad221e00c91e6910b0064885487b80324142428c01921511da600c91f48ae30064653456d80322b4a2b0c01921cd126e00c9056878f0064837433780323fba0a8c01902a10c7e00c8fec82bf00640af402d803200b216ec0190ae108b656084ee80c315b42ad85690ac6573200bc0f3050a0a7400b808900c20c94486414f88721ac2030c08905ba01841168017035e0ddc0798285053e24340a78885115a02c410283c30f161e1c3bc875b24be44d448e89192d222442116c1af06ee0e841d18519115a24ac490890d040a458c28a818b254d018600b82dd011206bc1bb80f3050a241418f829f053a24340a788ad040a0f0c3c587870ef21d6c44e9135123a24649d484031221005e16e8089044e007c11180171212018448283c711122f1c43c8337110e126c428807f0ac101860448223044e2424a29891d01e60a141168927110e018414e456180ca388a030c08906861da448584e30cae053416882dd035e0ddc07982270446053c44288ad121a1a8410081890e06217c42c83c500c21e2c3c7864f1ce23a1c3e692af0c421584830476989c606bc1d083a3115a24aca22890c85bb1da419080f3045602240d78377044e088c11688a312120b74486884b0622249c0a48b9900be2162116c56d0ab615a42b18909045a21ea442c1af029e0eba3dfc9c309be26e23b9d5b513691da6079822b0112089c111890928a624741e38bc710f2249c23884e31d81126e0a7849a8ebb16ac762449b875206ba1e3c089035e0ddc079828506360a7c14e890d124e053c38183a9115a0f1428c82050f1e24843f4875d0a265772190c0f3045602240d78377050a15b411382231212514c48e849b06420c6c1a7829f053a24340aa8927029e086407f83c7280e195c45688c7040a1d742d4940a864306bc0448223044e514c48e80f3050a158c5e3949510f2249c32a84e306424f5224dc0890446089c079822b1212514c48e82850ac608b443c82dd292a249c32a84e3053a0c860d78089124e0ddc11181051d0616a442f890c85bb0224111822701e608ac4849453123a08b443c814d035e0ddc18d890d124e212c10588590cae092ca05422d844e088c1a28bc6811306bc11682eb044603cc044822b1ce60c9419689a881130c841138223178e228c116822505ba39bc044807d12cd0b760d7837701e609644b0888507421464459896f11e6258a116c0f3050a0a741908227044608b45e381af01e60a1411282dd0936237412c876912c20a7c0a783b32142582a3b4c0f3044608ac18f8e7289370b741908227044608b45e3810511b20cc418f896285bb0c841138223045a2f1c4a688d112a50a0e71a88d31d0908b60d780f3050a0a7c14e814f075214641168953035e0ddc18d88b1040a0f0c3c7873b2a7e2562116c225044e06bc0798285053a0a7c0a783a90766582c349870b0a320d4419080ed0c0e0c6c0b183770ada00a400f855b004a088c2b18017093616a42dd834900fa0bd4a299177095602ac06783e90a4e109c360841b0c6e11a416e87730e9e1d5c12a824f050608b439788cd1dc61efc3b4472f8afa408224dc019035e03cc142829d053e053c1d483b30e1615b42ad8619292e0d22190c8a30642126c1a7888d020a1cbc48188d8911b228c24d834f111a229a46ec223044a022473748a78446567c11288a711b2091c46bce3511a709e4737432186422236055849b069e03cc14281af044e089414f814f07520ecc28c88892c1622340c388d112de22cc45cc513241d1efe3df8490910b06bc4b083a312e9126e0d782eb01e6088c112849b1ce639bc12c88dd111a234419e8884893703cc142829d053e053c0d7822b09360e8c28c8889111a2214459897512de0cf44a780ab11b122260798285044e088c2b1822511a5126e079822b09360a142d481af06ee089c111856311ae514ca4a86551172212c0448259111225e442f8988811308947458247011122e60798285053a041445c48d781e608944468961110a096419e8e8a91730894acb884b117224041a688d0893723fc24d82eb035d126e47f80f311ae096424d8223120e20d446e88b9064a2402483c0f304463b04739884b0456240247fc34f01e6) (ReplayFast.packedGroup 6 0x1acb0993d28a9b00e46f34535806e37d2298c483240d131623580472c52124208fc06b1276105a088c5770c824c4c2d840b580d6544c06f8cd9257a17540538225021607fc149803b223605440168085023e107c935964108a501ae29a898d1b76044426283df1b5e01ac0558035016a4f2c6e18da709621eac84c8dab13521e5499d918920065a3c6c7406b9b061314035857d1b8501ae26285311b7e0f843cd880b139e01ac4c68dbb1b6e12f46e3861f253d14c629a8111279614c46d784c50a9a013c6d38dab07c211ac3ca900b257203f46c7454d8a6a04449e58d891b4e14c46d784c51b560f8481a86dc8017153c2a6843500160ffa4cec609205d196e17683b2892b125432d84ca932f2e5c2728a769323139469149799aba122c531466d8f1609563a68254822326346dd84bd1afa36dc088806b131a36ec6e3899d0ce612ec336495981e24082375d0f9184d14c64c68dbb0a6214d49aa4533841a195c9a641119b6e04444bc41f983165b02088c98d1b7612ec03581f909de19bc6df8533158204ec4c68dbb0962273c0888da283f304f40fc43fd884e16642db41f99b2e0ff44c68dbb09760b8429981f90dd614d41a6969906311b962ab85b68cdb45046d144c59322368a24cc45b20450ff6035853315de04f41eaccb705ab137c27741fd89162f7a0f5c6a10765043e2178aee80d7043c03581eb07aa0b444c68dbb039a27046c98da712b20b52087c98d1b7635846db81fd1afa27346d983d51b26272c6e3806b03d6268c168898d1b76519c3ca87a11356596c6c48dbf260a07344e0406b9b6e07f44e689cb131a36ec0b184bb00d6371c6d98da31afa15fc01983e70f2a1e7c3cd87a10f861c7c3e989ab021d01ae0fe898d1b7612ec0b189cb1b8e368c6d38d7d1baa00cca3380450f3e1c7c0358067132e03b46df89bb1342006cb178d8285ab360c4dd80b483fb07ac4d183d505a226346dd81cd007206046f58d9283e714a41d941eb9396371c6ce89cf0c3e268c1ea82d1131a36ec6c981191322368c2bf81eb1b7e02d46c181cb290a36dc0c0866f1afa519c6e1879b0d4e4cba0f5c9911b460f546c989a303fa1e543d081f31b12166c17e9305218600440f541fd8afe0f546c989a305a226346dd94671afa00e40c08deb03964ebc6c141f39b6e273c29a81fd03d64f2c0f941fd802226ec0f9c9ab1b4d07ae6be89cf1322368c1ea8d93139a268c16a82d1131a36ec37281f31b6e519c3cf871f022237ac29581cb0a5207ac6c482fd216e49148ab41eb9b0635f4019898d03fa07ac4d08daf021603c498e934714c904466be94670f361f4c3cf871f0f2a1f0c3d0803302c604dc0878045135626840338da71b0603b499a89ba821f35dc30f898d1baa131402390a709320ff4033866d021e044406b848b042244742a149cf9b6627364c684b11b75268e16a8d9687ab0f5416b89799396371a3d3ca0d09be28421eacd9d05aa365c4c68dbb097a0f546e381cd09620b446d98db712f2360c4d184bb1b4615fc01a89c113761e9c6d349c180223f4a4d1cd83131a36ec2588db302c606046be80311322368ca3387950f3e1f0c38f93531baa268602289c100cd26464c684bb1b7525e64c68dbb1b8615ec4bc8163030235846be898d1b7612c46d981cd0066519c3ca879f0f861c7c9a98dd51b4e01144dd8067003603b46644979931a36ec0e684b11b66521425d801d1b4626ec6d3963126a51e9e6d8935287ab0b546cb898d1b7612f46df89791bae12c41108db31b8e0f543118db70cde268c350863d1b8620644d0874085ab1bac18d898d1b7636dc25882d506720cc40fc85331fc2348c18b8229098b36cc2628dd485ab272c4c68dbb1b8e0b546ea84b11b6614cc6db84c50ce6302a16acdb706361bac0fc8229062e272c4c68dbb096227346d98dc70ce62ecc3d389cb05aa364c6e382d91b3a0b448ab835d1b1e25644c88d828f4f07e40f5853502c606149e58da713561e9c85349cd93960b541688dbf0cea02d44c68dbb09620c6c37581f904520c5c0f58db31b06364c01e81cb023237ac1658163030a12ec2af8da321264c246d3963b214d272e4c6933e93930b944ac49c58a2e14445ab49c181e236ba4dec143199126ee299853513710b5616a8dc69373166420d49b7898a26ac9589288936b2bc42888af69367030c8c849af87d216ea219c4331a99268e05a89a2935b144459349ab898a41024d4cd891b86369c6d18d831b6636dc1f284c51761269e0788b58934b588c006951a934737dc6c149a18b8e17246d5933b1b1d267630d861f1bfa36ca4b9c973170d266613283a8932f092c6be471184161c42488c21309be195c488499581b217c41464993acf2347456e833b195926364c68db6932309e46e1498f806e4ba4041498d8a6e36ba4c5cc030a222ff24c4c01b0105261e19f8b22930b12fc3604983a6b62bf24c0c4e1237125fe4be8b930a222e324bec5130a2e35a24bcc5771b8d25d618b8319068a0b324b9cd7116dd25c6176965692df1974a28496d86fe43e2489c19703aa0fd4489496b806e32524b4d4bf12cf47bc89649639a7e1394576496192c22c2426f8b0492c313849a8495f8a4e48fa4adc0e501d2221a4acc1192d41255e16782cb05ce207a4aac5812655254e22c93da92a3127420c494da226))) (q (ReplayFast.packedGroup 6 0xdd41d750f3887a1d22877c227005943b6160888ca1cf01ac20c50cd82ae27b444350c3977e08f2860c6e106c20c6235ec6b70d7942f681c8640a1571b841b08314a1530eac1618d70a14f0ebc05883a8a13f0c5c18c82df069d424eab58bdb2d922fda848c517268d41ee31d8ec883fb07f450f5079868a468283ac9cb048541c61828640a0df086c1a6830303fd419675e8eb908d63aea82ec2bd06e9416634b82dca0af478c33182dca0a7122c68c5051841a2812826c69b05b93f261e089152101339e9278fc889f313e499c46bd8d7a1902232c52708c93356673832f19a940fe9169338a073199433082dc94cf0a1407983c104c60d8c0a881fe8f4f299c3d35035920e142a818c03f240140be2e886409f5f19041ba89db0cd13e9e1b183a899a70d8c0ff432399a60c8c68a4fa58782054468d4cf3873e2ba25bacb75070e33ca7afcf5f1f4e3ebc3398fa49f4f19c433a8fa69ecf057c9c24f63806615e43fd4f5f9ece3d8c3378f5e8ee3026c3b8826a81330264063502d835e1c2c47f86c2a04f58ac8564245813a113c067855d20f6091280cc66702c227b444442458452361c0ff83370489405e0cc81fea027090c481833703fd06ce38481b2a02315f4807d60d10253e568078f9516dd403e1ca8393170d40260e381bd03fd151e01980450a8d3f3604d8fcd19913fce5c183931a253fbe9dd8393072a2cb22a3c06925a21c642a392f29fdb11ac7e9d2490f4b1e942484fcd813627340df805710f507763cb846b03b93f1608c85629f875a041a64f999d9e11ac7664f95873e345a7bec57926164eba7aed3e90482275ca604f5b808a163c96d4f53920607fa78fc11900593c6e08380ff03fd3a8e72685751c953a2677c85371ded39c61e386c09c471a545234dfd93da00b26fac2c104d200b2611d3e11846309c19484ee9b8f371c5184de7ad9613ba6f1c0a503fd377648385089bb744ac6d347afa4321ebc19487429bb31a542824ce99a420c9c6744dd58d561aa47e14dc78916318a6dfc5bb069e0d342cb95889b5f057c26b4dab817600b26bec0a501422792373cfeb08a515be4f085ba803312ec00c456393b60b2a05ad18b0b2e16ea00cc56f0212158c00c89cf0dbe1b9c1de810508464a5c25f84630d8202d465b926f16c61b9c36f86c11bba37646ed95c90d4a31b265bd2930755140e4d289de8033160c21185030ade158c0f8810519f2013c025801f252e00ec23180192ce5140e0f8856f020a158c00d929708c632dc4ef8503148d32de2cb8cb699f31854a514a478ba2114a521c2ed06912716523848b19f11f1e96689e68adf108c2b185830b7658541538617009a012c00d9297259a2784043856f0f8e118a4d2c50308a51f1e229850313c91ebe521848b19bd094e192822b04a51d0ea8b8a488b2b0f44310857b0d4a1d0c3a885dd0c0e16f2275c57b0b8e0f4c275861f0e8615443d787c71349158e25d84231baa00ec0428cb7026e12fc6d585970b2a371c21186af1baa32dc6df803b010a04dc6d58563020a12d46be855d077a0a6c13683ad03ee1b9c0f884ef0b2e021485285091b5e27146eb90111bb1375e61b8b31184e0aac5d045638076108c3578085196e37540bb85629bab108c2de4441920e11040544dbf8076108c04281370076108c0428181097e36ac65b85970b3616542af8423007602148258dbf0b79371e4ee8dc387521b226dfc12b05963acc6dec3a91b7727741d94db98882141a6dbce411dfa09e47484db39976122465a4db196c657226d7cda72b92158c1de8b629b57108c01d813d0109369e63584df18c92e0628b85111701158e2cb8563043204044ef81ff119a42746d1c19d1b3b06640164d978976118a6c9c5830846592401d8d689b1f02942284ce7864e0d046734d8993c653026c1c37b2a590c7e28f831e9afb0ef46548cb1186e0eac1bd8d9a9aef0efc0aa81fe9ae34e841b74935926a4fca68dc21901be07fa129c2531a36421a6b4d6412b5100660848101014e4ce400c8085139e068466c4d6192121b32694c20709ca57740c590ee9a1742fc2304cd188125a6a665c49d0a3649aa65bc583084616ea653c35d20d53256439829897fb0a3ca894bbf80ae014c0ff49a78066269a5ddc5771fe52ec60268073009627325cbc10903fd2e360da81fe94ef00e453b4b5992fe351a5abc0eb21d52c9e05181fe960b113c22685d10a112b4e0ff890314ed2b1e3338161282e5acc016888d033a07fa562c6e90b421ac420b46118916035c108872b10223344308493b9fc22eec2778329177d01ae035893a958301ac64a496b80d625aa48ac06b122929de03593d88adf01ac2b74a0d80d65aa24fdc06b2d9d243e035890e93f301ac69449f780d653324fac06b2ced27ce035968a8c0301ac30049f180d64b824f7c06b26ed27b603594d493d701acb0949e980d63df2122c06b0489279e035913c93cb01ac81349e380d64dea4f0c06b2725277e035909e93bb01ac81f49db80d647824ecc06b201d275e035923490f701ac43d49d580d648f22b8c06b0ae1245e0358916939f01ac88d49cd80d640b241bc06b106d272e03590c0937701ac81c49a980d6414a4d1c06b209926860359018931b01ac80b411580d60452379c06b2025190603586f283ff01ac0ff45b1840a0df48fe90f48a9f) (q (ReplayFast.packedGroup 6 0x1f6c03080ab0c0e041407f81071036385474a8f171dc6172413b857d1da24bcc2cd90e9216e45f42c082f5003605745df8f19235e204c3ca8799211e1d442ee86a1075e0ecc1a8835f05a23aac31082aea5e715f40828e1501da39f402292ef8e5e4b440b1956725d30bac1a752e186ce117435e83aea5b72404ab38ebd104e04f449d5203820a01827a7d61500c20a6c6fc4e6596c2572272ac0390109365e04488e896f304540164b6d9b2e411a5b0d20316da2d841c48b789907320c13d82771ca9320e73282791e9d2506577914d0b75212e019926d00cd018664180611732185c14d81171096423410c90bb02160d1406d80dd25b616cc2da89690836109c1f48941110d25a633389691346505a96dc7db110d212e6418061022e565c8bb81fb1732185c30a829b060e16cc2da92db1096598c4cbd12d24c9212eacb834f1096109c8f7968105ba4b84370866706020dd491f84670a4e14a44cb52e19346427c41b86412b9217442308c48a5b70a6c64180611732565c08b83072cce569446b91ef259b109c932c3e9247d235ead182f7048e235cacf4307ab2e2bbc93294e90cce0d3c8f782e10631045e5cc92c7043242ec085834901b60374094813905d606bc016406180c201f43ed80710536462408081090c2e185418383bf1aee045c0c08887027a2f1c0ce89ee8ef70064b318d92860f320c030807d1ad60604ad1406199064b1c14d91890202042430b86152b2e4b342d985b500e601e42108423225a48fc030846108ce149c294877b069e265c82c82b70dc20c1c81c836f088643024cbc3af2b92480c62784df132d1dee1df92d908861744016833711261dec8d8937903fd4b661df82dd2072276ca4a52cdab2e1f6c9fb8aef29d24094964c05103ad4b1e413834d2b454aee6a38caca2273b847fe8ede9907320c88982190216037404f8225110d4ac67fe8ea91cf626dc7814ffd88d612443dc87c120161c7c7fe8066a4ff39f47558ef3136e3c3a8e7c6211e31444e14d95132d3a473c64191130b6a16cc30b861524fe4ac48c6834f247e3c8c723827b05d63b525dccbdd17f24c7c5dc52b38b6a16cc11286170c2a4c0c182801b20b209aa958c3bf0cce25a42e98640a4ff0a6ca89969d239e320c889918d24fd4a1623592850f5a124293fd667246b48fcafe5113a2ee2e64a8982252c2a09b4137801b26064c04a7496150b52444c1a782b706321954370903906e2160c1bb84611a6a343442f8aeaa2273b0418b957f2072160c2304c83a39e0a6c0848101190601f46bb96152769320e14d95132d3a00642309189020204248e786170c2a55fc91a85b30b6a01cc03c8269242e320a134c225222a0d3c88982b720b21b8481c837104d2367291ad61527f1473e93f92b1239e45dc0fd85b50b66089430b86150536086491a810b20b244143708565242241cc1a482eb29f9473e958927f0b6a16cc14d95130c2e18543038827231a0d3485b91cf2cc63b045cc923f096a135a8e7cec11c163af48bb81fb2a260894213923f239e5a9c844959f0afa204c3cc87510a6e3b0c95992b79c7609ec75a52b3844a43f432089090b82177435081cd0a5d4ac693f829b2a265a7400c93cb00fa209c1a692ab9d7a4a7e71d8eb91d763adc3d58ec6a4ff0a6ca8985a92c2a40ec93f8b9902160864413834d253e160c2dd914d26194a7e2308846a4ff0a6cb0a826d04de06741de903b13ca4fda93dd52d17b549de126875ea4eb56fc7254f65810a4fdc4e7836304d53d067a0827b04ea3d327a0cf6504f23d02934c3670d820eca933d5c32ada0bdcaa28db69b630ea46d85265ab2e599c5775115a2260efc87e836322294986b0c8413270a498a92ed4532c3244b292bcaef29d25864a295113877e09b44fb85d32225492653f8a85066a2a4a923cf21049a3862922c23f047a154c95d4c9f927613bc19f8c9ea47b43ecabd827b111548d6136855d0ba6190413689f70aca055c33452299512300449a8bdca43f5234a034b4fa4062d3a423ccdd17d634d464c884715d548462cb866899df08dc0164b6d86f60e545b64c49989233bc1c48d1ea4070e4c1cf838719ed4806136826b0aba52ea8fad1f51a2e0e2467651fd8e161b0a8fac39506f633f215ed5df1f2a0af410b80bf111a275a1ccc38d07320e6c5bc438596062b5c1c28acea3e34b640004cb39a5e34dc6598d0d122234d28f5caf715b629cc4a78af099ab4adc66a950115b9335666a92b2a3d340e418a51e7827a0eca8f1c1e703ea039c0c280390105478605193e2a3b319549a751cf8d2a14342678640a397175c16e5125876644941d751c7842e0eba8e0c4a109ad46e654284e117c146be10b81bb017e278c80950c1a2fa00b4860877aa35343a4931519f8dfe19f2826c3750d2e41328cec58113d2194a8cdc13911a5464e1ae9045160a175a48cc03d1231463e1888313066e1b8481c809d0bad461e06d8884a2e3429ca3f9430a2c31a742555151ad6240a28a6c5992c2d41661de8641134641628a5c6ed03ee136a8a4c5d7121144f6098802ca27358ac067511d8dc24472669ccd313ed449616f8374a23f02e448250fd8ba643f288ec5d72071446ea028af28d3b1a74a08511793da033a82ec0bb018600b41d7819920b944560ff9113860e1902885c06b083543f61b2826ca1eb) (ReplayFast.packedGroup 6 0xe7c5bb87a589ca4d3a3acc27d1d9e366476a875908de059c0f046dd9cf639d423786a3072a0e7c4208b4884d30a6ca89860701da03fc30b810704d23b7c73b85951dc109a6abc829b1bf2174c2e0951328fe4a2c30380ed0afa404440994db20421e640b187510bba1b741239065069a0d3c88a94e729063e641348395073e03045b846dd9cf211ac73d46d58536544cb4e8df90ba61704945929104ae181c0768e0f1c0a35e4709857d13be19542ca8e1109320d8c0ca8e0d07c21e5c3cc87bb0ea212442ee846d0df61a8c1ca839f0daa3d5c5a445958dba11ac3d24499820e12620eec1dd2131140e03080ed0a06041470a8ee31d2a09dc2ca8ed0908f041421345959cfa01142be92ee8a070a6c03080ed252237e4945947f0ba604147718e7d1c2a15f402280ff0c2e041c4ef89772042536c3ca81632ace423c1a6834f06020bd4a29911505a21dc475582b10342153c78744eb820e277c24ccf1b00d6134a0b2c0611e9e059481196630b06115c87484991e2e3a747428efd0b963c2a24cc7db02ca160c2dd859721d2018424c96632752408c22b80bb01861dec01f8f4f0c0e40141199579108e232428194ef005a066c4d2821f09d6361c6d492d51b4913ae08380ff033655e42cb85890c0e03b44ef8f1b13aa0664090909d06320d341a481630c9e13ac7788ea91e1a165478344eb9ffa3be477f84eb1de9269605580ed1b1a3a447498f1b08d63ff40cc8d0f1a7e2df469d84e516c61c0c88848c9920235ac7458e731d724b5475d484782ca01843bd90230b0643a43ed85bb0b2e00fc05d92db1b5a03fc0838503022a247a281c0bb02a223641a642339c2238547038e0525aa384a0b2c29b2c2a0184055860701da4bcc40d8233231243a485b91ef22fa15cc9d480430036015c0b28eed1c3e3bf478d900f0e9611ac7638f0b060a140a3a5d2d10e7e40820b2cf4f053608cc2cd917d00a6015c00d801123de4ea4874858100c202ac40d92f30fb658540b28e8f1dbe3c6c13b81871d964f9c8d793131dc21174235850f1a1e34fc6c88b7c82cb4bcc7a7829b046645f402190b704521f6cb0a85a90c0e03b40b2831b060a211c80894db049e1d2c3a7875b0f1a44d48438c96908f0a6c8be805300ae006c00891ef275246242cd80610156206c70386151e36277c13b89a525c238320b2d2f304663d3c14d917d00a6015c00d804323de4ea487485810ae642dc8c4859b00c202ac40d87db2c2a181c07688472022536c39788130f321d4478d818702ca4cec39fc343067a34520b2d1ef02c653a41068573045202ac1bb91af02ca17242ee88c9169626545b7416582c6362c748931704fa11cc0b287570e7d211e7088e071c42382c2e4931d1c364f1c709846b1a1e2fb419f8d3e84670184055881b25e603b41198eed1d0a04140838e1f008a211c2cc85bb0ae616045e28dcb0826047c6df8edb2cba0d341a79453056e2d8c8fa81bd2c35372e0828e1f0c0e03b4234900e9b7f16642dd857301da59749844bc59d0a387c022959f25a1211e03082331dda041470f80330c2e3a147a78e9d0156206c979829b2c2a03b49d48efd0b26211c2e58f0b20be02749e384530ade030c5e28b631db5172e2e592d4908f3a1470f80452b3e3b1c5fa8bdb00d20ca46e5871884670184055881b25e63d3c14d96150c0e03b408286150c2e041c4238e8f1c1e172413b8ecb046616642dd85731ff236fc6f484692c565a746fd8ff7abb212426fdc6a10d4a3ba40e78459113211426f4c31b0b323b2c08380ab1036104c08f9309123a3fdc1a44dbf9d6e42246b58bf5176e2f6c90b834104b2439c5438bd306be2f1a119c0611e9e4bcc4238e8f04ee3b2c2e48e77020a383c30b80ab103603b49d48edf0b2608cc2b792d51dc115beb0a905f013a114c061889912961ad42c0856e91330ecc1d782df0d3908ce73b80451d6e42246b58bf517b60bd41a082331bf60002423c1070156206c14d96152d1a16a430380ed0afa36fc2cc85bb0b024c148088033102611a43ca879f0f324c04209811f211e402c38f87510086006c0338163108e0d341a794530cce0b7c15b89df134a40142ee86a123ea1a7c7468ecf09d20254b1148478afa485c6b588471d163b2406185c904ee4c742ee8eb51d861a8444c83b3075e3a841688351096237a475f53058b3216ec2c086170c2a0414055881b0c0e381c71085c904ee4c747068e1b039e4c6c982930b2c6e5a72985c599020e4c2c08f531b88324c6c2094dbf8afa185c30a81050fb6585430380ed27524c7c80888132af2536c810879902c61d44990834d069e53a474b85c904ee17749978581251a36fc7cc88d920bd4cbe1758f991dba1a949e38ed6a643058cb0a9321265e4cd4123933b9d1609dc75a53359cde09dc73a532f8b0216ec4f086b505e24672990d321048e3a2c76490650b924c749e853219cde3a1c73c8e730b924c7423595651d02116473d531fac2a38447038e050b9209dc96a8e0d1c26417c04e93c708a6030c70d931d1c4216042dd859713c2412435a83aea63b15f435295daa5ab025423592d50db94c6ea6084592d394c669fb8337213d4b861148d87235e4b849f35317a9d23b02989d3c708a6269481e9470a6174c2448e8782a613104c1a7834d05be4972982ce0b242e35aa979cf4f0536)))) (q (q (ReplayFast.packedGroup 6 0xc2c33390391d6210fc0d1854f06a2003678e81130c460c841f1400b88d60bd46e084910f721e84847900b07fe002c95c854b1d3a10d494589f9001a0d4415a8eb0892f019c0308e851dfa370478b93a902ca16d42d9860701da1654785809d0daa00fc22b87d920be113424b89df0aca140a034d26d00d1140e067806d032e3c6a275c46b09221eb495c422f843204dc88b406780ce08bc14d91ee845f019c1148d870446059403093a9045e0a6c85b917d0022006c00e805700a613ac30a8617020e3c6c28c85028a7f3a5413b8ed08a33088c22b82448a0716d42d98061223a0b4c82c8695036a068a275c067053605948c4842688db0d0c19e8b768643436c15a42698e5e444a119ce0d1d963e64808422f80ce0594030809b0daa00fc07f829b020e4c0c9458057031b275c117416789763c4a033c0672cc64ea4030892502ce01840b285b30b6a019c01f84232cc6063430380ed04d209dc19084eb08da08ca275ce7f1dee172c782432184ee4cd476785cb1d9908ce03081650b6616d4033803f0846598c0c69005046618540b3832107d2041c07f9663007e181c9f39465247e35dc5e584eb0a061e0c6ca45038c2e18542da85b320b2041c07f81ff13be054447f80b9075d13ae07f81071aee058cabc80ed0c5a18ac95887831d7109a62b48e6e82cf01840b285b30b6a019c01f84232cc606347888e951b5a185430b82771da209a424b82dd0642174422b809d13be4f9c0b3449781120fa447643218b6a16cc16e85d711fe1a6c46442699b5a276c4f5927e845f0fa4067418d8c2e185414d82252522026c6fc928b0aca41640368f1b29de36720b3cf1b00db057c1904067845e017c03080ab103609a428181650c0e03b407f884702ce3a3c73b8ee70b9209dc0228ecb08da063424b8469080e100c24887c10f761c7c400806d211213acaa88eef0bba1a9477481cf00cd13ae4d4928c80cf11648a2923f005e058c033406dab4a058c036449780c209a4055881b045e0594281884702ce3b9c74782771d9611b40c684eb08de14dc7744005800a0ad2237c09d08b213f4226446d815603cc490808911f2096438188ed11be030c29b8519115622f447a418dad3a059403086170c2a16d42d9818d13be41644bb418d80be1b8424c911d0bae07b40dd89090836530422e818d0f0642220c6d5a50a4e377c85d416782ca211c076860700c2140c134822f0c2e1854055881b0b6a16cc2be9011102611a43cc875102ce02740c685c904ee177446286a109d6388c169846d1daa14dc76b8459123111b604e81bb075e0ecc0d0835f08a641f42b280c120ba102c9088df7231d06360768607202211a47378e97008a14dca6d8e990112116448c84ea82cf140c076860702ca15f411788130f321d443ca900b202200cc1e7806104d2185c30a85b50b6640142ee86fb10c6087c13b88c510824cd47678d991daa011404a846d08de4a8429f85372042003c3428ed702ce063487884b10b22125c76948c581e6248404480d90be24b8c146484181da01840b285b30b6a140c134822f0c0e185430b884710c615f440987990ea240142ee86a10f2a402c801901108d200cc055881b10820114a6d9021048e231482c88c8918b058c3708499223a175c0dd834d05ba0ecc760861b13d20b4427290d31d91210637d86a11cf639fc04a846f254214dc3428e81039e0ebc1a8905904c2195442048638afa204c3cc87510c0e40142ee86a10f3e1c7c0198e6f1d2e0114952853729b640847458e990112058c1a7834d223a0bac0e5905916c23a32423c165045e017c21345699d261654748422f80c208bc0828e0e845f0184055881b04d2140c0b2860701da08bc0828e070b9209dc70688471c32218c9a087970f761244234853709d6386c2b493c689d702742da85b31c4613aa431c57d03764d043cc87510bba14dc3508e1b08b213f42974321866e4842117c57d00c21d64055881b04d2140c0b285b50b66401408286150c2e381c11982771c1a3864431822f0642248447c851911da1c0c29b88f5018622f4455422f86a204147038e13012a5a741e7821d20b21b8424c85d706be0b74704861b13d6385c08983e10f2a400c847874104c208bc15a486380c2041470388c501e60c8443148c58156206cb4e87c30c2e18542da85b3118a277c4bbc8ff119307241d748c58dc212642eb81bb05ba24241d789e908362f3c00e954729811f0e083801b004a02e44f683af09a623fc4ef4759820a381238ec16325d11b56030884702c91aae78d8375061a3eba351c213177909a628180612522026c14d928b2a26480cb4e83511bf2174c2b285c102ca16d42d9860701da1b5413486ab1dce277c24c836303320da40ca8ecb1d4a1a8c7d98537097a3ba2351ce77008a544c7708ee7044a1d6412386a308da3fdc1ca839f16e51a8e32a8d9f1dce08942d4853d0a6e3ba435185dd0ffe1c743e184e1251212c477246a38d4e1a8c1ca839f0fde2ddc41186768e3b1ffc403908f0e3a019c0178005005a102c25892111dca0bd446247599fde1a842ee88070e3a01a4036802f28921b76205802c8d570184948829b2516544cb4e8df90ba6170412b80ab0b52181c076857d2022204c3cc87510bba1bec4ef86550932061c1b181950dba0114a6d9021048e08343ac86ab072a) (q (ReplayFast.packedGroup 6 0x3b1ca898f171dfa3c2c7968e4d1c3e00c412684c4851b17c4146800b05361b6436f870b0c0e03b41838db705ee568c93b88ed1d46392c2c691f102d2565a476c27900623a6c45ec5750ff51e8e17290f4860f45dc5cc80ed044a544c45e830711be0c5441382190216430c020809f01ba3a0c469893a860f23b47518e451c82390c7018e4b0f460c1a47ac7a3098923b63d588c491bf0d748e389f6917b3af471d87ad8f5a3ae2431c2eb0f83572472686d584ea3a722f8c5f10daa0a3414d86df103617c4146803b108e01f43e092c6908f1c2c36b88ab2b9247d49198f94903700ec08081090f760d3443194e91e451eee112807102f607fc4fb80a31b3917c636a828d0202042414d93a90f763bf436a810102120a3414d86d90dae1b7c38586070be2211c40d95a32b9210d4aef94c523e9211e076807d00e6218c413823d0ad1206e0d7803b01da3c8c423807116f2028c6bb8d6b1035211e9fb8fb88be31b54146803b05361b6430385f12b4610d4a40884700fa218e89688de908f040408486d910c635dc42345f18202042436f80ed19a607b42f8807d117a058446fd2651e4523265458c0706822f7a45ec8271037430c2b445f1807617c46b58ec68dab0404146870b27520a6c303881b117a544c36a862b1c82231613d8ecc917b181c14d93a90e160a3440d81010c5656ea455c10102121b7c43189cf03fe05ec04246d58c0e0a6c9d4870b051a206c08081090dbe03b436a88ab117a01f41a689971c8d22f645e8e4729d20d14aef8e3c917b0d341a481351f2a38f2455c60705364ea4385828d020218ac40d48638e161b646cb8841258e211e6b79318908301c40c8883f9b460eba36ac2790f561b5466995c7250a3a4a36ac03b009a05ec1a6808502c21b5240dc10102121b643dd87591b6e3ae421a8e410076042413d8ecd0be201f43e1c3e92afd1eee01d95132b4610d43dd807d0f83265cacb47bb8db2520436f904b1ade46040aa8d77119a1574b5e475981da1d6475e8e3b0f5b4a1475d47ab84f63b449428ece8eb310d401d8759209646042a98b6c8eb310d4076807d225a1b549328e468dab1b5494292651e091b569328f108be31b7c36c904b1eca4c1c8d0428d80160a6c3858607051a12622b4cf7b1ee6165479d449981da55b47768f2d1c9a3c5c77e8035275e16343cf87970e4e1c4c3dd85ad092211ac78595131d3a09d40488edb015e06941d9856905d63b1a1ffc24d1ec50c1e12687fa851b002c14d93a90e160ffc146951308522e64076926702c60c1c963428d8852118464c8d0d1a6e2fac69680d90be212641ca8257051a08a4ad543ff8c0e002c14d870b01da0ffc27e4503863610d48c5957e89fb55b46db8e411dbe544c01a93af08c23bc43ca879f0f32171c049900b0e4e1d44b1180af0bba13a428881a50a5e3be21ffc00b0c0e0a6c9d4870b07fe13f428145919ca609dc72b44fd89fa0a6ca8981010e1656ec2c88e3b0c570bac2e5c3ab07660d3c0bd89fa8b2313f4005829b2a26392c2c695c32ada181c2b4854f907e16b227ec60700160a6c36f870b07fe09e4a898101021203b4ab68e8f2b763a6c01a93af0b1a01843ca87970f421c4c2d6854f08ce15a474585912302013c11e83030aba07fc05284fd08a51646737904109be565a2b4c6752b2d153e385829b093201f4abf92e91d15140e230843703bb03b42818e3f1c861e8c0ee450381da140c9428ee08a0709ec13c80ed006a01847cc849900fa55fc974929e893332646868d37092f477c83b83c8886f392c78487ab1dd50ffe78a83ff2a26571a21acd6b00fa209a1ffc57501da11841f1ce451dc63c0401a83e70b8e024c3ca879f0f32402c3938751086e02bc2ee84e9034a14542978f12848b114c27e846682cb0294483845280d300f4479406781da38547088e130b2a1d62030d60d2131003622b9022801701840558067001606bc49083770e12084c8a1400b80c2003403381650016108470f829b23de3a1402296631dda3c5c03484211c3e3c8c07683ff247e116429b8f2880d3027407f8dc1084216d42d984030816388c4ef89a90cce209c1a68ec6801b019c0b2800b0842387c14d91ef1d0a0114b318eed01da01a40448165001610840338061053647bc07696631dda185430b8e1f1d0a0114034959f2d3a3c8c2da85b3001a091420d805907c63b6c1ff834d247e4474061845d0a4e41645b043e387c60ffe0b1884a87c70d3488e909e848b00340b2800b0842019c030829b23de03b4b318eed0c2a185c0838e1f1d0a0114034959f01fe37042da85b308160ad41228edb07c60d3448c900087c74474b5a9059106e312215ac0bb01822de2122c06700c2002c0b2969d1b820ad2006c00b2cc6019c0308eed2d3a0a6c0b284211c3e00cc08386170c2a03fc6e085b50b66026c6fc928b048a15941a89059018212640d0819906d200b4758840b2422153c17a800c80d3387c0198068856b00f415a4321811223b215ac1070b664f9c88586170c2a16d42d993e709323c6c82c87c302bd091603086170c2a0a6c0b2800b0b6a16cc112928b20b2246424c400b80ce05942da85b300c2181c07693a9020a03fc14d86150c2e041c78b8dc11c3e3bf40238497044642dc8be82f50022006c00e8bbf00163c2c28c82451c463bb406189df0066) (ReplayFast.packedGroup 6 0x5ec6bb8d970632240c46e819d1b6108ce076860700160a6c07e86190de204040ee8109299e004ca89846128461ba428185690f760d3c058849883bb002c08080fd0c321bc408481dd046636dc14d94cf014607fca5a8ef30be600ec2fa86e30dd2181c13e82bd0f760d3405882ff0c560dc213ece412a2603b446287ad28b2525421a423380160a6c07e861903ba181c6db951328461ba407684fd04fa02c415e41f3ab46412c21a41dd886e002c14d80fd0c32508c2fa85f30dc61ba430381dd03e656ec11982eb057908ce01d95a3086a1d5ca4a904b07de0b7415d90a883e700ec08081090de21b8c3749513299e52d43ac80a3057a1eec0ff834d05fe0bac1b841dd8c0e002c14d80fd0c3210dcab6823303e60af40ee951305d656ea0eec0ed08c207741f141f380160a6c07e8619284617d4374827d2a2656ecad184350eae140ca4a846703e60b9c15d85870ac110de005829b01fa186430380b128461ba415e828d00761d64a898307ab4610d48c5921720964994acb42bda846040408486f10dd20d3c1a4807700fa05ec6bb87bb1b2e0c64add819106be429a146c27d2a26568c8fc850284fb118428192aa84673c54725843704f2544c74d40fd80160a6c37a86df0e160a3408280fd1c3e0af421680ab046609f215ec0ab1e5a3b1c126842d04fb2f6c5fb8213072a450a119d57b08de3c6c6fb874b1db503f6005828d020a1c2c36f86d70db24ea414d8607057a03f4708827d1d2209dc7668df71df615d401f810701da3ae43ab824d092227b478d8233062a209c2f88163047e16248f8427d8852365c74882771d9a37dc13e8eb8857b181c005829b27521b6436b86df0e160a3408280fd01da0af41838df711e91ee63dc8e0691eb24943d586cb0a3214fa3d5ce0704ee3832183c60700160a6c9d486d70e160a3408286d90dbe03f415e8307085203b4ab687ab0a3223d4365809d134a1d2c649c0471d961cbc0b1834d29d23b524fccc931d3526966cb80ed1e360dcc237871d23ea39d401789a91db123d6303800b05361b6436f870b051a04149d486d71bee0af246dc1ed224a02e405f871c8f5737dc29f446f83da0c0c3d543079c0e09dc6fb8e0c857b03f4076830708de00fc46984911e360af428c88db07d24f9a46dc9250d951466275846b1fa63a6a15ec03f020e03fc0768d97057a3b1446d8e830a3241947e942bd807e35ac18b83150a3208cc47a82bd23e923d676c8f99049a2fb2248c42d03da00fc08380ff1b2e124446d8e830a32430c83288d91a59236e5f6906508ae2faa469cf151d7a15d42c6824d23e205a4788446f81fa0c1c2148d97008e03b4083956d07fe234c78d846f0e973e540ca91f488df1d2c75b8e8b1d6a404440985c9037641943cc83af08de1d440d08ec3170217723a5cd6b062a1d2c1198eca91a703b41ff8429008e07b42488eb71d8a40447b1881320ca3a0c3ca8057218609043d088d9258112460c68d6a87ff3c5475e83ff1dc50c1e18382771c0d0c1e08380ed060e00fc7038e0b1c2a38343ab84911e3606ec9cd87b989d6384a3abc921011223e4a40832911b512460c681ed2186209c033809d02a10c1e2148e0d1b2e382c13ecd6b031a3c6c18a823383760d7c1d7418d82aa2364abf40fd820e03fc0768225013637e4945855d060e03f477d8e110aea063466989d71d9a3fbc7ca824b085239e41f48f5c831b4fa438e8e79005e26a207ed28b2a26026c112810701fe03b407e8047031a08cc01f871d19a6275c88b84911fa609f47cc44919db209f61f48f9484670c6c945951304ae089405580ed085209a40b1834f069a520c7ca94ed04fa08cc3ab8cd30f1a23641e18d0c831b4a2c04d8225020e03fc2488429007e1c740c644919bf215749458257092e55547ae93e90186334c7ca8ed081fb03b470e8e131c2a019c2c6846b01fa12440218fff0f711c7619b815106990c1e6fc855d2516026c12b82250e3a3a0c24b8429007e0c1c2f88eb9251637e42ae871d1d06544c07680671d7a3aec47a8ec4892f2fb45db8bdb092e2fda38ec23f13f252522f8c8271276234c0a894ee860f0894a4a89f912010a3638586d700160a6c30380ed0be245dc14683070e3a3cb46db82f71c9a1b540188edb022e2f143fd89a52af52f162b985771e620bb499593a28e3b3bf4a8980ed1e5a3c5c70f8fed1e150c1e14685f122ee002c14d86d70dbe1c2c30380ed060e36dc17b95bb178a3a8c725858d192e1c744d295988e3b163438e91f0992f0bdc8bb86df00160a6c30380ed258e1eac0b195ab23e12f1607695bb11da56643d589a585fa0dd417583aa860f45dc36f80ed060e390477d8e11118a15d401889a91cf226943d549a984963d6a3d5c34d0432430a183d51322ee2e6436f80ed060e1eac7218e031c8a3fb472547abaa261b7c36c80ed13521eaa45ecb49169600c445e4b4b9e2a4a147844b499c264a1470a49a991be0c644d2d2e9043235dc7e7809f25e90c1ea89917701da0d341a481630432430c183955d0b264a142ca8e348b2755f4709430781da0c1c7518e351c06392c2c991f0860f544c07682eb0f550a362f88b9900160a6c36c870b0c0e03b41468ec7060e3cb46db82f724ee045c18a8e4d0daa00c476d87fb0ae615dc798899785ce4caa4bbc129098b0104446430781da))) (q (ReplayFast.packedGroup 6 0x1ac4fb9105008237d2135d1ef0632237ca89811301fa085c135826d16c2006c2ae841b204a3b5425690972d4d09a61a68349043225dc085426180160a6c00286190db21b7c385802f2a265a740ee8b9923de3a0c18b90bb104e3b0412cd1bf2d4d08ce03591050aba106a10fce83062e2f2c5dc41dd84ae2e648f780952402125c10c80fd2b0100be00586190db20a6c00291ef03ba56ec017841f0076087a017c1dd2b76002c30c870b0dae1b6414d800523de570c017807d258e565c84f81ed02c248fc233852904630ebc1d9821d856e0dd2017c1dd2b76571c00586190db20a6c00291ef0c0e03b410e930f08d20184017821f915607ca10ec29b000a47bc10e95a3242e10d210ec1010e161b6414d800523de211c2e580772ac1077600280510016042430c870b0dbe1b5c36c829b23de03b4a8980672d3a01f420f84610a0602bc1a692e9022607b40b082ff08360dc497340af88c255b475e8ec11c763aec75b8035275e14dc3ca87990e46024c761900b015e588c0d288ea822727dc07ec3172d8a0c6204ad1770216047c2ae910480cf0014028810102120a6ca89969d277a10542ae826f014640049fb4005800a3bf400581dd000a03f430c829b28fe17cc9d4860701da019c13e8e9d1e2e13ac785406780160774082800501da55b470f80471e5a3bb49ce90210f2a1e8420084e11e45001600580fd0c320a6c0ee947f020e03fc08285f50de24ea430380ed00ce384477d8575043a088c114859f2ad20bd40ae80110086006c5df81871d22087c2e482771d9a46bc9f390a706a20d7c0d08ea727063bc41e980950462116c77c8233051a423c002835f1d4e0d44847800f055e044c1688ef5096649a2119c61b0c4215842c28efe84633bc404a83d30b92087c77985751dbe11740199011273a143c3ca87992006402c007875104c24a8408985dd226a1d8c897421d801607740338efb020a38440768ef31cf255e412594db1dbe12ec74440678016077408280fd0c320a6ca3f810701fe17d42f986f10dd24ea430380ed00ce088c2cf956902ba004400d801d177e08742ba823104b223d413e91af27ce429c802845b06be0684a4a82331fda3a4c7838ea904d20a363ff85dd07d22e02134c58d07a21e8440284010c36188c26184ab1e0508ce2c683d11d2a3aac11990050aea1ffc2ee86a11bed096607686070016077408280fd0c320a6ca3f821d275217d407f85f300ce55a42cf815d00361bc40838bbf04620074021801108520964134905f2706030c0d090a716c63b2c7b1824d19263ad2134cfed0b1a15d41e886cb1dc240141348e93273a0ddc9f387950f2e1e6422e87a1100a1c4c3a8850f080216b42ee84df041a1a0c31c912684b303b42c6857504460f44378853f1dc63a541ff91af00660bf485383e71d561a743ca82338f422014200861b0c46130c2558f0e8463088c37880ed0f5638548d790a703424e0c3dc421d8c0e002c14d93a901fa18642f981dd020a019c37881072ad22efc00d859f02ba51fc07f85f51c3a3c5411186f101da27e414691af27060684853406787a251fc07682330aea163411888f504fa019c8028259043a092c96b91f10fea058c7fa8741239a0bd415e8fed13923aa425f86211e190af646982eb068d096673e8fed1cf508c6119858d0aea51fc08380ff01da10a46cb82bd060e092c7b1823123e22fb47718e8f04b2058c235827717a63b84765809d2706272434e430781da15d473e8e77266a39bc7f68f631026172473d8e830f32027482f93830ea2030c2ee86a111310af6a3f86e31c1e1eac0338e07013a4f1c82f93830b92386c06180c1263a45c4853802d1c4206841ba94e72146255a119d47f01da387478a823304fa0a3628c8f0884fb115c82f4233a8fe38740238f15020e03fc07684291b2e3a6c27589f91dd63c24a6d872f013a417c9c18e8302c6030c060889922e200b405894e7068d07761198efd001607741199177173203f430c86f10dc60a6c30380ed04fa167cab4801b13c6533c17b8f2d1c9a00c436a95c9214e0dd417e82b705863b1c1d9886524ee15cc3fd427d87a255ec13e8f2d051a0bdc0238e4d1d0a3a74018962113521c642bb8ff52cbe3cc48e684b305ea3c740898fdf1d610a36a89828d1e2d09f67968e1f1ec63bb2119c1dd001603f430c829b0c0e03b413e8db7299e006cab48efb1c8215d470882331cf109f6005829b01fa18640ee917717321bc4371827d0b3e55a4008801b177e278ca6782192b76429c1ba82b71bd509f61e8860700160a6c07e861903ba45dc37180ed04fa544c17b95c724ea56642ba858d25be23b48f88e350fea38dc0b182311fea201412c91cd0c360bd42168bd3159a0dd47f195a284fb09f471a8e450b2a390a13ec8bd16962d24aae8fed0b2508ce01889a883bb077477e81dd1c9a181c005829b01fa1864a1181dd046609f4ae380ed051a1b54ae4803b0202042437482bd05d61ba41a7834900e205ec6bb8319014a237215ec03b060d0a3674285951e1509f6005829b01fa18640ee82332a2652d4112827d00160a6c07e86190de2077440d823284fb00eca1185f50dd2181c07685690a0610d4a4a904b05860fac2b0423383ba3bf4119800b03ba0a6c07e86190c0e1264a11810102121ba4058828d069e0d24038807700fa) (q (ReplayFast.packedGroup 6 0x41c78d88d9218518ae8bb81fb021643b4861461b97022e1c2898d4e8be7090400d8e228be32fdc28b8b208b9706bc0e88039120516be81c80fc8b1b07b405483368ad30e645a8839516b509b6337826c8a9f0dcc5b0451986f60e4c5b24503856e0db227ec341072a2a5224cd62b0835125e1df8337005a07fc09083188923241c6c7446f8186085c0fd8b9922ee042c4f1918688d7052c4774437837624b478d4415a2ee07ec845910a83e702940f9802c880308ac89a43ff87660ebc1f1c2b720f10f4e00882af00d50f46839956a864310b4a74430791b22e6215ec24100220abc5df421d87660ebc855821c855f4f9c8bb428d923245da13ecd2f09be34d2136c5790a9d08ce238823306620ce45734233846613ba135c03b2c7909860ad91c084670d0c19f8ab883e7240c0cc83ae822f0534477408984562652033c5f92845002eb638bdc801321046bb40059fc2327a000c009001602540008105053600148f78089035e045c01f81f300ce55ec76d8fef017205440da8f1a80cf0224004816300160004082829b000a47bc30380ed00ce4cd43d589f90aea08ca0f9c70b0c321b8cab84117811206bc00481630016000408380ff020a0a6c00291ef0c0e03b4ab681f3017202fc0a889d72516098408b4233849608ca0f9c00b2ada022400481630002041414d800523de181c07681f304d655ec7f78e2d1f5a08cc79f426b801655b4044800902c60004082829b000a47bc30380ed00ce098699a87ab04c221ac87d426193f208ce2c791f083e7002c04481dd8e161864371933d0d8d045eabd8f2d1d0a163c8f88e1e8113002c04a800100ce045c78d80891bee0024000810521410226000800b012a3c6c0dd8009020a02248504117822e019c0058001000a07b402c969f0c321b5c385818d83921e8c1d9411780ce002400580950002041c07f810502ae40040dd90a1011237da04ac6df0de21862044c00b0002041c07f829b000a47bc46388fd214e487c1a440678012002c000810701fe041410f829b000a47bc12b9291013637e494592070aba20dc0178cd31e3627ec033887b237e5302033c4970e9643ea017c05902ae106a004c00b00120d3417a8001020a0a6c00291ef0c0e00bcabd8e1f1e5a3a142c791cd1fea1fd42d785771a123cc2017c009069a0bd4017829b000a47bc3038067011215d404a93350227092c2c78745239902560058009069e0d340178001043e0a6c00291ef2ac2427c0f680592d3e186436b870b11b6449406183208113002c004834f005e0bac4fc4067801600241a7834d063600bc0008105043e0a6c00291ef0f560ddcab0909f02920164b4f86190dea1b5c38588db1242022432391b310e900260058001020a0a6c00291ef1d0600247638827242e569479140098016000414d800523de087c0048757104e063418b400980160004082829b000a47bc741802f0c0e03b47058ec51d7a15d473980451352163ca6d800925ba3adc74587f504ee201475a89c9097e3a843108ec8805f002c000810701fe041410f829b000a47bc9488df9251620dc01780590226334c4eb834d104e3a0c7f78eb4805f000494880ff020e21ea000c23300ce08640b1802f0016087c14d800523de181c0768f2d012a07ec8bb957b05ee4234085806b0002036c38f87fd03ba045c20d969f0b1218642d786d70e163a8c5e286d52b91045e005829b000a00bc119806723de0254abd908d0432042c8bb81fb00d60bdc076816300021c7c3fe821f1732036c0ee81f3085e045c0208319044e27d20f9cf2d0c0e4e04a6886190b121b5c38585af092e3a8c5e282752b9107768c595a30eae466c49d4095801608cc033821f053600148f7807700fa07cc005800500fa56cc30c8077108e019e10c800b043e001414d82252a265a7403381fb22ee02545cc81dd085e01044fa40678536544cb4e800500fa019c1de9200846700bc119834f10c6002c119834d005e087c14d800523de09ac5cc909f04c109ae14d951304d608cc1a683bf005e0014033841f08c248fc791426b801608cc1a7834d005e087c14d800523de0584ab087c104c3002c14d800523de087c07e83bf022609b410b883716c23b6a119c02f00160a6c00291ef0466485c1308f2d2b46565c1e695a484c3002c10f829b000a47bc119831717320efc017951300ce107c230957f1d8d08ce01788271d8d087e36c92f883bb45dc0fd8233021502be115883a805f00bc37486f10bea17dc05781dd2b76087c8bb8b990bee1bc4374800b053600148f782610432042c03580db29f210bc8528117023601048779452843f45dc5cc8005023e086413041dd815e002c14d802f0be640ec08582190bee0014a67801b270252d4a89825717321ba48f780fd069a463410f40af805e17dc374800b0536001430380ed02120404ad9805100fa107ca7c80af2b764b1c0b08260815f55b43789513299e118405181ff02c22f2c1a68ec5015e3aec75b8e3b0d42171c6ff946e805f002c14d800523de181c07686190db21b5c36f870b005e2e648bb81dd2b32564cadd92750aea09840b1908d043247c40358589083641cc8928135116e04ca130c29b000a47bc84f92c683bb00bc8bb8b990016186438586df0db20a6c00291ef044a544cb4e81dd085e0984134831911be48f413582191aee) (ReplayFast.packedGroup 6 0x1e2c412867d0fe2195491b8ba2907708641e8402f83f6025423c8049000216a430a84d314fa24f42d9802e89a700045d98ba70e060d041e2878b0f0e20943ad84d317511cfe11491ef226a4ea45d644d380022ecc5d383410e0657ec5d7829b173e5a445d684e5226a1ddc11484d2809300040248ba88dbf2ebc269d2171745012614d918900be00045d98ba70e0601f42108a7d068213948d98f3700923dc223cc0950b5207ec000893d09a61b7c3bd85830b7643a42cb873f0d0a20d423c8307062d11e63a584788dbf07ec000893d0dbe20ec43286851069219641d86df09a607ec000893d0d0a000415f483b8dbe0254269961503f6000449e829b0212041408091890f46118441d8893242e59449d488651aee029444e4865a7ee146c2294863aaea31741928c4090770254269867b80020a6c2d4805f0cf5200e287829b231207ec000883505361d2c6a38f37187208ac60c475982aa42ea38fc65718e1134e26983e90dbf04f4351c1fb00020a6c41a80af2cce20ea269c09503f6000449e875909a61a8c34285b30002185430b85b5106a0a6c000893d25b217043038ec71d6e17862be88030bc11b2eacf885f0afa1784403879d1026382a351c4d3077e1d6404a85b303f60a6c351821902aa0af417283108d4702542d98001127a18540fd829b0c2e16d426992d9077e16a435188370caa199c38c871e8d47134c1df8759012a16cc0fd829b0d46485ca2a91c705791a8e00084d3077e1d6404a85b303f60a6c38c86a30dbe0af2351c8350b52567c63c8c5518ee1b2c35286a289a71d640fd8001127a218c3428863012a185c000893d09a623fca4744d390c602543ac81fb10ca109c20586152d22000441a85b30b6a185c49e8d9508de0ebc82c86e109a6197c172886b018207cc78d486ba2ee342c1ba4865800220d441d4863853602543ac85b30c2a07ec000893d015e00be10c9073084e225c85d802f082a58ac8cd485fa11238923acc09503f6000414d918900fa20d43ac883fa42e20ee38c8ec08eb30254082842100f201cc03e85b30b6a16a4000893d05361d643d184610a1e1d8e3b1826128ca00b422182dc8ec7000438c8762812b000441d8ba9107e20ec47e81fb000224f404a86850e96314c6358c6d055611bc59c4095812a23f4000893d0212040400488351076000449e809511fa0424080800903f60afa41fc83b0e7d002603b80089077000441f883b10830fa45d5483b907607ec741829b23de10b241fc42f107702541df81fb000224f402f8109020201f4039807911fa07cc0ff814902c21c6441d88351d8120ee5d38bb310b229f241ac83518ba0cf45564835867e0d0c54f47fb983e44d463e42af9d061e0411e90c300220aba36fc2170dbd1fd66298c3b08d62a8221ac70b216907ce481883e812b07ec000893d053607cc21a80950d0a20ec3fa409591fa000449e829b02120404940803b07d21fec42080951b4e3b0441a9558886b07cc0fd829b000210d441d92451d062ea241dc42d07f247bc7418ba717662e8c90e86590f161f3441d8a7d043241cc85d8baf0292137c266483b86521eee2728ec0886b10d409e87fa886b01f420f84351d820004553821f096a13520f9c1fb000224f43dd81f3085e1a14413874b1c523e046298ba918d630ec550824b107507ce0f98101021223f4000893d0ff601dc42080951b4e211e6b58ec0812b025480047fb80021fd641382bf8e963b020f9c29b0202041408488fd000224f403e807300f210d404a954d08c2544c0f981ff1d822a9c668815f2322110c1d78375286a0afc16e47bb8f7610bc39f47bb80020a6c39f875980fa2eac057cc1d18aa31dc61e80af15451d2ea8f8c6a8e832e6485d4685912e42ec5cc80bb233519ee6298ba91836094c61d447988f21d022b7d4dd0d0911e63ac853b18a631ac9568c3a87a7361c4e541fba5d208640fd874b0e160c6c000893d05360bac1d48349077a1a4c0aa83d30fea18544ef83010f761fec2938bcf0e4602ac07f8f1b222a061c23c85810ade447223cc5a90cce149c5e786370b6a40e41f484272c9611741fc843110361bac3fe867b0e0220ac41687b50f220f1460c847918ad1bae6188b310a261baa40dc2d50ffa1c0426f8c5929b22cfa3fecc5d168a3224384851323fd0b5616a8c2e8ff71c2cb4e843b22b640e23ddc155077a0864080807100ee1eec0ff819d21811fd6000893d07521a4c38586190f73149c8ad8685a32e1582262c10b098a119a1e9d2e900021d2c0fd82eb06920ea434983bd0e160c6c1e989df13c2199c3dc85bb1b4e160434286c08f730864000893d00fa0a346bb87ad81b6037444343d3a5d2000449e874b03f60bac1a483a9077a1c2c14d8619216a17d4630821900fa10bc21683d3057a010456394f88f4704143bd84668ed31b0428787639a8e14ca0fdc74b074e0d3c000893d030207240db813302f207ec4f1474b8e96377a342c50f0e8119e631d86850cf11d660138c528eaf06ec78d474b826e4ba23a2c61b0e83351c629473f80023182391d1770e46118a397c96728a51c8ea8983748e3f2a8c62a885f18ed1c660008aa68dbf31e43658517167514ce5538c5918ba14cc54f46d5954631c40a68aa311de3152365d0d118a91a0e39f8adb067e2bd2323c37104c61da231cc2291b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0434391fd17690126000804908f210dc136875910c511e6000843700fa57e413644378092002400088351d690b0e70682471ce909b602480091d69047e75a8ed9049a3832044c035147d012618d829b0002012413680490112185c30a82c3001210dc0aa83bf0432000476a8da7225a24748a69375023d10de1a4813d05850226024831b053600041368089001243ea136c22923de4ea413642c380920374146c0091da90376000874a8093000449e829b0092185430b85b50b660b0c1468229216e45f46c383050036007406e89df20b21a5421b82191aee04dc0d14437800224f414d93a90b6a16cc1148d87216e0c144ef85f325660024000860701da0f947cd8f931ea213ac7cb44298e060f12146c0090112366c1618001127a109c76a83e508520d14a73813707d20fc4443812b051a036c4d04429800221c41f244158dc245221f2c34d225a2a9a161c0492cc60a6c8f785b30b6a185c30a808906360024000893d1b363b54161821907ca0d140aa8969082a00f409b80ab1e3608bc0c389f1103640e428d843f08b90f9643882c3853647bc000834d069e2a9c157c2e128a50126044800905360122137cdd709dd0226044826f001200040c082ae857f0d2415ec3bf158d0abe3a58ed484df002403e842104dd09b66358c531836318c381913520ee0f12044c26d27520024000829b055e02248968da71da90abe136800900fa09be1a6912d0e323b52136c051053647bc0848009000224f4136834f069201f403b83bf1daa2b1c6d3426d84da0a6c08081090012000449e8d9b1daa1d2c6d3834520020224b4e80a5113a048c10f90a484db01f41a6841f053647bc00486071daa3b2c38c872f05c63b7473a8ed90b1e09b211dd52d18a907ee0cc889c8113314c60d8c3b0112318a0d2caa109c2319205bc46118c102ce83b9134809310b48f790fa805f41cc6d3400983f600040178009174e2e840248bb30e060cd41e2878b0f0e20943ad8057015e02cc2d480b70cfa2e8c32a918a816707ec004804900022ecc0578ba7005e2e8419a8703078a1e1c3ad805701662e8c093c21f231502ce0008ba7066a1c0c1e2878b104a196407d93fb0c6e2ed45d59491118d02be10c800109be2ebc5d4807d20e50126000802f00122e845d381fb14fa082c19983c30f161e1c3ad80571766139443480490dbd015e000829b0e7e2e7a024c7030e2100260fd8001127a015c02480090e82086405d8068801301240fd802f0012015c04a86170c2a000449e8741086e0ecc1d494c113ba1a4c2cb80ff04324284839887b0d55012600486150b5200bc0fd8001127a0a6c41a86a3009202bc05980ab0c72030c0c383b3075227740d094ed0caa199c38c86eb024e502c3fe412798b22a7c3998b3681670a6c00481fb005e015c3518049015e45f4000893d060e025430a917713c60ecc1d489dd0d260c2c293872280931a8c0fd802f00ae025402480ff01861bca024c009005e015c0fd829b216e567c3518001106a185430380ed1c7601243508549100e1c943ce80b3034a0ea44ee8597024e160c4d741279c76567c1f2885e809300bc02b80490d4502be0008835107d015e004802f00ae07ec08481010536462403e968d0cf635dca138bc680af002414d918900be185c2d481fb000220d402b87a3015e0efc26e92170d6e1afc38c8768815f143c082877b08c2000441a85a9127a200c2da85b300e601e4210876280af20d462a8c77154602bc3818943242e31c2004c02f03f6000449e829b04de086400487811d0608ec02b8155055e231c3749569024e46845df90a70586509a157c3b3075604cc06e89fa84773a0c3c08219000224f414d82af057a05542a9855d0abe17d4332823b026647a46dd8df0801309bc01781fb000201f40048c23057e231c37495b31bb63b02004c1010432000449e829b02aa002468188c6857f0004611878100ee01c403e8101043224f40f990011b4e3b02137c02f08f209bc000893d00921c2c46386e30f71015e14d823d0b3e015c46383b3075606544f1426f88f200bc0fd829b0f023a0c137870b0c3217d4ab482bd042e2702137c29b03f600bc23c826f1d061e041d983ab042e0654aa682bd0aba0afc6fc875706120dd215fc29b1d0647bc10f8217000220d449e8b99062a18ac21483f1057d10a62148c6084df3a0c11e823f055e006c00e855d0abe078c10b826f059613163ef83b288f3000441a81fb053604143c0847909a6137446386e92846131401d83e9209513760808105021200bc000893d07660eac0ca89d702b215c48c893f689a711e4082805f000220d40fd84d3098a0fa43a587f4898b1c2c85a88c71c760004076846108ce3adc35f8521006a13149c193c90f3d134e01781fb020a11e43c0810907660eac0ca89cf28ba00ec26e44c599b64eba23cc05f000220d40fd829b098a1c2c057861908f2340a262c02f0202042402f8001106a0a6c1d983ab13ae02bc23cc1610e321b52093c2190186073409384c4812b361c6ca82471af50126000893d08de0eca017c1fb000224f404a85a90c2a11e42698a7d005e1dec3428001175500be000847903f602542d4861509a629f410c8bb3174e1c0c49e8049005e20ec3f88329174604d458d8139025208144468fe5021635dc3c780ab030e48123f8c703078a) (q (ReplayFast.packedGroup 6 0x47bcaae8e830a6e0d14ab78269007e116c067852f01362cec40f840186fa4b0a136c13700ad02ce60d8c3b18c6421c11580b283e330dc07dc3971661037663683911851015e07d861700120ddc000893d00ae037462f8c53153e08342d488ff106a317436391fd09ca1c0493940dd8002015c07d86170c2a002449e80dd166e145c1c58c4518a62a7c2d485b50b6620d462e905909ca476206ec00100ae314c10b800100ae00241bb893d0e6609b41a6834f077e0584355867b086e315202bc0fb0c2e16a4004800100ae07c441a840129da0374269c97b09a518ae34991fc89a70ddc36386c90d2618dc5de8c4e880303ec004837700ae000406e82af9a8e143c63087a3086d07c602b8009000210a40008835000218e4004805701ba07c202bc0fb0c2e00241bb8001127a20d402b88ff0d8e47f42878d470e46193c1a74057800203ec41a85b30b6a185c30a8009127a18e431594ed07961e2c39a82af00ae10046a3834d077e199c82c89df0d2a49342698c9c80af000441a862b001218e4a7683cb0f161cd415784790daa0a6c39180570dbe0d3a157c001055e0022315c00101f620d42d480090c5626cc31c820b07961e3c3f48c7709ca2ef4aee86a918f118ae36a800101f620d42d985b50c2e1854004893d053618ac39f9059154e199c02b46d5800203ec41a861500125a4438c90871d821e2c1a7873502860abe23c85590d4503ee000872518a61c940048377000220d406e86eb0e8253b439280dd000220d41578009053618e436a83cb1a8e1e2c3c388250eb603ec39280dd000220d4630914f0e891d0639280dd000220d400483770e821bae3758d468e831c9406e8001106a002431c81f186ee351c28781f08dab11e419e90870f1e1fa40d28c6d21062ce20f8cc61018610dc9378fdd03e21b5239fc3770c56351c0ca850f24de2a8a392c2af00120ddc14d8001106a1c9462e8a9f183213941068757166e1d6462f86eb2bba1d043f096350e7e1d6c89a8c568e83000462c8a9f041a3174272829b183257743a087e518ae1f349d483f920c11d66272829b0002306400494250f8a0e2c8488c270fca311462c877928aa1cfc9288c388eaf00043928a9f041a317438084e505363064157800906ee09b462f806f18ae1d5c39f91350ec21fa437585408eaf000439282af04da317c0378c570536306400483770e821bae28786ea8e832a7c62c814d041a317427288352bba14cc3f287e10e6a1d6c0b9824b226909b60008a9f041a317438084e5053630640048377127a1cccb1a8c570e7e44d43b087e90a82143c1368c548e7f08a4115921718711cce0008a9f041a31742728009127a3164433805f08de3152392c2af0e461c92375c70b118e1b8c3634401800220d484387870eb61e2c41287351a8e1c24004829b08f21564351963501f7599c37580fb184231fc2008c4281f70e5c35480fb16651c960008835055e3b02391c001106a0a6c55396672c6a015e84387870eb61bac2728057152d1bae60f8c4104561fea157c001055e2a7c1a6834f06361c4459b872518b2199c0b086eb0536000460c8a9f18ba002442b838b0fc231143ad80fd045247bc89a87228e4b000484886ea8e474ea462b46eb91fa317a315caaf06fe2a72157c62b01ba0abc1a7800900020a6c38888fd06361c8c375834c8e4711e431c805f24191c460a1834e8dd717cc89646d5842e017c08081ff032e351c90693268c570d3c47e82af0daa0d341a780090536000423c86df0dd618ac21646eb853600241a6834f000211e436f893d02120414080807300f244b41a68161077e07fc4838667063647bc1358497014a11845ac46df8e5e0adc2728c4e8dab0d340b083bf069e00241bb8001127a085c355867b116203fc05c8905081610b2355c217020201cc03c8f528d472cfc1cb8c848cf719ec5cc91770216278c06d8685825a04fc016467b817202fc0de871d1e3518e638186fd19210abe18d8001210e0abc3c587351542156463242af86360d3c157842d06360d3c15787190c570a6c2f9d1ef09d738644cd8f20855f1c640048377000224f402f81051a8e0abc28788b109ba23f423c44dd8e124832269c37d168d11e6557839714dd11ae10b80c3021510de93780c322ed10a6636839716710afe1c8838f168d0abe843878b0e6a2a849218c64851b553436140afad3e186202bcaa508022a6a024c13d17410026004804900022ecc02b8a7d015e0a32136c0c31161015e0008049086d002600080491752015c18d800100922e9c5d984290f16209438180090c2e18542d4893d053616d42d9826d0cfa1ddc32a8657174641645d78345282d09b65d984df175e04f44b4834880af012418d8001174e2ecc21487870eb6015c3c588250e0600242d48a7d069a0d3cafd82af175d002602480011752012418d8001174e2ecc21487870eb6015c235826d001224f414d8ed51766086426f842d085e2ebc20583f1027a0afa235c049000229f421bcbb309ca0a32136c001009210dc000804914fa2ecc136805f000201245d3834109ca1c0c214894308d61e1c5d78ba30eb6015c90b426d80020124136843780fa2ea2136c05f009200045d3831b14fa082c1e187870eb6015c3be800917660d341a784e50e0621644a1814903b62ebc333945301fa0aa41718ba506b2) (ReplayFast.packedGroup 6 0x5c41069488934b09ac00c44dda9be13749994233846649244d2834129312696b5b8be6933b0e7c1c98cb09337283c2448a0a84e7120423f922d03ce07d413949959412123c57f495592aa544a214c42918a526268a582be92f70efc85e4399ab0a0e624bbc55d0aaa159468549758cca460247ac975152223d45f24975a83659d24b5c55d0aaa16e24b4c9211619259e3328667207210ec20d4957ace234aa4aad22d0bcd250e63b8aa3126a315249dc8832a850e6662d8c8d15560e6464044f988c213e423346e58abe1b9249bc39719d924b675e89258a6e3b0a490c48912c124765128c05091e2892482c8d1090924065ff848f144523f65c78489171123d61a08c128d071a0cad348ef971e16ac5c848ed856e0dc4475c6e101f90e663818398864740e419148df9a0233fc2d58bd491bb518c89648dbad563232469d0e3118b1f1401c807f064659fc9fa48bfa5523f3245ec01b176122de2ba899c91630e4c49b43998682250a0eac86703a90ad61cc82b4915716848034747a9423d9a06dc0db0e8d20d61a08834913b081c84140199b2600620cfc19f1b7122461718954911312348a9486b88425942433c00111450f4e11483d2898f145426348658afe441a41fc5ed117d20ee37f913a8d9f084436740898af2022241ac4e3203d206e2719602900f084c7ea4803a90222223fec48323dd1fee3fd848b1aba139457c47fb9412139453147f5a0a6292a3f8ca3318aa31bc24580268e67071c0de896a83b3076438086fb1ad90766a7687331a32076452547df868629323e2c01321b11ee621b8c5c8d471a8c62c47a398ee28cc6388c6f0422122c9e7479f98ee137c638479d906a52b23c0cf6b0a6e3da221ac001114610d23b4c09f01462792122c24508c11d8e23084530ec3146c233475b80262622375d0430dd51d6616b8eae8a171434256850a8eaf46a42dd47458e8a1d5c19a826918011d5e5ee83391a391d165e1826919591d06abf800a8e7f0cfc19e8b088e6743e491c93ab23661e3c0a687e91aca358c3e28b8a86475204480431d86460c74a4f4725938613944484385870a2c02391d1dd17b9048609081fe8e3317c482d8bda8dd72b741928ace8dcf06bc44646df96422fdc1cb8bda8dab1b54a98839706fa2f6236acb2d163a2c7a354c6fd238919ee2b285d3242219022f9c15f09b1134e1be8cfc88f3085c28f81d0886b15848e54383a86e2b6a1bcc20d15b90d5e5a98cab072e32fa1aad45b155a526462e4331ac32166490b8412864f144c69442bfa0ae190207dcc3701f6309a15ecc51184907c61d181f0856b0afca3a8c5e855f2a7c557944514dd0aae59c8c6d288a314a14dd69504322efc68d824084db00f4969422f9b4e376c370905683230ce41348c5c826716d416e40dd8dce0b72037c0b9017e00b202bcc7718aa31e41558b3a801311e454f4001800200241bb8057174e0644037822f176a0abc1df893d026a04cc5d08195294901be0008057174e00241bb8a7d01ba2ed41578057000203745da8ba705362e7c004806f175a09b45d0837906662e9484390b1057a1e1a136c00100ae2e9c13684d1176509b602b800101ba2ed45d3820b00120ddc3c787e91766139413640dd8002015c5d380dd0011064602b800100122e9c0c8822f176a0ddc15a82ae83e31a4c0f842b580ae00040048ba7032208bc5da813517420de45d290b3175508be1c88397174204d458d419180ae00045d18a7d02962e9c193820b00120ddc843878f0f0e1d6c0c8822f055f2c6c1be8ba50d260e3c0f88ba0845f000414d8057173e00240378bad23be4abc12b8355295106460008057174e00245da80dd87220e5c5d08143163502ce10283ca80af000414d800900ae02cc06e8c5d0e020cc4157870b184e0ce41bb893d1b6a0ad411785a90c2a064459b82070706311434989dd0d8e1954287934a832304cc0c881b522ed0ad662e8c270672306461c83490456225c11e8f36855f317461383391832086449e8c5f18a20e741de8b37032a04cc61c8349218608ac79b4133843205546bb89e3020204ca136c3572bb908be00080b301ba10d462940dd800202cc02b8219127a317426f8c5318b201f48398157027a04ac09d8349111a0efc896810b08160ad411740b380120ddc000893d016616a430b80dd066209a413685f311fe0abc26945f384d20ddc4bd86c684db0cc406e8009000209b415f826e89a7084c26940dd8166015c004837700020cc42f98da702ae45342dd8581026e03748fe869316c517ce30b800906ee000449e85b50b6617cc31cc8ff0d8e12f48fe45f38012000449e829b0be60d244b482d5026e0afa2f9c07d043241cc44b82d502660afa0f8c64f23f902ce2f98269016607c400483770dd517ce47e81f0886b015c14d807d0be610b215ec2572a9102ce0f880570432000414d86391b4e055c33f88fd016600bc1a4812b0e5e199c812913112ea12dc258936b13b902ce02b81f10c7200046d388fd043224f414d807100ee02cc89691ef057902ce0f88639000223f4134829b086a02ca31cc057053601f4217842d23de557429b84bb2add07c6004800103e209b415f826f066304f402b426986620cfc27741f18012000413682bf085209a40f84437968a0e5c648426980ae00241bb8001127a0a6c03e842f085a))) (q (ReplayFast.packedGroup 6 0x2c5c31d8ec9221e3a0c58884af093a0f947614b659d8213945858ec116ca2dac2e74b6596163b040ba8b65237e173a5b2cb0b1aea382c8878ec71d921a9431e8ec2961708cc53f8ec116ca05d45b48b0b053a2dac95a8add0f922b2c57c4b0b96d23b045b2817521aa137c5818b0f07d23af4244842708062c2a5b4cec116ca2da45808b6b8a4e24b25b4d0d516312d962728b648de703fc3794b6596ca12f44964b659d92382c31e892c96a30fa48fc4a7f84663b0453f825902e929fe53f823316a129fe27784e514fd2d46ad2817516a241a42cb859909aa12cc2134b5182ea2d44b53852707d21b24260811b2d4247e25adcf8d18252d468878b5118262d6686a8c1696a313945488a950c76176c7c74b4b81360a4ca674b499d2e09dc76a4abba5e24964ab34ab990f6042a4cdd27705ed201e2478483133518f625d863d00663ada31ec4bb09623adc75f857f272e187c3cd880b0c7a1a841cd8aba8677037c14e417584664f940ba8de7160d05d6583817515720cec4038af51d9218ec5a448078676201c0008e0b10d3139486b480795de2ae42de8e830e4b12c458841758e4a2f043928ab92ab6143c5fa8a87041a201caee8bef0fca21a40ba47258466025455c8ec115de1c942578b111d0616f4b0a968d2232160430b86150d660afa51ecb1122f105d60ba8bc8902f000451e46a98bb6205c36886a896932bdc2938aea95774d2475a433b867611c457a83391575201e5fa8bc10c6e201c5ed4b47896e2c468128fe909aa135c2d19418960f08cc7604ac7850a0a7255cc2331d8208cc496433b86762fd22dcc5990b71213e4278e1894ef3b5416c8f2493f738ec13d959e918b048416648598b06411a299c8d108fd0f062478a2886e30dbc1b882631b39076636a8b6903b216ac5638cf5071634aa1cec5331a2e0e745b7405780ae0aae1e0829d960e0a7202bc0572b6e4fdc1a682ab0cce058489692c909b10aae1a782eb069e015c043810505562bbc91282750a4e3182155c34f00ae0c6c5778143055520a666c84828f47517453b42ab85563b5227dc46708c213ec523474f9a6e34341cb8b7a8e67351c686453387220e3c5c343e58a222c4213acf2307ca391a02bcd0900ad076636a8b690b562daa02bc34f04ea015c896834c822f00dc6f78c9480af015c1a6874f10b2108c2d985b50c2e185408b8535009637bc451829d0e6627d4af7411780ae0a743a78275245a216430a86170b6a16cc21185a9069a015c3e288a30636017c0ec84670f4648fcacb8f11051e27d413885d30d82045a0ecc74f04ea48b442c86150c2e16d42d984230b520d3402b88a30636017c87189f505d6231441485330dc2198468591fd0f4631240ec49f5856e4164370903904ca52f43ee48d38c3242d4a6b48598e9e087c1a6805711a5045e62487f512f21c0442c8de515f2045c6ab48599412045c52e4829a1921f14451803921c60b8419b88732bd91f0643987dc8e9f015c15345338072070c0dc8ac080af0d3c175805689bb537c999885929d511e6b3d85ab0e9e20a48cf43e584f63b521cccf171c8a09ec768429fa39e3aaa02bc1090202015c03c8073035e045401680a303fe09d418d834d02c20414053918d02021204000805f09b9015e0d7807900e604240808105000209d414f922d00ae240c08a802d01520e641a389f5232211e43ee844a8733050c02b4171ab761f0202bc2750002041414f922d0636017c1a680570d9212c4293902513f62ae202bc1010212045413a807900e606bc0168001020a0a7c084810100be05c41a6912d053e48b418d805f00ae029450682ff06da39944fd82af87ca3c4202bc31b0152067473283e500ae31ea0b8c34d225a000418d83e9084a118423385a9014a283428782ff06da39941cc83e5055e14cc3838170963b392472385371c8927ee4fd870929bd2a7654e82a68ad715ac6568b55072e331a583c001053d2b9617f835f03fd2b4e77782d71d4915ae2b58d1f073a2dc22b5c38f0ad52b1e5b58b7694b756e476d49fba47e537c9069332892f180ca7c427594b60d341358051053e0a9c14281050202042403c80f304ea2b1c23084970532029c66c833713f5125e14280f30dd2237c24b816114192b1e13a8a5b053e0a9c03c8109020204141a6826b00a20c0c14280f3022a00b4506845f128712c4512427594b60a7c14280f3054e01e40848101069e0d34028831b00be09d408a82e1005a514c46f8299014e1ac426ed23f09ba3c42355d29b090509d69748a5b053e0a1407982a700f204240808105069a1084028831b052e0c0c14781ff0d56045401680a5033a1ac4563827491bf50f4a7c427592863b4446f8e6904ea3d52563c05f2666137427294ea81fb0adcb4280fc9573571c4a14aa180022a768bf829c95372b8426f8ae6952f10ec16e4a618916258252dc051000215320ecd23f03b10aae7ca82aa949b13944cd848f160d1cce3e291e501961ccc22e40cb806e1f140654a3f838a06ec0ff4a25973647ba507c6e92239282e2a9910c93f7405c016432ba59e0cac62048e3805a048608e812090eb23e443a834111c527e66268b752b0927d6111830315a50cee5e0833b150d27c65d48c6b0b5631a24f1c9c90895272e56f848915c927262e6902e9387296c530848b1ab526a616b8eaa82e3) (q (ReplayFast.packedGroup 6 0x16c4339863c8f3700f445f93eb03190b0eacf82c304f6380c1238e348f270a7415380df053118f6172857b8b62570c8a08621129215ea2d8ce4f128e3a7a2c8c4bb0b21167eb2082a1a45a0a822c8d5630a6e386c1238e808af7393c71f95731c7114f62bc857d1f15139e1fe85bc835b3d042c88e6280c706b40b48e8300c6047c29e8ec687cb11fc241859e80c706b40b48e8300c6025417887312b4607244af842f06a62bd20d6c169055602542de966b035a11ac2d883e500b304c404d803d005a01644b4814320190f960d6826da6763b1a0d6c169157615ec0e4803d2cd616f404a8131035a026c806896904d906b604a8169055615ec0e48131157600f417282f10b7a59ac37280631c160f9431e8969054244849f8809d035a130c8148acb2c22567c42f955100660f9c3cd87d309ce2934ab341ad961a201c0d6463d812a0aac0e4813105ca09b448c80cd2982027478d84270b3218f44929567096214bc9b893328c7b109c1218a25075e40a48b043e5853a0a9c06f80b105322804213859b20520f922bdc09505e2018c0b495a30e62567c71d8e0b1d9239cc2bd80451576217c4ac956680b300f448c93c51b12016421345b1897624b2235d2b71d8d018e0b4846b1d063b1c031811f0a7b4adc13b8e8b0f260a3c3de855d064208fa031c16908d63b1c04a8e8309ca0b4417882e50e62568c70580630a7a18f44fd8eb71d924f04750453d83923a0c272809507463af44af842f0a6e14f45c28cfb0b6250da3c0c121059d11ae0b4846b0b0212f4509446b82d22aec04a8131028a59ac2de84e51d8e11ac31e87811c164adc0328a6912d302ec4b44781957604c40a181452cd61e042de4a6994d6176c53447818f0225a601684270816016c20389692acd18f62e785db1ad911ae0b48abb0dca16f4235863d084d11ae0b4846b1577160c25d8a13a1ca2492500c29d10e64fb414c40cf8136033a492c9252acd27ee25a83e916222bba4afc4b527362c44512842d15dd21e6147887891bb21e4588828f0962568c3fec09d08b91e061d782a7053a098c05d95a28d1b00f489e463d82d218f401e81711d6a1ef44fd463d812a0bcc08c86c90962025417986c912be102c812868d09360a72235c09507461a842de966b2cde05a416884270b3216dc2b9846b0c7a217c1f0879b05ca202c76494e11d4118f67f482e5205111ae155809507ca0a9c14e923f0162037c8fc936d05310f968f7805b215a420424182a70f7a568c04e8107022a05140164259853a037c23541ad884e559c3fe90ac82d30964ad2955b012a05a454983e50ce606b4b53864f07d2149c0a1940114da2a3c2898f2a835b2a4c3398b5b2b4a556c54a863d035a5a9a31ed66b2cde160446e8826835b0fa43828143280229b45478207073e06b21f2c1692b4a556c04a863d2d4e193c1f485270286500453683e5151d18f60b48b5b21aa2a520b4cb5b2b4a556c04a84e50c7a05a43c096a70c9e0fa4293814328022cac60785131c351e0660b85db1c3d18f62728b5b2b4a556c04a8b592d4e193c1f48527028650045958c0f07cb144c761425984b2556a1aac51b0fd505d60a2913c812b02541aa8ec107ca025438a8174893f0fa4aa143e587ca000404a863d13fe05d42d985b52b5e2a9c1aa88a30c0e1eec552848b2ace2c4424f82dd1ef6170454f88490a1e550c2f083e90f0121e6b3390b68c7b139404a95af154e0d541f2800102ea2ab451c8065000228e43dd8e27091631f204acb07046621e41f28175012a10bc2168ebd0c7a122c932840307d22be231ec3e91401025631e887907ca05d404a8ebd1402122c57c87bb256928060008a08812b2aa404a8a011d7a14dc2458a13045a1eec55f4a13812a181c7058ec301e2185c30a8e3b1d8e116422d8ebb1d6e171c9a0857d0f321d442ee86a10c7646747644a018002280475e86170c2a14dc7618527233a41ec5094aa9800256944fe87bb1516122c75e4a7f896a2c42440c3e92d4d21e61198ec10466139431ecebd09de382c29b8ec3097a18f476447bb8002228c90585f708061214130842701ca0fc401644719452122c60396a7080646521f2c3e506aa3b041f2817508e21c568df954288e30f94553847115562a6453e887906aa05d4b3787bb14fe439458885810b0612745548abb11021c545574abb8912109c2018aa494ff2a9c55d95428f770f94553847115562a641aa817513fe123c3dd90e51622160424e8aa911022abcaa185270d924f545a84881955a18ec28891231f1229bc29495428f770f942388a7d15562c5c4ff447187ca0d54760847107ca05d455395ad162a3a0a238c3e506aa11c446d8ec088e30f941aa8ec107ca2a9c0ba835508e259acb3784e50f7622045858c76910313941aa8c9111022c4424e8c890a2212c4761488198ee4bc487b95668f770f941aa8a392442019471347159616550a238c7bb17650f9611983e508e205d438a91bf15791c56760966f07ca11c453f8175045a0a9c38a888116162af238ac7151592567c588849d158614442588f86962f123cab34b15962212d4217447194fe11c476083e509ca13ba585c3e925e2149c5a8846f08ba02ec06089c102ca440c22943e594fe2c2c1f2847106722c521f2ca7f16163b045868b6507ca05d45b5829d1d7a2b2c99943e5962a) (ReplayFast.packedGroup 6 0x7f60fe8277037a025414e829508e2000445180591b6a3b0424c88272a1a08dc217803f27d640640ff8331066d12665a48f2284ef02540de805908e23b0441385b30b6a185c14e82950bf200044518db51e463a5c13b8ed52a1a126401f93eb03fe0c3c19b89df20b223fc1d780bd2afd126614e8827046e0a542fc8db50c7a109a215c0eb05310cb64fe8a290682287a0dec1bd03fb01643418ec0837b016476087c3085e016404a8ec1109e000445186170c2a16d42d981bd2cc60cb4acb8f1104ea0ddc14e882716ae27d49cc81fd19b20ee4231432d914600fc14e8827112621cc14c809b005a0cdc02e424787d203320dec5b30b6a185430b809500b23b0400088a31b6a109c14e8827242e27d4840829919b2120c20d81bd038f1184abf41bd80224fc49e2845d038e06f40354059848e0cb4ad28e8300b211c432f405980b2091c1968aef2b4a3a0c217800120620cc600d842d2d3e409a196c32d14fe091c741832d1102556a196c24709320cc42159667051e0cb432fc99b2b4512661238059093229fc00080951d0618d4aad449989320aac02c80011146025401e842b2cce08dc80c81bf043510ae24c8b110962091c02c8001012a3fa4215955b093a050c4138e0b1d8621a4578851314e5126612383319d060cb6217955a859f000445185650cbe41641384247859e160402c80950556185c30a89e9065a091c198847105e205c2198caef0b66569446b90bf0661091e167858100b200044518617055618544f4832d15de16cc16e824709324b3485691ef2c5603ac24189c9061e273224ccfe92c22109c00d903088e30a3c14e4247859e160402c80011146185c155861513d20cb457785b305ba569404a95672b3e11c44138499048e0b9c18881f50fba0a7224cc0010f4e42fc24c829c88e30cb4ad280592b3e0b3c2c080010c2e0aac30a89e915de16cc04a847115de026c85f9031084e48fc22e852927e2106c1b2c48305390cb61968059059e160400088a32c2a1a0c2dd89090b324ff4496432d865a016430b82cf055618544f485810002228c04a85b305ba1db41b2887902e225c44134365865a0b3c2c080590002228c30b82ab0c2a27a42d982dd06ca1db2196c0590c2a185c15582cf0b020004451832d2ab6585487485bb1282559c48482bf0b3207d4242923b09aa587425984af08ba0274523432d859e2d1c14e82cf0b02016400088a30c2e0aac30a89e90b660b7404a9217065a0a6404b89bc88e30bc499d432d8556000404d82910ba640c44ef842711562732190c343065a280c2458ad0859f0b3c02c8001012a0aac190847115de209ca74921700b615ea238c059059e0c842388001012a18d4213840b05560004413857b9146050c0a2821b203111c62d9861508e112662418a6088e3000404a86350932109a190c2cf06421a0a1b2d217104d0c8602c86150c2e0aac1678001114602542da85b306420b744ed82f3028616d400088a30b660b741b288ff0d2e0eba1b2c6150c2e0004451897b104d0c8616783210ba24634abf432180b20aac167809513be0c843338826864300043d383210baa0cc68c6923e86430b440b882f72b8e0b9407885b10ce615ec25d8b1c859f0c8402c86150556000404a82cf2ab62bbc705886906ca485c896816106625964b1589cc86cb281c0a193f119925844b15956709162bb2167c2cf0642016430a86170556000445180950b6a16cc16e89db13d60bcc0a19121019a02741f48427144a1eec2618470859f585402c80950002185c30a83210aca0aac1b289a30c6a109c2ae84990816130c4e488a30262050c0a2802d019a237422e921709620b3c238c7c11d7a11c42728aa88f83567c42f955107c23a849728ebe8933050c9f8849919911eee0a1912127e2126231ac3e9028603321b2c5650aaa157400080950dc20d9421a809b137a02521b2c001013a26f2190c0591d7a11acad186150c2e0aac0008607012a1db4190955b0c6a19041b290fd23aa20c466c848300364c040b4463595de556cad188a31212199c2b985830b22217c71d8e0b1ce621a4022c04512b10c8675e846b0c2a185c1558001114616d42d982dd13b627ac0a183210c6a416447f83ae8643228c48483210f4d1db602c8ebd2b460004b0a85d5231a48fc3dd87fa864338ec0788e0a82d338ecab3959f1c163aec75c80f12509043e5b6846080c709943e0405980c60254174876d2052016425f810e80c701641908169023e1db404a82f3056e018c98887ab8ce619d4797476d904e018a2c8c28f0ed90c8619080591d0605a2190c06300b20aac04a8827054e0a7414b8295046e164408383210c7b088c172803d022a40a4813802c8b23018c02c81690e62266a02cc09502d2018c02c85910b024394b37959f0586091c9b6899f104d16462c085b70b2e43941738313104d0166b3585bd00c605a415580950c7a2494acf88070b220164123d335048e1eaa492c16900c618f416188078c7a59ac3728063012a209c40382a6917f40e41894807a42e0b940a283130622079403680db247d18f604a80630c7a59ac155880705e600f408c8827054e0a7411b8309020e37f2403d0e50b0659ac2de809505ca00f409890dd104e0a7411b9029005a409c213463da1ca160cb37863d02e21f4e981828f276d18f6168873105ee)))) (q (q (ReplayFast.packedGroup 6 0x8bc6d390250962119c63042c3ab2e568c2d886731a2a04f41344277845e0164022859b2d2a061410a809521d2160c15585bd053a0a3c00091e30c2a02ac4e6809d2c560334493845d225a143c13b95f91b8e567213bc45d0ae609dc7738ef71e22386474b8f05006634141f34277827a149c1ea95df076609dc19c8eb4845f0164022859b2d2a061410a809521d2160c2de829d051e0004b0a8fe92c2248b400d93f119c6568c3b18c60808b02542de800100b20a748f1861502c618f414c9567045e02d47ec9217178e15cc2c190cf1b4e011416185d185ca4ca2117c0950b7a1854000805905565a343ed829d23c60a6431e86172c2a17442c19663208e0b7411789e1027a04dc25d8005219e118c23580a723a9174602c8137012a16f402c959f2ace1854000829d23c60a640b190cf092e001442f857d008902562e880950556016485086330536169421646338ba20a74147809500b20aac14a82a70e4208e421a865f1fb20cc4850842f153a087caa6870b07fe047c1b98c4f09be1a8c25a9024886b3f640aa89cd013a0334217842d043e553451283eb234218cc21a4721812a419c2e8ce83012b0aac02c90a1012a18f400b829d052a4374147859b050a0a6cb4a82a7030a08542e887210eda04f4073819184d20644613476d802e18f486e86170b6a166c4e6809d0046447482c91a10e8b04f44f747218b6a1264acb89cd013a44744ef88ff07fd174614e82850c7a0a3cb0893f12b2e218c073ce291f063dd47a487211cbd025602c80950b364284155829b054e039c02c80950b365a540c2821521420aac14d93f100b6007414e90dd051e185c11b8427064612fc2e8813d1f8a13122e8c13d0ac63acc1f48c2a86471e9cad140e7812a01642cd90a105560a6c07382a685ab12c423340e7812a45f42da961100b2166cb4a8185042a079c85082ab0536088c98180e7083a44b45ab8247064604f444383e9097e12ec16a80a90fb2277c81e830b04623aca191d5a307d204f43a240e78c2e02542cd930322fa17e42da961100b25a540c2821503ce4284155829b0446109c07383230ba21e7c346c6170b36088c814866713b6416409e8df08ba3185c2da859b044611844b389df234241644e488ff0d2a276c34f43238556568c0b883230e8a04e4094942d05ca00b416e9029015211242e8868c8647118423389670d7a0ffa073c59b2d2a273404e80cd1286117204ac0590556058c00b829d012a004400d801d02a6225c073891f139a017442682a7083a102c2da86170c2a559cacf82990eda462c5e383230cc209946858de112f21fd4aa8833f00891db602c959f2ace005c155867b05ba27a4aa881630f4e011204ac059002e02540b4c29d02aa462c5e390bb030a1ba43308119054e079c2da82992072127c132802d027237c204ac059053a0aac04a858302d20a9ca3d90bb0432037c5cc887b0f2505a602c80950082107414e80170556181c30a876d03ca07d40a88299014e21ec0b4476d80b2185430b85b30002181c04a841d053a48b42c180170556243c0c281e70532433c3b6816982d21e9e09e80048edb179c99c8cd9217e11544f5926a812b01643b6815703ea0a7400b80948e2b16042d986170c2a1c523b6c059053a005c15581632176243c0c282a703ce16cc2da86170c2a567c14c9567219e1c54aa88045000a04e40948bcb0e4b5a8c016404590be38ec73980451c151c564f482dd110e127e1338298812b221c04a8426892f04f402c40958b32106c24b8483014e0a6202cc059012a127a365cb1b176a2e948d2889c812b016404a87150e951a368568fc90fb9192663793f3102a20ea2f2d259155515ee916829c812b025402c849f8f3a3b02195c48501d245f2190c0c11b55025602c874b012a016424f42cfa376315204ac0590f3a025402c82cf0b7a56bc553966f084e166420195430b6e119c3b1857301161c94ab3885f1c76269c7054095859e16f402c88db2b5e2a9c49e82ab012a109c2cc840b0b6e15cc2c0832106563fa401e81432032041c10d432bab3e559c42f83e12a861e543cc8ec91d16402c3a885e50d4a3b0c22c8ebb09124ae2190c09b0d190b3e02c879d059e01643a58427154e100cad786070642550ca00918d08ce4ce419584b12cd10b3e02c879d012a016430b8615154e56bc3a585b50b66109c20182cf0816000430382ab065615ec7f4432bab3e5744365432180b21d2c2138aa7080616cc2da95af0c0e24f404a864905ba170436584b72cd10b3e0008607127a11c404d92172ace0b3c16e85c10d960cac1908aac8d2f278416e463d909e3b02215c1c90199104e2c190e4837b485c20993850b420c5a02cc42b037a016476088f51e463c443048f20885706f421585830b6e165c87296632cd61b94b3780590c7a565c7889105120a3b04427891d173252e231ec1bd0856160ca3d90e52cd659bc02c803f1d821e4c04d8323104d10ae0de80590856565c2388ec1109e0a9c0768e191dce1db4791442b837a16f4b3780591b6a0254760842b084e1a5c24c80ed1c323b9c791863d109e1db69718e7e8c7b16f4213810701fe36d47f4805b21ba18f234bc10701fe11c49b6882710f6267c8f0806a885706f415341fd8c0610aa0dec059037a11c40fe95968663491c76042779a7e355452b92131709) (q (ReplayFast.packedGroup 6 0x28840568b208093174c34f404597e6176c5fb402fac3206f2007c059026e0254022800f00b20a9c14e8219050a03cc0178bab01b62ea2017c29d050a03cc02c8095054e42ec0ab81550432225c0248377008a003c017832300d2027405d84830fee02d421683d124f500be14e8059012a0a9c10c804900ba00ba06dc0db024e10ba0b4c13d0276299c1d84049812a016402e804902d20a9ca1e90bb0f2605547f4848482d3012404a8045001e01641538897217608640ab80b5085a0f4424c8ba8816b42b446f8792809306bc04a805900ba012405a4127808223ca05ad587054d012602e804901360864034409580b204dc09380950bee016402e800f02d2063414e82991752016404a85f7016a003c0f291791fd22c44814866707fe04f44ee906a831b05a4093822082d3049c04a85f7016a011402c805d001e428487590b5043e5534385829d05323fa410e91a102e20dcc5d98de10daa3d7a093c059012a05a414e828f024e01142fb88c723cd049e0228059024e003c5d480b5031a016204ac059026e0a742fc805900ba07a414c80b5008a003c85081f72c32025411041e5ab2e568cab5912d1ad50256000821f2a9a2a74895870b012a08c40f24221816a003c0b88ba883ef0a742fc805900ba07a414c80b5008a003c85081f7043b0004aa68a9d085a1c2c1188fe883ef00040b88a1d175a2c6c24580012a9a2a741b9870b174a5b7c5da41e9853a0a3c05a8001008a003c02c821f153a462c38581691752479c1cc87af08d505a60228001153a1c2c14e828f00b2087c8c580b5001e10bc0b481e523ce06320f2cbb3174e2c6c5d18baf176a0ca4a64418d8f4e11aa0b4c4b52149054e2fb800102a358ac66440b580b204dc05a40e782ae44b4b0b8242816b000402c8cc9013a01740248045001e428410f954d053a2a742fc870b053206341b986d5016a249c895956b17b617c486840b580b201740008049008a02d421685a5086a3fa205ac1e903ee061204ad5c700c728842458bec8093089401e809b252205444e6404580b2017402285bd053a0a9c44b90bb02aa055cb088049053251ec46f8583084d012602c8045054e086444b82ab00ba2ae2022c05900ba003c85080010c2a011414e82990b365a540c282150092018c11b809522f255ac2428ba914422fb45908bdb09160e4c93d40958b365a5400088a30c2a185c155902922a2199c89689df2c3204f444389ef2c5645b485581711755018eb0893f1175235acad1404980b2011430a805d053a0a642cd9695030a08541428001055616a400785b500c6025405a8bb3174e2ebc58d84df0cae216c02440b580b20aac022861500ba0a7414c85b50002185c1428063012a08dc2cd9695030a085445190a1027a221c05a8171043a0ea4b05830b20b102d6066962b07d25a6204ac6150d19018e02c859b2d2a061410a800f2c223fa49f8842714fe0c8c5d98ba717462ebc19484df01cd0116238804480bb079c894404580020164007804500ba02d47ec918b242e2f1c2c090cf0dc255ac76085d104ea47f453b86cb133e09ba02ec045001e2ea402c8045001e017410a83d1108d017602c8045053a585488280011146185c00790cf108e04f4002846b1d7a0ea41d982630d26221cab58157229a16ec8ad950b2c39011600088a3001e01642d985b5053a0a440228ba700c605547ec918b02d2433c330805d083a342c5d5406397661c040008a1d04220a442da85b31146185430b82ab0b522e8c32c832907961e2c412867d09be2ebc09d812b0cfe054c16e404580b204dc14e85b50002228c30a861705560164022918b178e40e408c82650e89011602c8001219e0a742da85b31146185430b82ab001e02540318497000a0ea41d982630d2640f409d88870a4e0544426804482a719ec24f8157005a047e205805c80c711ac002813902520bcc4f989db00c60b7204ac2910b6a16cc00088a30c2a185c38a89e902a60174205867b05b901169cc8ebc805f04f41d4813b14cd003e0228331053a08bc14b828f002e025415580592142003c02082210cbe079401782a71fb2087caa688c707fe153c08f422194fe369a017c059001e01040228331045e0a7400b8095055642840f28137005d079614d8fa50176154c1fb402f9fd2010414e8297051e0a5415393f11992090c011855f0b465534463912b0f3604f425f83d5244e126c1b6400f808a0cc414e822f052e025402c800f02aa3f6485d82a7005e369c81486670cfe04f46f889dd18520ecc15a811e805f0164007815521760a9c14e822f008a0a3c14a80950556197c4e6809d1fb2181c09e802f008f09a468a8339195500beab68ec71c163d1475b803307ce1e643a885dd0d420eccaef811e801f0114198822f012a01647f48137001e00bc6d381e5043224fc09e8c6b1672314c5188c6718521c04289838f0ec9003e02c8095008a0a741178fe9026e0a5c147800f0cbe00f400b90a100023e9405d964119c654dc75e400f853a08bc14780450cbe3fa404a805927e23324121808b0046157c2c485a3225604f4ab68331000a0f541658ec71c163adc4098ec51d723a8474583cf00661e54402804704420ab4007422f9d06011604a8059053a0114874828f0b0209dc161822f2bf23b02117c059012a0a74022828f21d216042c182770586) (ReplayFast.packedGroup 6 0x392a224c1710b2248f200cc58300310dc60d78371053900662dc801883f706740fd4433a14a5b5c219863c887f005cacb88d48867198c9de805108762b12179c43309be0bca1abd4f316ed0bce5bf85131a85099e39a87cd22f637448304145842624f205ac8a3028a02d41338181085e060438588c30b6616d447f861506920d5c21386c1077e25ec29382f324161122179c12b02fe04dc38584b10d6e1af42e989150836006c035844d03460d8c3e14267828a0d3a05ac0b5028a431a05ac145114624942d985b5016a21f41a483010c2e185406ed05905e502d649285b50b66051418d88a3069e0d2409b817902fe04ec0c083bf084e10fc26084930c2e18544f580b50956133c20590cd0e5e514c82c8467051e39944a440b59146130430b8349077e18544f582dd0b821274b29869504ee099c05a89ed01ba1172133c60708ce17cc13a82670a3225a44a045f39daa17cc2bfc5371da110fe0a2834f0302109c095813b026e24942da85b30962174c2bf843f0a5d15fe45184b11166174c2878349077e0604095813b02fe05e409b81630636146cb298695016a09dc4ef8305053a3254925895f0086250471e81c31dba15fc4ac8e0c8893112444349699dba4c7476d495f84ce4aea4a6c8ff2a991f0e50783488f834124180965285ab168420d42678f8213ba0a2c13d02860bac3e1834d077e015c21382e102620514133821b087e0584812832305a910fe2da88a3087e4fc40a989b8887f1d848c68467096222cc43190ad2672325414e426785c21f0c1a683bf00ae109c2da831b1146033421f8caf0cce4094397840b28c6124c0ba883704ce05c44a4443f819a015c21383f9247e09d421f494998f22cec62a882118e51f0e3e1842e928f0efc4f1844d08960c1424f4501a81e242a21fcaa318ee28cc6388719175503761aa8501087e03724a1cc831cd517ce7d485e11f21128601184a10be525065698eca8ad326742b4493d842241423acc3952391158e3ac85628c0319943004937802200744274933aaa62b7a317c2bf0c5e2622496c4df14b903d606b80f4924b513c4034923900a0b6427747698ed2221a48ec9b9084d246e24584df1aad244e1248f14849b3af470a824d1e292426202890490b7216c67448f7857e51e2479c86712250e061c08c50817b02f491544098cc610220dec51f037923ae37e9608893f038c24f48e9844e3c7a46fc8a30002274246ec8a3000226fa46bc8a30002248a458c8a3000223da455c35f232518462f686108e835a9c3a0489d8446404a20ac6e90829191e323837289fb0cfc27e44c7840a131a440d26515dd21ee18d8ce690f3144c60748698c06218e427874490bf4f74759485b8682335a427c4070ec9213651a8a368c6707b40fa86328737240c0e8438d986e145c5984381871a0e041cd8cf68c634a1ca4242c782324f7431882c6886b10d4aa0484783ee0c52355c6ab03f920c65228a4a85af2a9c16b42d38c0603ac1694815992a0a8a15fc6d9057d0b6675e8f1905b23b42403c425085e014487048059f6e3de433986751f810ff61fe842e8fbf084450b47db9f123dfc3378f848fb3048416346058c0a1352204c40909a917fe20285ff08fd1f0e24d834c8f83137c66047bb8e9212042ff841887cb3fa41f2436b890647bc1b547af8d3e23443a447a992b61d223d3c95b0909046e08d8dae8f3f005c47444d389a60d223cdc1c1036e273a317c62f09a91db618083610c811d9634f84848eb30ef41634745805a1a7c879473d8b4247ca1d6c3ad077a1cf239fc2b711d60dba39ec1ff12361902255c4c12a0a12aa390c909225507960df81e48e33019439e4715982e145c59546df85c2594a269d0390cc10dae240847f01d255a2169c36b05a607fa1c5c97309a624dc1a8838b12e51b566898d53072e2e0a365cd5309123502361ca21091e2fca351c5ef0fe51a7e07289328d1b3f44699467b84321eb40854661929a0d2231ec2bf09b115260bc81fe8387152476841b9838606e40ff46338152057a318c63124650dae0ff836b118917c619b83188bbb38f40788ed089a7134c68b45d3a04a0d222c6c1970a0d1626032920c8a33146476b41238246341a2b9ce211e5e092c743454f806a39122a4c9a91e3114663ac8f2a85af3b5479282d71d590afe37086e90dda0afa252d22d1fd207f224dc34500ad0e768998fe9084906460c8839c892f0adc1f186e106dd01a639f8d21068601a2146c70b051910d628c94f116e110a62458b7c87a31b7c38c405980b22ea21d8c70b15410e765d38bb3066a2e821abc3c70d850cc681c918a865b1ea42a4431d863a0cb204fc09f164d0cb62778ca1065232aa11dd5c704750c8e4f68cc885e704644f7426985e609a453842f3872633ca161c35f06210aee8fa8c53188e0dfc63642ad9f2a10a214dc2bb117d025604a832c81ab2c045598add14ea1c0c06a88b084ef2d3c15e426f9a82122c52c4269872a29ea118ca1509162cf2117cb23015a288a110c39d06ad08764a5933883ef07d42c641e998de122c51941e5825e06d4035802c837b12949c5418d8a2e26b2093cb0f09be2c6206dcd1d09ca2b72064c6450c960b7205ac9ed0191025604a833d0fbd0256502833f142101a639f8ade808f011c5ed8bc1066a2fd202ac0552c990176431955880b3))) (q (ReplayFast.packedGroup 6 0xfe426f8a6f22562cfa3f0c001142a1c046f28065163505b6162815116861c142478a15000a5a445378b3f041a13840a685410fca1cd40b7816d063621aa162c3e9167505460008b39046221c453785f7000228541088b3b02a21f842d48b4510f210849ca847f086210e421d82c516811f86212840316362d1459f8001142a084426f95dd0fda1e443448b36858b17dc0008a15042222b42d485b30b6a2d1416e887900f610843b28d61090a2d5c59f903b09be0b14aee8b350f871f0c3f048798e02109c007840306362cfc26f8a8082a317dc000815107d521c6000823110e22ce239bc73709a121c658d8871167e2b2c20195b1168a2cbc2128b330e0213942d488e690e32c6c0008a1510e210942d48b450e024d12438cb1b000228541fc8719168917fe2fb80ed2c56479406383ed084e0fe42018b4516361c6459f43eb8a1e17dc45688710872117c66685ff07d61a52438cb51191521ae02f800e8f472d0c0008a148de3351c68946998e0a512a336c91d085d0d8e282836281b7001406d8421279621ac2078e54839b05c461440db8d32001406d80571d81036e0008699039a16a402f800506f2173cb5380db0cda54e2324c005000231dc63a8aa3175656f43244699839a1526002957e877f0efc41341cd85560732221c001000a236c34c8548839b073414e828501e60424080811500721bc400289a5020a118422187a327ee09142b847a380720a7414280f3000a2694082846108ce015c0808073005a029c0b880050f3a12c442584d59622474c26a41cd853a0a140798039000a015c0848101022a1e8c37889a5020a00041728467039a149c258851b075e118499c84432d7a0dd437084d5109623d43ce95c71242565a425d5a310532a9c7604443800225ac221807300591e8e00289a50212040408282ab0f451bc69ca87bf0202121403c810900e61bc4000966b16f11f5600280568f871f5490d47bf800216f21bcc21306f11eee43f81ae8f5b021c00746df85d61b7a3b4c015003a020a206c40d11ed1cbe28a91c88de754845c246e7974e2ecc49a8a7c8d7b315c2448c5a8d6f0014379469989ca43da0dcd3571a71028e05189f8827f06bc442412d842e0744096813f0371179650783188ab70e4ca6f44378ab631da1cfc4371a560e7c5bb45b7970a34546a6894f1aa915a600280012b7a100c553455b800a2a8c62a881b18e1028e24480a30ab62d9c1bd8b728ab70e1c1c98cf08a93001400085e4899f4a7462f4491a0b6315221fc1b70a9106e60e686e703711066188897523410f5681d96a513ed0e3648a841886d3514c931841a86c725fcab742b590f22caa10cc829094907ee69084891a4d02de13d8e0c8147315c59e837d1895010e14b90708033028c1b492ff1189001609b8005020a00040fd966b000a07ec05b815504320efc4f6801902c6000407680ff1e360a7409e813b0256221c48c8071123e010c2db8581125e03ec1b141fb8c7a02dc10c812b027622346bb8155000a0efc4f68887222e02ac8df8187027604f40aa829d046e01c402381fb21f6557415684eb0a4e14dcab740fb856a03ea1b1cecb109638320fdcbdb17822c8438494d8816f00140828871001d01f689596d7096e2f3a03bccab197230a445c8b52800b0e340d787ad071a0d8c10c8897099e01dc0d78005077e2de46bb80a302e2029403e8019016d00162678363112e0e340d7800103f600140ab8ab7096e429437486ed0ed21e4a002c13d06c6225c267807d053a086403b838d035e0aac5bc83d5004607ec00c800129ee00140bb843f097a3f5c23395bc800b0014235443f835e221c00c821905560a743b48a0d02e2118461541fb827a0d8c10c8897099e01dc1c681af05562de414e801902ee27943b48a0d03f605c42309227185503ee2b480fa871b133c1c6810108670aac4f243d58f76029c25242f380020bca1c6c13d22ee0ea414e81fb050a03ca1b1c181099d0d7e7f98c6885e7422ca9b407187520d8c0cc819d06be33bcaf64019826e1a64082813d0d320404155838d0d3201c403b807d07aa4a542ad85570aaa000400c84bf02ee12ec25a89e5119a07ec2488df105e6429456296d685e71eec17943d58d3201f41f98177096a0f5485286d90f3e10ca1eac69902ee01f41f9807104320404155843f03fd0bce35b83d505e65b8a35bcf1124aa5ab4760443f96da029444382250f7e10fa34cc38d001d19ee6618f9c886f10dc1ca83931739198e15581fe8c7b2b1c0794577855628fa1c6c13707190ef62bb85751e610e360c083bd035e04ec1c683e90cf605e410c85b98556445a1c6c4bf09760ef40c081af0cf602ac09d812b111a04f410c800127360e3431e887d131a061c36482b50b723b421c6c181077a06bc33d939b097e12ec09e80010d920a742418db3071a15a4768463d83020ef40d7867b273612fc25d86c9015604ec095888d027a086400081c3055626340c385b986360a7424186632a661c1c37e8d52877b12ec0c0812b027604f425f82191bbe0ea42dc83bd044e0d7c44689a08b7318f407f85b88cc754cca6c92528c7b19ec8bb82252c150e3618d838d1092309a2f9d26b19b209c434c85048b730aac14e83a9131a06741a4889b07660ea49b58a67033233bc14c451985f24a3a267c21906770cec085444d84f6) (q (ReplayFast.packedGroup 6 0x29b42ed851510dd02a6002829b077e0dfc5bc80050466209c15b800111ea06743ce8731288602a41b6869d08620ddc1d084fd0a920cfca7f8b1914f22c4c2ed88fa8a932b9c5748a7115c6074e37f81d289fb0cf41a1846d1a56349437c81d38bb6145441c41c7800a0a6c1198827063601cc03c8893005a098c0e981c706ff0dfc19e834319e90dfe56c833f15a9071e0e98079063600144138233112601cc14d802d038e485c00088f5076e0dfc37f85ab06860cfcb668ae10d0e195c27e87ef101a182c2ed879c89fb0cfc1a185e90bda17bc0348ab10906218c22386aa86ff074c0e3800512ae0014abf81d306fe001414e879d0712000447a85db00f20c6c413823311260a6c4348069076b17b4244886c86ff000400288f5053a1e742ed81d30636209c90b823311260a6c03c8ae71a46152443480690bda07ec4c041d3800a209c11980790636224c039829b005a098c0e381d3182e0dfc5eb426384c60a721bfc00515262f9c105831b104e485c00088f50df208cc168868706fe3f943c587870f121f3440e879d0bb6217426581112a4e17a42f68793076a301a088c6f9022217ac2c5927c8997302c0028a93029a187c30e95a50995074e03c831b000a209c119889300e60a6c01681c703a62fa418d8005104e485c5f086570466000447a829d0f3a176c27e826317a20e2418942638b9a098c15b86e90dc6521a27ec0010bd217b43c98bdf076b029c35843138d0e1bfc93e880d1066182c33886ac83a7000400288f50dfe01e418d88270466224c039829b005a071c90b83b506822a545468657053a1e7427e85db03a61e4c2e680a715061ac43438a8b0bda12242df41d3876a1ba42f4831305520adc541868724fa20f43c3877f11d6074c1ac429b802e21d20e3c0050466000405881c7044a1e4a0e3c0050466209c18d81c70aca155c14d41c7800a08cc05880010f260a740028233016201e418d8827112601cc01680db093e071ca1a88be838f001408280790636209c119889300e600b405380b102120efc04f80db061a071ca1a826b0b4e18c2326c0050002272a318c2dd10a2127a308c6d90602158a307c703067e50222ffc9790fea0cfc9cc45cd8046004c1318c948a4b0c6c00744ed8302015a246c0db08425682232c6b70c6111360e486b727a9021630a87648107020c0028084884b04f43ce43ed82022e5a1f5c03727d61d6c08189e687b71b6433043538d9a128436e43358d721acc4f4869683a31a4c7f8419390a20a8a09fc1d1032604fa194ca9909ca1c040a683291866516c1ed848f091228ac6158c2d066a16ac5d0433581c2195c272820d0e0240543b5867d00be0fe441593672a521fa403e889f18610ca654c800114561cdc61342c987d217dc201842508fe51942da85b3152d0b1676195d31e4d077e3d5835282db155c2a98fda82a3411493582c8824756e4304844c816b000405a40d3800a0a9a03ec1df14de00141538151163605b459b807d03be29bc0028a150e1219ac45780d3167a2d140918b392c9e2cfa0b6c16d166d08c6130813b0d3d01f603e8b3f0462048c5a2423183be29bc00283eb1429048e26f823080fb017c00781df14de2ce403e8b43167604f400283e90ba612dc05a407d968a2ce40ef8a6f0cfe017c0028a15066a1b84376866716660b148398fe300fa2cf4246812307f24dbc3d8880d10762c6a091cb3903be29bc02f80f9adae12d4213407d83be29bc09d812b027a055c07c88ad0806256c431893f090e5b5c80084b12536048c03e8d70858b1bfc0ef8a6f02ae001450a81e7166e0ca4450878f0f1a1ed4162861316790b1640881df14de001450a936f0c1e0fe41628610866b077c537912b07f2001450a8b3902ae426c59e936f0f6e1e445a2813d16622cdc19a88a087d705442478b4284632cdc58d802702db0cfc5a24151800203e44568b3902a208c459d83ed02da482c3a2928707d5077e59c80f9168a119459f81df09da0004b48958283bf2d1458d83430e02149410685450fca20940ef8b430b56467c369942a83bf2d143808525041a15143f3872b16360d0c0008a1500ca077c8db446596360d0c3808525041a11949e793bf0b5601943d1446596360d0c38080f909da00045a185ab09121192292c4e5168913b650a80f91672123c1188b3b168605b42ff83ea88ef0cf41e544658ed62cf41fc964081f32ce45a2852509da00141188b3d142a035c108847708ca03e2276c6e9198a13b2292ca6f168a13942928b430bee1f8459e452589ca2ce43268a150a4a123c3f385cd0e5611948fd464d841a00045a18b4516361394326943d167919363828489227e20ea276cb3f0bd211a42fb860316862cbc1dd87050c9a123c59d8a15000a03845378b451636195c2d583432bf61e943b5882b10460fe43e787ef2a52496c2768b408c9b2d0c5a2865709be173450a800514de4fcc3f28b1b104a16ac1a1919e8b9b19341048b3d0c062cbc2fb8b430dfe17349f9464d94de2cf43018b2f0bee2d0c37f86e904222ce46628b3f09be515c2e6c82f1635119610880ab01ae1734272846514dd1736a2b87ed0f222cdc3448b1a88cb1c0437186db0bd21ba445684df167e4294895867f093a0fe43d98c8b16760fa48ad84650b9a193223bc0d70bd21ba4394872b0f621f9c23b945727e6) (ReplayFast.packedGroup 6 0x784045802d024236140488dce840b3da47b786091ed907ee29e8c3483c355b471d8c351d6d036608880a900e201cc03c81fb06ca00140808109055609ac082846101b6017c00081e102923af406c846b06ee48fc26e40d981b23b1a0fdc079044e01cc0028101021202a4155811104d604142308071242e100c0f0863303f608141ae846a840b0aac082810902021f64172846a83f7036c76380d91d79078611381ff1b46078490b82d5062d07863c092990abe18b426c841a82230444054807300f2036c7628ebd020204240e9810501da02f20e9c227257a029c47141118152044475e41c78c123b1a088c0a9020a568c06d8ec7110603660008c750c123b12038c0010e6201c4002810500e6042494180a9020201e406d80d9035a04440e3826b12763b020e3c461038e40a441441c7844604841848de3005906262778329185d0446002810500e202a40d6807328fa08a402f80010c922eac63a8c772a865a4438f847881b30e740828071015206b4039823d094a0fa4324407181b604140388073047a3fa42c884a5110602a4ad1864880e34a0c1118109020201cc03c8001053a1cc406c807103da0c240b084c501520414ad19191086d036614e823900021cc4082807328fa01e406d80d90db21b5c401870d16a206240f680a5062a04442eb943528d640920c4c10500021cc406c870d02124a0c5a8810103fe0584088c0a9020a568c21b40d9853a08e4000873100e60424a3e92830446036c06c9435078e25ec32085d7061e28340ba40d9853a08e4000873100e60424a3e8223020201e406d81f3122e50d4826929280e307fc4818070817b3b1c71d8eb91d76182494240a9800a1e7405e811106860364002807900e604040848105038e02a4119800111ea209c1df831b03a611b40c481e1204a199c0b0849310062114692868b09e5062605e81110686062406c800103f5078606c80bd02220d0c6918111017a074c2368201000a04141a18001031201a406c88f509c254bcabf85db16a234aa0e9c005104e071c0008731017a062403481110686036403c807302020424082829b077e240c0ff81611a460014119800111ea07ec10684e12a5e176c4a183a71a55062605e811106860364002807900e604040848105038e02a4a3e829b077e1214b48836b0f7a16946918189120622748b6957e831300142188343000223d423682010e0a1384abf8fe706ae34943e185408223036405e8005020a071c00088f501b62b9c2d5829d0f3a1cc40888acb15c2137c7ac8e6d04f23f1a088c1c7000a000405e88f501b22b9c114805f00d219342d5883b101e1d3412840d9800a02f419f833d01b229e408291912afd036605e833f000a0cf403c80730202042418d83bf104e000447a8233053604140e380a90e0e0edc8a3878f0f0e1e1406c802d066e200c71586550cca2c4c8c0868b0fde17b458481d309050366000800511ea01e40398101021204140e380a9228e1e3c3c2878706fa08140c480bd067e0cf41df829b0e0e0d441db8111162621140a481e104b60a3c3de80a704e62ad406c806884b70014220957e82231df41db88270d16413c8cc82a904ae04440fb81d3886213d2088c827077e0c6c0ff8315014a19541b587ef0bda01a205ec00500f201cc0808109020a071c054829b0466000447a8827077e0c6c0888a85017a2a34333902902c2200c15481ff108a061c4818a8f14da1a2c1be9147033b488c1ac40bd8002001447a811115262a1403c80730202042408281c701520a6c41383bf0986195c14e828f04721e7405e802d066e22747158a6d151e451c3c787e92b4a0be205eca8506f62a4c0ce8a6d03a62a542ed83130bda2a2c05e957e83a708cc1d395a507720e6a0cec023150a451c3c3819d151621a4abf419d95261bfc1db85ed0fde55fc3458441151d0446002879d0222001403c80730202042408281c7015208cc0ce838702862c7a0cec20d038e0014000873111ea04445f386ff11ca238403c80730202042408280a9076e0a6c11982d1104e0bd40ce8149066e05840fb8be10862138c32b957f088210f45f18bdf031e1a2c2f690f1107a1fcc3bf87d70f9e0d6c1ac84f720c2125412d82b107f611cc3b385bf0bb215420cec111000a0a6c0398079021204041df81ff12062c7c4838be3064e2f9a088c00500f201cc0808109020a071c05483b70536000447a882706360d043838111030e07b44838903181e2cac345837d228e1e2c3c387cd0efa0d641549029062a302c32a8665029a1fbc8c085ed180e48b41fc95a5099904461a08005020a000447a81110f3a176c60b8b5118010446002807900e6071c3ce8005104e042408083bf03fe0584184830f05360cdc00088f506820414054823306360dec39888470222305c1da81d3074e06721dac0052b4a43420e9c001000a23d408281090a1e172c0cec2b5076a111c60341118002001447a870704160dec7f28789103a1e2c3e687870682209c0848101077e07fc0b0835104660b4406d86a10d0e21742658111196e3eb2054c005015206745eb8bd106822a0a0cec005053608cc00088f5104e0efc18d82b71b4607fca21830f0f3a1cc434e884706ea0db4218868106ee0e840ce84fd17ce2fa45f181d3163d13f61a094ff182e303c59585db0e5d06765428a95151e))))) (q (q (q (ReplayFast.packedGroup 6 0x10a62c286bb0c52089c2b08515118e0b3694b800e804b1614012829785fa0c2c1848296804b18a42c286b50d760a74300802481a30a9c16686bb044e03442e089a30bea03221e9c429143103462e786b50d760b349f89287043e18a417382cb06ba089c2c08615092a14540688a0e859b18a417385cf250e0b32120c3d304810a5e31482270b820c5c2b082968b9f14ac153870b03a237822e6c00111461582079c28501e621422e5c293296917160bc8177001d170e54d84e11321170635d86b508c9020602680808b7f1b5c38593a28b5b27fc197814b09ca08349ff8a2f0f1613422d3cdc700024cc22d0c58109420b72128c04d009609422cac00515991646aa6903c8b1f083caf444a9805a12a46ee411f846e047a14bc2970545162e2fb87ea8aeb009c5f343cd9d7a244c73e430f879a3cb2155c2ab061d15c615594468aaf0aac6be455185561e6a226c2ab08990cd6155833487db0aac1f6454b85561ada096c2ab02590e36155838c8a930aac57243d585560f5200cc2ab0031010e15580428a3f0aac3ec451585561db206ec2ab01b90b4e15582d283cb0aac0f244fd855640220ffc2ab03fd13e615589e289ef0aac83744f5855641d2279c2ab218513be155889c89bb0aac78d406b855601aa267c2ab15811336155891489970aac4f744c3855627b2250c2ab13d1127e1559000892f0aac4f044958556277a23cc2ab13b511de15589d888e70aac2b8446d8556273a08ac2ab02291196155864088af00e4220cd6f0006438a21fc48f2a5910de0c588b888370aac385869113c1105e8eb849d264910061558001114640f441b80c887f731a40568b8287d72d8403e8401099d0f3e0728884878f54dc000961c84030804a1d408d85560bac04683bf06920d3c21f8fa71aed0efe0bf834e870b0aa4b444215870a2af204fc2ab013e2de20d3c2ab042a3d4a0a6c14d0e1213840d343bb85560faa18ac03b06290cae2fb922d06550ee622b9632876f01046f543b59c9e3b7413d8f30873b17dc02a96d28587053c21c92fa83db07b4161439b87761a8a1a3c215068d071e42d8933161100be0828eb71d7a38ec1cd803501da3b1c0e3806108d200ba1cdc0db1d8902ce38380b28713013c6e480030a990e0652883e913850df6000800515210dee26f95dc86cb152c2d6435b87d202d21acc0052c390d5e001807e86a31f541534329acc602d2193ccd92a26594c81f4323a536594c66c425fa006423c310825e862b014420f8082862712249f940b79c0602dc70f430f817206d419b8f1a821b00ec08641e9ab7a00040f440a181421a7c22742fb85ce4cda012c0250c610b562be90328593082c23b42c790ce0b2215ec015094107ee00f81fa8563000c8ca429b855622f213cc003237d09ce00192f084d71ba4308405380a65a1a134c0db010d096e2fe849e818f00f40638251837e0aac5c6423d85561192117c21329da00143ef42298d3622aa112c4970e7d08162fc89f483cb00f40f241ff842e447a0fdc011109d0786155832280ab166402a400984d200220e9c51f11ba10e4479858d03a612746a28493026e2bcc8fb8d5083a7147c0808a5122e610e4371819b1fce050434f410188de04040b28fe70dc645ca0caccb51b66122c40b4173845e2eaa0b5cd370a2234c20b2c00500ae00ba0a4d48f069500be0a4800302ca00bc89641658006036c02f800124aa0014a599533104e1c0410583cb0f161cd40b2814b02e650143ae955a82cb2f2467087c919bd057e26c84d70b42105a0a4c003000254cc000800302920014a59833d2b1d05260018005000252cca99820b0372053402f816b210d048638087091a2904460af9412821b013c04140d989f2179a068c90d001d02f6068807c815305741884093854e0a742fc829881230e040488cb1186e0dec65440918d420af41c4839519490236148829c80f30654163836c80e700141a74071801e000e3ea80a91d8e0014001826b01b201c4054810502120404039807901b6024471d95a304ae3af475c808d1d41024675080931d7a3ae40468e731d8a18242ba88b701223b02046c0ed017a361c79c8f330c120894942808d1e6902f60768ec51b2a3b0474580bd044a029c01689d5136e3afa049c0ed1cba397c72c8e610aea18247288d850b2a396c04892eb1ca6089404640918b1e1ffc40087a10e262e548204003815204140018e3a811348b43b14003820a02a400195a30152036c0448ec7011f3b143048ebc811302a476381050152022475b803501da023c1688ebd00c211a404880a70baa179c229846705f614841d9408f81b601e40398101021202a403880d905563adc29e803507ce1e541e782251d8a3a84739858f0122029c016810d011d02460548005020a000423085cf1d81023e01189d520da188c75f408d814e2de2044c0a900060414235400381520364038807300f2042408080db020a000c1128089011600b40498115257a374a044c00101da07ec1028da1044a04543928c74800703b40f0800101da000c0458093011e02340488dcf1e8e3d2c7998dcd1d263d0c7a685790b1e0f9c04486091bda3df43cb80610b8217142e180170e26081c2348165005a16b40ff91b10e0205240af8ceb21e103660548005020a0424080807300f2036c0768227022209ac06c81d32b46) (q (ReplayFast.packedGroup 6 0x1f141ab86cd009a013c91f83170dd63b022d6c9c32c720a822d2d639001d14fe4968a6289eb00ec1ab42518046026c64a41b58a7e3c5a068c03701a24c5412881b484831ad435d84f500860902099c5b302650f761ee96428b3f18542d0454f8a9e3b8a130c17902fe198a018c2611c1e00c471f408182ee0202052c69f005a02943a445678006228c49b835709de1ea22b2d64102c915866a38d168abb000404e9120814b029433145578d1a5b4cb0e410380360044081810527d611b2299cc5b000228ba28acc6d0ace314a284c695271d13fe38186ff18b5133e267892b17ed133e03289b483cf07bc0f3895b099d06fe0008422836b06bc867809b036a06fc474802d0ee20a4408a42cb887614ca028c05105950d5e1ab808289df155c44344cd800a228c4ad9642899707f4a68448f891e3542264c6ab051e129225bc00515d512a6134800e894f166cb4a85e308ae003a0dbc1b70382198a24fcadd15fe282493c8af88923055c8ed4487892e16ea228c4512c3e13fc2f9901c88cb45dc284444d8a0a4e2c3ba44238bee56a21b0c46506c2132a20fd1ef2add0e7e1cf87b886873fbc9dc40cf82860d0c1f4803f083e041c2dc80cf0002108c2c1800f0bc651ec3c9441f8c6a0d0a123c343048e107c4518343084600fc14e88730aee0a9c2d9800f27d21c7404d8092883f0d0c0119030877300fc1dc432591e2002a006c00d0b06598c192440b9f3e0dfe3528f9c8687050c3df803f0b06534c806809721d2024a192d64908fd0c4e230802084c300d40198e028413169402d84ee838f122c0e342059f761a9c7de41458636082413086170466209c90b8001012a228c0a2829d0f3a1eb400785b300be1084102922d0626170cad2896114c21c241bf908522be581a189c313287201a2189cf1109162322130c0010b6a1eb2104c31b00021eb4413829d046e1e742388001012a149429a8421225a565c5ab820394c2571a0d4c0db001d061629581a9046504fe10b812f035e01bc09f40f9a56a56c4a9140219722061401080011436080c53a820901f22e2c2718b2300ca45ec39a878b25962dc2101c0f9171606145b890870f161de45918b910cae00840008a1b04c2084430783130496497c5ae802709162e242fb85a91a8e080c4638b9312221a945aa83451f050c4e0108b9104c203e45c5800114362dc45bd8185004e122c5c490870f161f346a3850f040618dc14e8b5707f2132424984c1083e3862130c0f91716137c5c8402181f22e2c5c884df17222c8c4778b8f030a03e45c58657233e20b43c88b71030a22840108313143506165b88987172103e65bd8b91030a286c5b880f914ea0d0427284d1126a22ec3c5848b171e20945c4826116ba1ddc2d4832484c3100c87581f504c10c960c28a1b16e22e4407c8a75126a122c5c4840309a21e2c39a96bb00be10b2130c667213508ae1a186592d76052c1159428830b00040c282610db65a4447e42619646061400088fd2d221b8c5c8800514ea13941068b8f0dfe0c94aee850f16e2098499186c4864b001453a8b910fda1e442688b70830b2e440008b8f0dfe001453a93f30fda1e440c28b228627001453a42c98bb61d62130c20b068254e43c787e909ca0c4c2a0897f10362dec5c48b8b08061274b23418585922dc207ccb71000a286c07c805f04c22c8c5ae95b11712113419f8b9081f32e445b88987030a03e2130c0051436228c02f807b16460c942268b89198a100c37482610ec906165c88703000a286c10783cb0f1e1ed43f483f90816100c5c4848b089a46b4367805f030a2d32229c70b016a0fbc7384185918204ec095813d10e606140bf800e830b143c0ab8185093e241c6d185d312fe12dc6e1444d81ae122c3e58b908853035c2c743fd8072113408283eda2424fac1aec097086509261248e86861b42b402d84a880ef32e403b818b16a50b9e16f88ce8597012c24340c78096031a160c4bb13090afe00088a30e890a5e380867c850f4f3c62c423b947216b451642298aca18ba0c9c6a1050d057e71986a51c61024607d92330121049634a8509094e242a08ec6270c4a1252068c09b23c900960428a46802b009400a8fde804b0344007401581a2192c01282e70c52089c180834f0b8200142b0801507f903467ef8de105820d743258629053a03cc2e0830b00723252012cfdf023a18a417385c1061a0c04a13802507da003a012c0d105ce37841ae811d0b820c040128637008e568c5188c6518a631ac6d38202823b0a7411388a6804b0b9c81286290d761ad489684cd0cce17041138ca702c2509c35f864b114e12cc20088d105460ddc00284dd08ce548c1e3823a802b0b9c00a85cf075100562c28629044e009416080150ac2231c52180bd8ef6003a00ac1930b8218a417394270d7e0094092901b0582047400e8023002a0d742c280d106ee173c113815f07ee02f413082bf080608a205ec73d0cd21574228847f0702571c61180bd0921057e113846316a2057c39e86690aba167c229415f857e10ec0af41938c5216141138192804b18a417382cb0b0a1aec35a8227004a0a5c2b08619092e26ba14bc6290b0a089c0c9862905ce0b2c012835d0b820c2c1fa8814804b0094173835d0b0a18a4a1386bf0d761ad4113829708520a8c30081fd01e60b742eb84b31609) (ReplayFast.packedGroup 6 0x1e449d68be6828f300406a8b2b17ae2ecc1c380df1826081c2938be7243a051c3c78a290f0a2fd400183e903a247b460384890bda149410441d181aa2cac60782b5086e486c055843108bd051e06f8c1301aa2cac10391a3243a143c15a8c0101da304c23a82a522d6301a06fc0df180104fe4988be681bf000451480d516562ecc05680df181e10dc5f340df800228a406a8b2b176602b406f8c0723f61cac3c6870b0d2214843638377243a2f9a06fc001145203545958bb3015a2f9c14e843722d6303a06ac8f901be304c0008a2901aa122c6008bf5180e482c2fb813f182e14b438588c7053a07444a684950b6a075209fc0df1826000451480d50916301c5fa8c0117ce084c5d988eb0f1e04dc16388f30fd256946078511028d035606f8c13000228a40d58be704262ecc06a8c1711d60e543c791bb0e5a30042888c0f001e23cc0ed40df8c0e0a9c5f38bb3000a07e406f8c17072a54b4aad89b31801037e0fc800517ce03540c2829d06a20d3c1a685751092037c1d3955b2b4a143c09f8161023d08260028be70aea0f5caad85a904f107e60008c1309122fd46038c0100064d9a06acbe7176607e415380d51b0654b45eb83770429035614e81f914522f9c007805f026e1c240c2955b2b4a22bc06a41f9800a06142ba80712ab5076e02f9085180d06ae09b871082df1f943f187350e7205bc0ed81aa83ab08645ab8967090503be0008a29129e0e5c8dd90d1091603bc5fa8c07098e0b1c6054151800228a40a88c17072e46ec868848b17ea301c2fb843921fe11fc0f784032b4a04ec0ea4151800228a429086912412162c1bb86ef180d04966098c1717ce2cac1cb8715235628a400290d123761d04aad95a5091209cc60340d59596301a047c0e10006100c8b28613084e4e6c5cc402b81422bfc0158b0315ba0de40478021247246ac8b1839714121e243c691bb103a20449998aeb00062a8c2ed8853059248bc544800f15ae1a043688afd2a5606842d4842f085a142c20384052af60a745fe824307e22264323408f80562c0c0508aff03f22b740158b03024a023c12b8add243a1e243aa827f1545023e0158895011e035410b82091306050418f81508413035410b8209011e2b740508aff107e2be407081508413028457f802b03f22c0a0d4c46d06ad0546085800315d5023e0508aff00562c0c0fc837915ba028457f815115f24ccc2f6808f2a690546055837915ba00ac58180a115fe22540d48ab30566282410b80bf0172038455183950ea623ac56b878913ae207419b922f15fa207c34e83a1039e05420d4c0eb0c0607f406a8217017e02e4104964081ab0284153408f80560494581402b95d6023c55180a115fe2b740158a09132a094c06a8021072602b421f849f159648fa015c08f1546028457f8add0e0e06a401093ad0f1e1fa4015923f052e4cccb4b894515f900ae58081a900422a8c56e80a115fe4eb43c787e907260de404782f921a254b457e850f26660b344c9802b052e2bea015caa315ba028457f81a900420e4c580865700562a22166c691112a02c46668937088e05d214bc0032d222b2c20186e926d617ec30284ad084d094e56e80a1030a282457f8b010dfe415445d8787247e1df48ac8afd2a9e0ddc1d383a5157a2b5c8c1904f070a2b3a047c64f011d06a656e8b01112a023c05881a9042e000c845893701721a120d4c0a115fe2be43e48a88811f264c1a780a115fe3b1c15381a9011d08568de80010b9e18aa07cc0cd04e90286abf8add0e1203e40008a09210e1e3c3f48253293a2be42fb88c715ba421c38482531a8e1e2c4128aeb014218dc580821524822bea050c89501f22bac56e82531a8e143c843878f0fd200045048709293a2be491c8983014202d476040a1832e3fac90583f107de553481a8501037a1114050890884a72b74843878f0fd22bac38480f900022824107923f052e08542a183d90ff5085644a850f130632bc24e840924d6094c10a83ef0ca2130214bc0f915ba225414b88490a1e15bc07c88c6852f1c2c00090b50ff504961ca8aa281f32b743848a890002282444a8b012afe1a243c5878f104a1fa457585b30b6a03e457c848b293a212491f850f04a61c2c09242539306142491c41258b6a16cc2d488ff1ce2100431b86550ced03e656e8a890002282458086890f162094abf85a9112a16cc2da829701f2579c6a381250c6e143c73840f996022a242d48add247e03e4565834d159e2acc007805f04a50a5e580870b024a50fc91f412595ba225414b8d470cae143c91c898315f6065c09241f98bb62a8a03fc2cd0bae169418b821f2a9a231c03f8c012452201489584b909662fec2d684df1f6901fe2eb86190dea231caa685a50c0e237c00083cd049a013c01d807f097e12ec09b84b5027a2014010856b1bba07e46b345d78b4a18542eb824d0bae169430a85f90bea46041e645d78b4a185460084bf100916b6601898b0a2e4e2c01045a58b5a16922e0c0a72c8516b618b8001017a079e0f3842c8b4b0f1c2fb8317090a03a400086af001d0c5e00085a483cf00ec0f3868d08460f1a0f3d6390076228c18b89012732079c8754317ac7200ec45185ad043e0c5c03a85c112f217fc2eb45e98ade231a2ebd54d097e12d425d81370fb637742c8897e8b83256c87543179146))) (q (ReplayFast.packedGroup 6 0x1409b82f1023a1aec35a849703c6160400a84c483c7228c14e83a9052609942d0411d8b0204f4887811d0ca5032668480d305de16041a480c90c52224418085cd13ba3782064cd090692055400288a30b021d5c2d980c9258a078a064c30f0b0234241a481550eae16cc00288a30d7e23fc09b856f01921004095813b060a0a744cc8c94861f34242c0834902aa1d5c00288a3061e185c31c430fa58a282c187431188c612e4230430f835e078a116c22d1d810c362cc8001053a132c049430b874618aa17cc0e9079d0ab68b3916f075108f60d582150479016615690fb16422fc45ed8bf700b2253a16dc5af0699078e30b859e822b07bc0f1811483670ccc0d9853727bd057e0af8e2e85af123c52b42cd882a283c90842a592b62412115c1ab219d058e1538be504562ca40b182a5182a0e5c16d42a582c608ac002958d243a4344a96878b0e6a23d40b18005054a0b0e1a78ec0854b03545ff822b1652144c60682c30d2242bc0b1837d000a22c4058864f003e053c00183e9054a1b245a88bcf179a030446c909f061a109a161c22b1652143c0b1958b21a108ae5ff89b317e5058e1be84e501a9052e1158a591a2e24d469b8d17068213942b0881b0a1e35240a5861b093a058a115c4e51a2e0d0445d8d53058634dc115814b170d0b0e49a8d1684571394380822b1a9e227c3f6879109a2345a115c00114b2122c6a085f722d610e464d847f07f22fdc0328719045635246578ce482c7000416186ca8297139468b83411a8e13443c58735126a01ac3808d4702c6271c90693610ab2017c0a58d4908de339465784cf14b10b260bf821a858f09d49b6849882b7056c94042bf80720d5c2a889c080a3544ca678050857b1b0c2118062818f40ac3ad804d018d0ad614d835685670fac28180fa846307a42ad88fc837b0014000911a82af31d462d8c8d0e02034c555820d02ae32041a084d118d21e2c1f48825037a16a4afd415782ae08c2152c34102964d820abcc6902ae0a9c4d98c7482af32340ab8c8f00fa316c8b1878f0fd2215a0abcc8d054a01f40ab8c3f05661fb43c884d118b50ace27282f9195e321a0abc32f1252321c2898156854b058c3338c3f191a052c1978c5b09fe236cb00415798b6351c0ab8c8109c208c60698aaa82af351c46b88db000a055c6348849109a100c1188612852f46d423884c507520a9c1b3861700860d2213fcf171c8a3a547898f1904ba3fec43b4279a7de3af2139c10504cf06ac0074253a1921f1401d804f0059094601c856684930fa41134243a2c644248ba42278a36461210ac00502fe05e40f04213868a200a06ec2e1023209ac06e418985ae0622104c40b1f41081e09b834e84035a241a5411b8046046a0ffd61521d235ac198868283f7275c28f41f98b4e56720edd24f10f63b020eac5f7057d074608290de8393004c1284015802a265a00cc1ef003100a601482bc803b00740fd41c78a3222a20dec4e304cd037611380dc837315e46f6419b87aa198a0c2d5c1128d05ae1878ec682bb160419a415b82aa10620acc2d110bd054608283ba8033078c00c4147838e290209fc2b7062104be2b1830b06c1049621c836a81df3b241248f2e8167228c5288439197a02842a983f308be02cc37191730a0a4fc44a840b388723f9caf181ef2385028621c819b09461ebc1fa845c803f0284035850f016610e466784a3029e0b0c65e819b0dc612741c68011003e1ebc1f9845c8167000436585170286494a050c6910a1e01ac327903d01660014058814f296654cc0508341210e1e2c39a948f0db2105c2ac81b881bf00141a640b38d22228c5288ccf09460d548ad88d0814302c40a7925480d7037c00294210142037c29b806b096e00045bd8d0d1a6602cc3c587350ab208046978caf19b901be24e846480d70f1c06f806b2c82143c05081970dc606f407080ef088e26c4630857100de05749c58493271e001429b8cdd1a5e25bc3e88791024a34dc1e48d0c824b06148438d0c80d7143c1e380a101be038407785390a6e26c403540ef8e921b8c8b7406b800234cc10b819700d60fe41e38571088e111423d812500de45e469781bd02b21a0466e8451234e197464c87cf073501be03780ee824b15c4070815b03fe03be10b84732c89037e05083c70a1e1a3406f86910bee333481e84451146032420d85e881bf0f1c34688a3014214e429d85370a1e34dc28b802101de34bc06f812507f20c6c68683cb0f161cd43e691a719ba04bc1a28cb2825f0c6c015960f22f504962bd83c681bf0f1c451868d01de17dc09781410d3e1d94b21810b0822037a085d2a3001d03be0cb88a5093a141c06fc447110902860b583c70a7214dc2878d310a26008406f868d13620a7491686ab099208dc8bc80a102c2243c0c240a197d634345278589026e028206fc9b1078e038406f874909021b6c371859d0bf6032436040dfa536085c00281851d82015c0858c610392126206ac0d501be2f9c0928c0101aa037c38a8c17165603bc0a88c0e81bf2ecc0a380df0d32304c06a8b2b040e04fc28782b522ce300466591690862301c24481d514520014ad2854503a21fb20eac0ad111244dc8fd413f81be304c06a8b2b03aa0f0409f41d581be1a6460980d51656081c00281d10fda24e42a084892ab656940478c0683a3) (q (ReplayFast.packedGroup 6 0x1da43ad801707be58542fc88a3007205f4239848d1ad209146304119802e0f7c10c804f002a17e4ab3828f0c2e571c08c81351851086611c801707be09e4233850f06360864ace42798432318211ccba90433571c040c08d0731013e2fc88c7009e020418d8bdb004e556c09b83d08103013c040816987322ea2040c00f009e2ea4ae382910bf2231c000808702fa02040db8168809f08641e6824d009e00e40414219802e0f7c0fc8c6108ce143c18d959c83f3571c23883cd2aaa045a09ace152c2a00540009693001e0c6c1a281f918c2118409a821919b2024c9388762826b0004b49830b026a145403e41f99fd248b418d8c61144e07e20ffc29d0526005417681ff118e034c1a741ff85da0ecc0cfc137251904fe09f8523032e07fc8ed938f093a1b840cf81410e8e48ea0ffc13715dd04fe29184390b1a12d422f412f8d06001402382a6803303ac0fe80191aed011e02386830c0e237418d812f002204fc0ff829d0aa6000430388dd0e8648b42418d0d021610f4452919a827f000409780110d0635ac023942d0c0e237418d821f23160a7411c87430906343421d943305b904be6b58683008e0c6c0978155000211c48c5813f043e5854138875b001d04be097831b036a571c0a8c151001d04beafc8ba880230c6c3418005008e04bc13c92190bee34d413f80112b52003a13fc129000a09fc90c42798d0600140978d6b008e0c6c19f806317d609e481488a5057209fe09c81d484f309e4387800e84f309e45e9922d2da62edc21c8bf122ba2ea213cc15507c6515409f821f22f20caa097c2d7067e1b0a08cc2d104f20b6408c812e84db0be43a4426b9432292452c824314a5097e1f988f6835300ec0d4423f87be3ec42be8579002a3efa116c06b21a1088e119822c840b549430641fb89d206342898b2c824f35cc09341c38e0e13fc62e416d9dc601e40b6417f82fe01e477181c3097e056c1bf8fa083873e7c25f815a82ff12ec7714179836a08ac1cc415b9baa0812052d1e12b8d01e6771801700f23c4402080d5038607ec25f812b027a29fc052817907de43941a48615060a056a0bcc1fb038612fc02080d5025629fc05e80a5844608fc402805b215a05e40bf836b08f6029211fc42d071220120fdc4b5162255aa0e1c4bf25d2035405e880482cf1a947bb40fb92fe0fa430d4079802e3b8c7888e7d00f212d407d866f1e1e3c5c30f8bbb0ff2202c6f9816681f712fc78c40799e2a078c05e40179dc6005c03c80fb0386078e1758583008201cc1a7813703f6046413585d103c651ec40a41fb85d60d3c09b86610db21b8416083b28387005c17584b500f203242c18223082643a41a482fd060a22cc0adc5e30b36088c1758053077e185c24a81b711fe0eb207dcee300f2005c07d815b027a04dc2cd81af0192160c20990e9069240b48da83050c2a185c0e1849520b21a5413b84bb07d219ea0adc079002e056c067839903f6107415741fb8b0643a20adc0790b0643a400b8079019201042cd85e302b6070c1f4825f1855056e08c82fd1bd615b41a381fa81f73b8c03c801701923c5c768815b1e321a9c07d816d03560edc0e18cbf07d2331a07dc079002e032407d816d89761b2207dc15b1da204dc07d415b827a005c03c80cf07320b84788834d28a62a9a03cc01709da0a7400b955d050a01e47688471023a12fc25d827e80f3005caae804106ee056c08c82e120fe0bf40b693592262455c216855f07ee08fc497828f00f208820add55d06ee097c25f815a84bf11c40da415b9e2a3c641bb81c32aba0ef478b8eab053e1a9c2388e950b92097c3ff88190bbe16ac31f4017817a09341e68457002e12fc09e8922802f02f41268041079a013c0418457026e05f400b81ef00a60a54279855f0b46056c9d98df1096a12fc25d83e924d609b200bc0bd049a01041e6804f0106115c09b80170866241c25f84bb07d209b64028d5f1e25099600084a7052a033c2bb82968407093400a8f1883c7185430b836082b70f340ad844081a30414068411d85d608f208bc4ed1c29043e25784d8813f001445180eb013e07f2065c065175501c62ea87dc804b006c0098356802b009400a80c90b02000430b8615114612840388133021e003c21080cb059604742ea811682bb568c1368103820614d208bd0c9053a045c23384af02ba3b04ad18aa709ae07d426a415d904e1e7404a912d0406565a08ec0010f8a11742308535009a012c27e91e48197032c064800f002a047466a8ec12a8611ac17882be823b01c4064800f0842005489692348197032400780150002032a087c0c9017901c6000801501921eb2012c0c9004a01c41534025802a03242544015800a0a9c087803d002a12fc00288a30192160430b86152c2a16ec007811d090e16644c787690eb6057420d802508b9043e2c0810f002a16642dd410f8192003c00a858119f20994002875b0ef6043c45196150b7a1c840f14265800a00e4ad441e38b0216ec2cb849509f609f4788410f83c600143ad87690b0233e43bd88a3007205f404187650f8e012cb0a85bb0b7a04742cb86170836043c12284f883c70324007410f821e12041ac4015802a047400288a3097a0a9c47f9208802b047409b8005114603242c082f10d761ad424b81e3002a428403a906909de125432282cc802b) (ReplayFast.packedGroup 6 0x556c02280db87d23b8a054c42f18c1001e026831b000e059a022c0ed0e36011202ecf11053a00143ce80a900ba2a7c3a5800102ae00145538acb0ede045a02ec0050006003c1a682f50152036c14e879d0002055c0e1805d002e08fc142800102ae22d44b285eb0f161d3400b80031c2a093c40987170469036e00286e6815300044f885a90006001421783df002e1b9a02ecc5d153e16ac27293f3041a50ac3f286d32659014601e82ab066e16e2026c00f00071f54001402f80720d5a001c003025e00bc0268003025d013608283df00be014418a804d245a0592028c01700890136002803b06ae013418a8025000605942b280510dd20172022c0451c2a000c3ea8105021200ec06d80052b9e38041ab8ba903520e6475e8595015207b406a82fb100901160228e1500061f542ca8ebc808b05e470a8003020a05a40bf83770936000c5d48105000206948fc8044834b057c0018bdb000a2a1c1058ee3020a391401a9535040a17ac4ae83411d7905fe0018bea82f338540bc8005057d05e670a8003020a05a20afc15f0002055c002816311ea059e0b6829d051e059c00b83df005e559a0b3c29d051e005c1ef800106a2139caae415f8002055c00288f502be059c1cc415f8002055c0b1800511ea001e082829d002e1554002815f002a05b43e9936d2ace3c5c1a780df05a20bd415b81791da23c64755829f0d4e001a0bcc1052ace05de00292e882db00140da8167a5d23af20afc01707be0014126955d0b0e0a3c94681b482a701ac061801f0a9505167688ed50a6e3b5a09ac13509763b5a09ac57f1da9031e01c8105018e0a6c1ab813702ee05f40f04079826e04d47608079028600043e293c32a860afc235413580f2050c4c9407980f248c415a9190823320a4565829c822f31f42728aa4820700042ff803681a3011c06840f7a1d6029207ac463095a1182068c001018e01e40be8039026e1f1c09e846b1f4e568a052c3c7006d01e6000808680bb136c76095a30349013e353832c806f00dc027800102f200dc08e805c806f013c05295c700f20004007803707da040a052c00f01a2017203cc00f009e06d40688398809f00040a280a5009e03d402e8079022e00dc0e5962f03a202641ae407980ba02ac03c80a50a1e000418d8849145d01e6052850f01ea084483187e70e56013c0a291fb01ee017c08b831b014a143c4248079053a567462b8acb050e317208bced104061a9c78b40f5814a143c08c8001147601740558c5f0e12223c06b8c7f0396054a027c0a50a1e0ddc8dd81190002181c14e8c5f0a66013c37d80ab12a6223c24180d718ad029609a80150002228c0af80a5023240f434888ff2d26319c2898116814b057c02f80f5028a005c1ef8135002a0294636415f81ea04d400a815f0636059c364805d0156000451d80f70e561e348438c5e82cf051400b83df02b601720afc145002e01741ef815b026a051402e80f5002a000436482d9186e317c09e8aaf067a389c29a829b018d056e00091210ffa10aa07ac135002a056c0b3816d02be017401b848d01561bec303829d245a03d428b811682db04d400a816d028a0a74027811d00be080c78b86a51e25059e09a8001002a05b4081815f2d26051400b83df0f3a02d410181671e2d040e081805c82db056c1044145828a3b8c0008135143a0a745d3804f0e1202ac1dc80cf090606442148bac828b04d414e804f000228745d380ab01aa1c0c0a283df041e0f2c3c7872d01ee21ac00a80b5175105162128190826b01e478a411987620a7408c80150002228c09a903d1eee23fc0234135809e005409a81cf2a9d04d600085270199046602780150636567408e902c822f04dc03e40f5a37614cc07a8c5681c70bbc11e40898002228c2f4407980ba3c5c2d4860701c63af408b80d11d2a172403c81b5011101e608b85a901c63af41fe807905a20bc41728f19053e219208bc5a9001e038e01e954d000206ac11e811d219e03349f8809905de3b441b9854d051a46fc1c540898bc23b8c18d83df0b5205fc25f816d100a324202ec29d009f013c02e83e907be005c0008e4502e604dc914405d81c6571c02e80890e16013c2d98001114600542da8e710a1e40b41bb8b51059d038e02e80890e16013c2d98001114600542da8e710a1e40b41bb8e4501c6045c29582cf004202b44988a4a822f087423040e38e160a4414785b50b6617e400088a3245a1d2421090bf19b2175400784790616134a06cc0150149022602e8015009e0224052c0b5001d022602e804f0002228c02f80892b8e0e6408b82911d7a051403a807b03e610ca044cf11009e017400a8fb10a9e3b8c21083e70f321d443ca87a1200648b41428e4501120a3c77186071e2e3bcc73e82d513563c0406c8f0e81133c5c12e8e9480bb0174276808880bb3af404485f9118e087c0278001114602943ce819100ba01d403d815504260f8c07181a707fe0fac76840a59e2a07e406a86751e210226007804f014a0a3caae80d5085e02241cc8f15023219bc0ff8f1882330e641bb831b07d21c8a052c04f2b8e10bc044c3df002e2102027c04f0432003a027c0a500023914043804f026e05ca027c04f0ef600043ad96150112000401c95a0814b00040278119010e585409a95c7073202941488432826b013c08c8001010e)))) (q (q (ReplayFast.packedGroup 6 0x30241248c108017006c350800b00de143c0008163000e1eec0398517164901ce05083f3044d006e350807317d5002e35080110036002c039401b8002058c003804d0636122400886090bb602046bf400b8002058c00380170156002c12b800529da1a841a1848901361be400d8b1f17be539407f853108722f8a00dc0170156013418d90871a8e1e24140801a80170044005829c80e70004026831b000e00143fb808f0649002e003800102c6122400294ed0d42005c055804d0636000c1a1800b010216a4216842f00e64e6c1e184830f1e5424592400b8002058c00384890df21a8400b80ab009a0c6c0058d47163e2f7c88881fd024a2f8a040c6a106860014a76800102c6013418d801b0d5246e40478bde80e746e42018bde8053000c2178010802f00a400b804c803f1d7c33785b08023000400f801080670bb4962401f809a0c6c00380050002007ca599533041654e43c787e9091200cc69c881b24a900ce00383c7000200cc365807316fa0134a99831b000600144b192551a8e071c24e96af22ee054c00340338002001c0269533000a1dcc1e3831b00662df44b1944480e7000c12c401f8052013400f801785d6005a016c24318cd00a6039804c803f1e7c026831b000e001400f80c300d6548c399401f8e0a007c6868b6f18a600a4289802d1a2100a6014804d000a2b6c5b794ed01560c6c0b78540805300141c1401f8156013418d8007210e1e3c39d801f00d6008463083930361007e026831b210e1e3c3f48705000e00a403e80811a8e227ca22850f18ce31b400f8439029e1a4415690c4810300143a54029809a02ec06080ab01c20c6c01480810872053c371802d1a8e02bc90781870a1a041c23b402d829e17ec003850f0a6e45a485382c68053013418d80a3015e351c287861b00525904a6e919711a100a605d80c1009a0c6c0028a73210e1e2c39a80290ab22dfa014c04d000a103c01680290db21b843338148815f001437940a3809a0c6c843878f0e761e2c39a80ab000e00141c9843715e206cc65c80a31a8e13946a640a3809a143c30d82eb2449021e003800101450206070952880df07ec0c68c1080db41240d0806d09b901a603488c880bb000c04340478b7a185c1a4968d04d2060ca2982d305390036006800127ad003600690c500de1b22006c00d00020334000800d01020a740e281bb074e4bb41a4834f1aee04ec439400d808e1644040831b00ba00044518047207a1b241bb86930d1e1a04385894b053a00dc057858304ca091c006938d02421d0c26989c5031e0f14154819c815f011c0ad86c88103017402381510d9101be00a88c680bb0004451894d207a011e00a8088808b2964107804707961e3c3f48d3700ba355410780451a9200dc000826f06f643fc21c850f01d20e74b698ccf015d011601b8045000209bc87f81ef0a36124202ec20f008e0f2c3c7873b1a9e011402e8137170e062c09e822126c9017630d8137008b35540a58af68067000c2374011854e344c00880331a9631a47f981bd21a100ce0038003042e237423782f3017200441e381e510c100466898033002201146a8893515e604dc1af403380220114a9691bb0a1e00cc02e8d531a6610e497b849d1a8a13840698af280bb00cc00882110e123f943c787e9008a47445c181d31a6500ce00882110e123f943c7872d0fd20114a968d3d23f602ac0198d5323a22e0c09f8d3280670044022952d006604dc8ac8aee8067004410887091fca1e3c3968d3d07f647ea008ca551a2600cc0088d52806729540028af3006601740a18cba80bb00145798033032e2374001846f0722085c0028af3000e000c46e83c705e608b42b880bf01720442008c00711ba06f4689805d00221bc4035801f020232ec1c78b8280bb344c0de800711ba4344116801f020232ec5c1800515e608343848fe50f1e1cec3c587350d221474003800303660534055806f1a890116076937d0a3602ca019c20b0dfa1a8436a8fe50f1e1fa45c188571aa1009e1f48762802f005c06f401b8002001c0028643279a023c5d440178066000c5cc9177025a001c002800111da005c00d80450b96336401386b10c85006e0018007000205c42e58cd90d62028c87d816302463b6a00bc003000a2e640198fc322ee23b400085bd2cde005c0b885cb19b209c4358801b00ba109c170836880bb59bc0d7858305ba45344408274802f000c0028b99006645dc476812d000e01142e58cd90d62005c0f440458002055c001800517323f0c14e831b000e1e4c0fe80b101e607a41f987610912110c35e8c8b189625b463f403380062e648bb812d000e001400080331fd2013417e87bd06da05c40ab80450102104c02e8ed50ad22a9c865846680bb000c8bb805c8103296c02ec2b316a210d2022c5bd16c627c476c403388e20a74916800702e2169c15881e8804f000c8bb800517320d34476812d000243ec21a846108c6009c29381d8804f000c4458e1d000e000cabd85930b8e40dc3938809212a12e42b9401788c612ec2304007809a001c14e8285002e020402e4017804e005c0038e45000638540198f1701da571c95f8e94800f009c003805c804f009c5ee8bdb01b6013402e831b00060a741428e1501da151c73e828f02d9009e026831b02be001478b80d500ba48a401389350bb2) (q (ReplayFast.packedGroup 6 0x43ecaad803a80df003c011834c80d34974930403f84ce00fc037800f004604fc04c80970172024a011c023001d018604a848b00d100ee70681131e7900be17b81b3001d00a62d8866f2b2d009e75b8025801e00bc75e8061009a0094013845b0ef6553403c800d1d8603ec25a815e804f01fc0264025804a01fc042802507d211543bd803b021a05dc1628089037e05fc35284bf01dd00960428025062a1dec0a580af245a1214a11808d08aa0fa41f98439026e03cc0bc82c5232e186a012c3151d8200ec02e817309ea0094066804b010200a49168071004e01ca040c77b043e0202042c085010e0c543bd84b908c602360b38106810f0c4403f40859d821dec0ef4061801e00ec0308085002606fa042c16d07d2037a040c31500760094047888080c301840a540738bce535c64a802880c30c540ad402f801e3dec017877b00c2076c7bd83e900e6004c06f406189723b047bd85371f0d00be01d877b021a05ac0bb40098012343401790530026044201ac013073900be01b804c804704dc10a401f832a05b40a780870cf205fa00ec01f2b2d000600e85b5002600dc05e800f0842185c30a912d02ae04cc0a3800f006e3b040618079004a4ec401b897702ba00042458116803b16d400780750842039cb6b8109053a096c0514013805e185c00983e9006a0452009c013006a00bc2fb801d01da264ca1f923f0585004e017803500c2021438586d70bee004c01180e5020a590c2018dc5088e10d44bf852f247e3e8a030c061006a02040729643014e050c4c98035069e00d404281ad023102062fb801d023901862fb801d2c5604748aa40358bee0074017870b006a018409b80850dae04f404084cd1b8a09dc0a2403587d204ec2fb801d006a04ac0ea4035805e1c2c09d81370bee007403091390069018609b808d0a5d00d6017870b010a04ec09b86d70bee007401a81450ad610d41748370806b17dc00e802f0e1604dc010809f010a11a40308034813f25f4046c081088e1332030c137027a15aa01ac0370c0e399c7c88fab1f52185c7e5803507ce0184a278ed90f2e02b47b081b90e2619c41b24085805e1c2c36b85f7003a021409b83b3075e04a4096813905ca052407f85c106e902162fb801d011a0d5c042800e811b00bc2fb801d00261c2c07681410765021601785f7003a0bac042834b05d61c2c1d981c1075617dc08e81a7034a029c2a485be810b0bac017870b217100be2fb8619003a00bc065813700820944007404185d6023414e817503f900be2fb8619002a16d42d9801d013e00bc00780dd01b2598c02096d3064e02140b28171023604c40c440d98bee186400e809f005e03620bec0150169027e2fb8619003a17140dd800f007210840be829d0656027a0ddc5f70c32005414e832916ad032e974802f001d001e01580cb000d06d60fa8295213d06ce0d580508003000411d4045800201120d7c001045506a6000826a834f18f417c41a58c7a09b20cec63d04bd066600083d2832f00044e240f9800203e20c7c63d06a5063600082c882ff000413741798c7a0a9202cc00100b1051e0008146823718f408d417780020af20bac001052d05ce000863d04a505be000855682db000490c41338c7a04ca0b4c0010a7d059e00081e682cb00041dc41638c7a13ba0afc0010899056e00082a082af18f411441538c7a114a0a8c00102e5053e0008742829b00042ff414b80020e020a4c63d1b45024e0008092827f0004a69412d8c7a466a093c63d0be1021631e8084824b18f420641238c7a179208fc0010f59047631e8884822b00044034111800220c2084c63d0e41041e000868c820b18f43b241018c7a1e9a07fc63d0d3d03ce00086c281db18f40ba40e98002328a071c001250d038600081e080c7000403140df800225e206dc0012731035600090d6812b000404a40d380021fc2066c0012191030e00087fa818300043fa40bf8c7a1c7205dc63d03ed02e600084f6816718f481c40b18c7a376204cc001013102be31e895a814718f40eb40a180025a4a04ec63d0d29026e00095a0811f18f4366408780024e32040c63d110d01ce000921480df0004806406d8c7a0cda028c0010199013600082a680530004151401b8002086a00bc001144500460008a628017000452e40098002292a003c001146500160008a648007297c000c001042e000c19d82730003000402680070b7a00141a68017002206bc005834f0192000c18384dd022a0c8414e823701fe047c05d80c12cde1b9406785a929da0c6c170801b2bda17c43868b4b26da195403684ab0a1e00a41cf87a5001100a6026831b000a000476a85c3154e049c3548b0c8017005c0268005069e0d340088107000e530414e80cf000216f40d78003007a01442dc809d02c2120c33640078022001c09a8028800f005c00584dd053a00440d78005009a0d341a78007000201bc0438231056e210c0cc8321046e50cc16d406f802e50f4358939b0051002e14e8011035e0014026834d0016005c00380030002236418182ff21f601bc0fe823080df004400380010646120c118401182ee0132005c0070002002c00887f717d6300c06a8005005601345ee834f103602c4b488bfa8023004400b801b809a038c08e892e8023005c005800102c602ac0038b2d176a2fa424484370022) (ReplayFast.packedGroup 6 0x43c085400b801a002c00b87bd0399005e00580370af60652005c007051a005c14680370af6002a00bc00505fa001caa6800d0f7a05c404881911d69001e003801700060034b318467096228f200bc0070b32001400b805d25464ef4b6186f702aa011a00bc0072cc6003c00b8003001a118421886170c2a001418695e1069e336470681370f8217740d440178006001cb31800d08c2185414489dd19b20c32003c003002a24bc0034011832a002e006816d02fe169c31d83b48013000c00691f8800f005401b803b053a5784916816d2dda0652002c0370692001c06880050b4d001e1a4800e800b0d24002831d0bee231c00d82211d690016b468349002a056461480d1001d000e001800b05d6001c0018009026e008c008800b068a001400e80a507ca43ec00b81f10869005e0038009026e1d3a004c0110006002c0038345000a00340048017005200ac09b8449026a008421a839703e231e2015c00305d6002a014c017000a10ba00bc0030302001a008cbeb002e001e0039543000e0044005800300ae00bc238800d016e001c173923e802300ac27296a700ca0042005c00b069e000a005c029097e002c00280a9006600a40018005001a0a7401a8e4d2af60a3c0b881370cb603a48808240806b00cc14e8039000a003401a95c3051e51da01cc005001a05c4147888b04f643ea01ac00d006200cc002956d07ce1e643a88029000600743038039200a04dc01a403980060a740148005003a181c1478593026e171c01ac1930cb500ce5f58017802e000c004831b0026036c5fc80d70e12163c09b8150805300dc0058003000a0c6c00e81370052120c019402981b60014052842d085e553400e84b5097659a42c88362801706040014007800e00a40058003053a003407c959705d60a447d382608053000c14e831b003a120c069400b826e001e001800d000e4ba413a40078006015c0038e18800b002c01b861500060074014800502de015425885d28053000c17080370c2a007409e834d000a05bc493945300a9001600584bb0009002e01b80030b5200a442c8013083a037c01a813d005603041a68835225a355c245800a806b007401488590b66160c25a80b1000603240a98013006e00d40018349077e037c18d80c1069e04dc6bb80fb045e15ac0c392cb254e008201ac003005221641a483bf003a16cc2c186150c2e03740f781f500a6048c0f18291033500a6001801d005200140529643114a039405780ed069d00a600180c9003a00d405a80a4800b05f4001c029002600dc001957f01863b02001c039001e01e4117800d003a01fc18980090052004c01b807b029a037c01392cb0a7a1e3c3c28ec107c21e548058003123605a2001c21f0012004c01b90a5031e5184249808b0a6e00f4245800310420ec4002403d9ab2062c27840398052004c0078103001200dc06f8079045e4b2c3c585a901b6017c12a4033802600dc5f585f7118e087c011806b0e6609f4a91810128c204dc297841e803b00cc009801d18c100ce00e81e9006d00a6011800e803b003401c803d003a029c2f38cd917fa234c0098beb1d06222cabd827b21f64bf41ed83a101d1007601e8039001a05c417b875f003a004c85a8beb0cbe092c14e8283245a129483f85bf05da0d1401480d4803b00f401c8037001a007432f80da803b00f4006817115421c2c0198899033e00dc006801d01bd00ce01e800d02e21d7c01b80df15421c2c019844a807b0104006803f007a1e0c0b840418082003401f803d02e20a7430a8617030a02942da85b3013a125402195970cce0c0414c923f03de04dc4654041801a00fc01e8171053a07f42528303053a03ac0db8040807f00f42f3895519b24a6c23e81a104c21b7c1a7403d801e00e601b800d0046004c2f380390ef60054acb85b1007a568c33980de807b02d40114039801a008c00985e702e200dc3af803900ae060c14e817b1542283438580df089e00ce01980288073008c0098037001a0534ad140238072020c025809b01ed006e09b805c801b031c00d800d001e032405a801b001e033c1a7813700a2006c007800d01920d6a006c00d001e006c2f181ab031a0382006c023007a003c00690c6807b003c1758023801a00ec007801b001a00dc0118137007a0e2c76d80c91dba00fc11786a51dae01b40228d0c80db003c18d80ab07861e3c39d81b10042011622c83dc807f00341c5800f00360324055817f029e06640cb8edd1db61bf43528b5e807b003c00d8023026e00f430a861706921f040068221001e006c06480ab007616dcb768076807b04f4011403b8242011468b4023801e0d3c1a6802304c600f40d780bf0449008e007834f001a0b841a6945315de06ac1c58ed480375534007803b08e201bc17e8023007e10bc036836f0606003400d829d052a0aec27e814480375534007803b08e201bc17e8023007e10bc036836f001a0e2c706829d0606006c261954d08e20bf41b7829500a2038c05080b90932068c87f925680db11c4181954d043e00dc00680ab06ee0a740da857711322a84892861b0dea15740c39643029e36040cc403b80de003c01f821f085e008c18d800d069e00ec0d9829d05ce427c2fc81c915de01b427580c5212500ee0078023069e01bc17a803f2ada553410f842f001a03f430382bb1db2))) (q (ReplayFast.packedGroup 4 0x249c02d843d01d9001e002849b1c3200141a28003001a53a4577902501ea001c92b843d081e03b2003c0050936000c17182df056e24bc706814307150016002834f023d001600481370692001c1828005053a17e46de4009800e0014007801b00ce03441d983a903221c2c34989dd1d8226ec3338da6800f001c002800d0c0e0024005801b01a22ea40b588551b4e485c611802713a607ac1964009800e002408f400b800e003a004c00921720012004c007017a0022003c0050692001c008813721720ea400586930929002e385800700060d24b0a86e122b602ca003c005040e0ec41d940058006005c00385f7118e00140058011026e087c0aa831923160a7400c916b03060162008c34f242e08cc986400b800e0014001800d043e002c00e828d0022119c09a8221026e3f741454011803a002c25d8007051a00dc00880070b0e000c0068461043e00142fb843b003e3acc8d090290445007e1a78101024a45e200ec00b000e087c0028003001a077450592c500a6005c2fb848522f205848148201033a043c2334017800e077401b8003001a05b40ca8063067205fc0a78391026a119c3b0850f003d002e0038037000a003417e8309001618a400b816d032a018c19c846b0b4d005e10f8003001a17dc4638a0b0ca6014c2c2848508ce) (q (ReplayFast.packedGroup 3 0x14a43b091f9000600342308431000a00ec00780d100fa00b46294005800e0d3409e8004800f00141708007006e00141a2831b00060034004912d0016119c23091f90ec214a421890930352019407891ea8017002c2388009000a0d14a748007001a565c050400b80060fd41f9800b024e02fc3ab821e8017000c1fa83f3000a0d1400494e9006e126c9ca826300c613acb4686170eae121c0fa800b014e024a005c003001a118c05d85270a360122004c00300d2002400583f52cc6087c18c812703ea10f4b21400b800a0d14034800928a62bbc24d800d0c0e00c497482ef04ea3b547928ee7009e3c8a004c0050006) (ReplayFast.packedGroup 2 0x134001800d000a001c23080010012001400380010229002600591be80030024002800307d2000c002800d08c20004007800b80ea058a000c005000600dc009800d002a0fa405a8761231a018400093391095002600280c906b6000a003c00507d2000a002c12f000a0094001800d08ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41100 : (runProg 6 (evenMask 217) (s41100,get4 s41100 0) p41100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h48 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s41100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4737,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5283 u38 38) u84 84) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6696 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z189,Z4066,Z189,Z189⟩,⟨(R Z1100 u24 24),(R Z4924 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5405 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3124,(R (R Z7184 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z385 88),(R Z4254 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,(R (R Z5027 u38 38) u124 124),Z1371,Z1371⟩,⟨Z2339,(R (R Z5678 u38 38) u124 124),Z2339,Z2339⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4478 u38 38),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1505,(R Z5152 u36 36),Z1505,Z1505⟩,⟨(R u113 Z2569 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3594,(R Z7679 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4774 u36 36) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1854,(R Z5326 u86 86),Z1854,Z1854⟩,⟨(R u49 Z2921 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4942 u36 36) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),(R Z5511 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3177,(R (R Z7215 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R Z4294 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R (R Z5063 u36 36) u84 84),Z1397,Z1397⟩,⟨Z2382,(R (R Z5730 u96 96) u124 124),Z2382,Z2382⟩,⟨Z3372,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),(R Z4534 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1532,(R (R Z5194 u84 84) u86 86),Z1532,Z1532⟩,⟨(R u113 Z2634 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,(R Z7717 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3882,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z966 u84 84),(R Z4827 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1906,(R (R Z5350 u86 86) u124 124),Z1906,Z1906⟩,⟨(R Z2989 u42 42),(R (R Z6908 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z286,(R Z4154 u38 38),Z286,Z286⟩,⟨Z1273,Z4973,Z1273,Z1273⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5553 u38 38),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3224 u118 118),(R (R (R Z7233 u18 18) u82 82) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4350,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1413,(R Z5083 u86 86),Z1413,Z1413⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5767 u36 36),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3464,Z7423,Z3464,Z3464⟩⟩,⟨⟨(R u74 Z709 74),(R Z4580 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5225 u36 36) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2700,Z2700⟩,⟨Z3696,(R Z7831 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z149,(R Z4012 u36 36),Z149,Z149⟩,⟨Z1049,(R Z4873 u38 38),Z1049,Z1049⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R (R Z5373 u36 36) u38 38) u86 86),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3057 127),Z6979,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4209 u84 84) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u74 Z1317 74),(R Z5006 u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u48 Z2249 48),(R Z5614 u36 36),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3253 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4422,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z5127 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R Z5804 u38 38),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,Z7639,Z3542,Z3542⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4642 u124 124),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5262 u84 84) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2776 u38 38),Z6548,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3817,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R Z4742 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,(R Z5291 u84 84),Z1799,Z1799⟩,⟨Z2871,(R (R Z6751 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R Z193 u84 84),Z4074,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1142,(R (R Z4928 u38 38) u84 84),Z1142,Z1142⟩,⟨(R u48 Z2038 48),(R (R Z5410 u86 86) u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3138 63),(R (R Z7189 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4262 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,(R Z5034 u124 124),Z1381,Z1381⟩,⟨Z2344,Z5706,Z2344,Z2344⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7269 u18 18) u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4506 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,(R Z5157 u38 38),Z1509,Z1509⟩,⟨Z2594,(R (R Z6172 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3615,Z7684,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z4782 u84 84) u124 124),Z917,Z917⟩,⟨(R Z1867 u104 104),(R (R Z5330 u36 36) u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6824 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z4120,Z244,Z244⟩,⟨Z1235,(R Z4947 u86 86),Z1235,Z1235⟩,⟨Z2122,Z5531,Z2122,Z2122⟩,⟨Z3196,(R (R Z7219 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4308 u86 86) u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1401,(R Z5070 u84 84),Z1401,Z1401⟩,⟨(R u106 Z2392 106),(R Z5751 u96 96),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3392,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4546 u96 96) u124 124),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2647,(R (R Z6202 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3649,(R Z7728 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R (R Z4849 u36 36) u96 96),Z979,Z979⟩,⟨Z1913,(R (R Z5354 u38 38) u86 86),Z1913,Z1913⟩,⟨(R u106 Z3001 106),(R (R Z6913 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z295,Z4170,Z295,Z295⟩,⟨Z1283,Z4978,Z1283,Z1283⟩,⟨(R Z2210 u47 47),(R Z5564 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3228 u118 118),(R (R Z7237 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5091 u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2510 49),(R Z5778 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3506,(R Z7429 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u74 Z714 74),(R Z4590 u38 38),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1630 u24 24),(R (R Z5237 u36 36) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6288 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3706,(R (R Z7848 u108 108) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4028,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1069,(R Z4901 u124 124),Z1069,Z1069⟩,⟨Z1977,(R (R Z5379 u36 36) u86 86),Z1977,Z1977⟩,⟨(R Z3068 u124 124),(R Z7019 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4214 u36 36) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u74 Z1324 74),(R Z5011 u96 96),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2295,(R Z5630 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z585,(R Z4434 u38 38),Z585,Z585⟩,⟨Z1490,Z5135,Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z5810 u38 38),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3560,(R Z7645 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z745 79),Z4676,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1749 106),(R (R Z5267 u84 84) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2806,(R Z6596 u118 118),Z2806,Z2806⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4749 u124 124),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1810,(R Z5306 u84 84),Z1810,Z1810⟩,⟨(R Z2884 u24 24),(R (R Z6755 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4082 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z4934 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5417 u86 86) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3153 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4274 u36 36) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1388,Z5048,Z1388,Z1388⟩,⟨(R u48 Z2351 48),(R (R Z5712 u36 36) u96 96),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4514 u36 36) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,(R (R Z5163 u38 38) u124 124),Z1513,Z1513⟩,⟨(R u49 Z2609 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3619,Z7693,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R (R Z4789 u36 36) u86 86),Z940,Z940⟩,⟨Z1871,(R Z5335 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2956 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4134,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1259,(R Z4955 u96 96),Z1259,Z1259⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5541 u96 96),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3201,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4322,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1405,(R Z5074 u86 86),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5756 u36 36) u38 38),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3432,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4554 u36 36) u38 38),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1551 u86 86),(R (R Z5205 u84 84) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2671 u36 36),(R (R Z6210 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3680,(R (R Z7752 u104 104) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3986 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z4860 u36 36),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z1922,(R Z5362 u86 86),Z1922,Z1922⟩,⟨(R u106 Z3011 106),Z6920,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z299 u86 86),Z4186,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1288,Z4983,Z1288,Z1288⟩,⟨Z2230,(R Z5586 u124 124),Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4374,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R Z5104 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R (R Z5786 u36 36) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7439 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z721,(R Z4610 u38 38),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5247 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3724⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,⟨(R Z1074 u86 86),(R Z4910 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1983,(R (R Z5384 u38 38) u86 86),Z1983,Z1983⟩,⟨Z3086,(R (R Z7175 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z366,(R Z4230 u84 84),Z366,Z366⟩,⟨(R u74 Z1333 74),(R Z5016 u36 36),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R Z2317 u47 47),(R Z5655 u96 96),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3261 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4462 u124 124),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1496,(R (R Z5139 u38 38) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z5860 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3566,(R Z7655 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z749 79),Z4698,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1753 106),(R (R Z5272 u36 36) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2826 63),(R Z6624 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4758 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1815,(R (R Z5316 u86 86) u96 96),Z1815,Z1815⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z6759 u18 18) u82 82) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z4090,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R Z4938 u86 86),Z1181,Z1181⟩,⟨(R Z2107 u42 42),(R (R Z5464 u36 36) u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z7198 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4282 u86 86),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1393,(R Z5056 u124 124),Z1393,Z1393⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5717 u38 38) u96 96),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3351,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R Z4522 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,(R Z5190 u124 124),Z1517,Z1517⟩,⟨(R u113 Z2623 113),(R (R Z6189 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3635,(R Z7710 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3878,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z961,(R (R Z4797 u86 86) u124 124),Z961,Z961⟩,⟨Z1899,(R (R Z5341 u86 86) u96 96),Z1899,Z1899⟩,⟨Z2966,(R (R Z6904 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨Z275,Z4144,Z275,Z275⟩,⟨Z1264,(R Z4968 u96 96),Z1264,Z1264⟩,⟨(R u106 Z2179 106),(R Z5546 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3215,(R (R Z7229 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u74 Z499 74),(R Z4334 u38 38),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1409,(R (R Z5078 u36 36) u86 86),Z1409,Z1409⟩,⟨(R u48 Z2468 48),(R Z5762 u36 36),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3452,Z7340,Z3452,Z3452⟩⟩,⟨⟨(R u74 Z704 74),(R Z4566 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5213 u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2696 u84 84),(R (R Z6218 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3689,(R (R Z7826 u104 104) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,(R Z4867 u36 36),Z1025,Z1025⟩,⟨Z1959,(R (R Z5367 u86 86) u96 96),Z1959,Z1959⟩,⟨(R u63 Z3025 63),Z6973,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4200 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,(R Z5000 u124 124),Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R (R Z5606 u96 96) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4402,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z5113 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z5791 u38 38),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3533,(R Z7480 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z729 15),(R Z4620 u38 38),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2766,Z6518,Z2766,Z2766⟩,Z3739⟩⟩,⟨⟨⟨Z180,(R Z4058 u86 86),Z180,Z180⟩,⟨Z1086,(R Z4919 u124 124),Z1086,Z1086⟩,⟨(R Z2003 u47 47),(R (R Z5389 u38 38) u86 86),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3094,(R (R Z7179 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4246 u84 84) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1364,(R Z5021 u38 38),Z1364,Z1364⟩,⟨Z2326,(R Z5664 u36 36),Z2326,Z2326⟩,⟨(R u63 Z3266 63),(R (R Z7261 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4470 u96 96),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1501,(R Z5147 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R (R Z5961 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,(R Z7670 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R (R Z5277 u38 38) u84 84),Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z6668 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z4738,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,(R (R Z5284 u38 38) u84 84),Z1796,Z1796⟩,⟨(R u127 Z2852 127),(R (R Z6714 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4068,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4925 u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z5406 u86 86) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3125 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z390,(R Z4256 u86 86),Z390,Z390⟩,⟨Z1375,(R Z5028 u38 38),Z1375,Z1375⟩,⟨Z2341,(R Z5679 u38 38),Z2341,Z2341⟩,⟨(R u63 Z3271 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z608,Z4482,Z608,Z608⟩,⟨Z1506,(R Z5154 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2570 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3595,(R (R Z7680 u108 108) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4775 u38 38) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1860,(R Z5327 u86 86),Z1860,Z1860⟩,⟨(R u49 Z2932 49),Z6767,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4112,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4943 u38 38) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2115 106),(R Z5519 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3186,(R (R Z7216 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z450 65),(R Z4302 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5064 u38 38) u84 84),Z1398,Z1398⟩,⟨Z2383,(R (R Z5741 u96 96) u124 124),Z2383,Z2383⟩,⟨Z3375,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z669,(R Z4536 u96 96),Z669,Z669⟩,⟨Z1533,(R (R Z5195 u84 84) u86 86),Z1533,Z1533⟩,⟨(R u113 Z2635 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,(R Z7723 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R Z967 u84 84),(R Z4828 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1907,(R Z5351 u86 86),Z1907,Z1907⟩,⟨(R Z2990 u42 42),(R (R Z6909 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z288,Z4158,Z288,Z288⟩,⟨Z1274,Z4974,Z1274,Z1274⟩,⟨Z2189,(R Z5554 u38 38),Z2189,Z2189⟩,⟨(R Z3225 u118 118),(R (R Z7234 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4358,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1414,(R Z5085 u86 86),Z1414,Z1414⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z5774 u36 36),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3465,Z7424,Z3465,Z3465⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4582 u36 36) u124 124),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1627 u24 24),(R (R Z5226 u38 38) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3697,(R (R Z7832 u104 104) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z155,(R Z4014 u38 38),Z155,Z155⟩,⟨Z1063,(R (R Z4874 u38 38) u124 124),Z1063,Z1063⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5374 u36 36) u86 86),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3061 127),(R Z6980 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4210 u84 84) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,(R Z5007 u96 96),Z1318,Z1318⟩,⟨Z2252,(R (R Z5615 u36 36) u124 124),Z2252,Z2252⟩,⟨(R u127 Z3254 127),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z565,(R Z4426 u96 96),Z565,Z565⟩,⟨Z1481,(R Z5128 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2533 113),(R (R Z5805 u38 38) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3543,Z7640,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z742 79),(R Z4644 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5263 u84 84) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2777 u38 38),(R Z6552 u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z4743,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1800,(R (R Z5301 u84 84) u124 124),Z1800,Z1800⟩,⟨(R Z2881 u24 24),(R (R Z6752 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z194,Z4076,Z194,Z194⟩,⟨(R Z1153 u24 24),(R Z4929 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 Z2039 48),(R Z5411 u86 86),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z3140 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4266 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,Z5035,Z1382,Z1382⟩,⟨Z2345,(R Z5707 u124 124),Z2345,Z2345⟩,⟨(R u127 Z3292 127),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4508 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R Z5159 u38 38),Z1510,Z1510⟩,⟨(R u49 Z2596 49),(R (R Z6173 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3616,(R Z7685 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z4785 u86 86),Z922,Z922⟩,⟨(R Z1868 u108 108),(R (R Z5331 u38 38) u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2952 113),Z6835,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,(R Z4122 u84 84),Z247,Z247⟩,⟨Z1236,(R Z4949 u86 86),Z1236,Z1236⟩,⟨Z2135,(R (R Z5532 u36 36) u96 96),Z2135,Z2135⟩,⟨Z3197,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R Z4310 u86 86),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1402,(R (R Z5071 u84 84) u124 124),Z1402,Z1402⟩,⟨(R u106 Z2393 106),(R (R Z5752 u96 96) u124 124),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3395,(R (R Z7289 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4548 u96 96) u124 124),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5199 u38 38) u84 84) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2665,(R (R Z6204 u18 18) u82 82),Z2665,Z2665⟩,⟨Z3661,Z7729,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R (R Z4850 u38 38) u96 96),Z980,Z980⟩,⟨Z1918,(R Z5355 u86 86),Z1918,Z1918⟩,⟨(R u106 Z3008 106),(R (R Z6914 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z296 u86 86),Z4172,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1285,(R Z4980 u96 96),Z1285,Z1285⟩,⟨(R Z2212 u47 47),(R Z5575 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3229 u118 118),(R (R Z7238 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4368,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5092 u36 36),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u49 Z2514 49),(R Z5780 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3508,Z7431,Z3508,Z3508⟩⟩,⟨⟨(R u74 Z715 74),(R Z4592 u38 38),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1631 u24 24),(R (R Z5238 u38 38) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,(R Z7852 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4042 u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1070 u86 86),(R Z4903 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,(R (R (R Z5380 u36 36) u86 86) u124 124),Z1978,Z1978⟩,⟨Z3082,(R (R Z7020 u104 104) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4216 u36 36) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u74 Z1326 74),(R (R Z5012 u36 36) u38 38),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2300,Z5640,Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4438,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1492,(R Z5136 u124 124),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R (R Z5814 u38 38) u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3561,Z7648,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z746 79),(R Z4686 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1750,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1750,Z1750⟩,⟨(R u63 Z2811 63),Z6600,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4750,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1812,(R (R Z5310 u84 84) u124 124),Z1812,Z1812⟩,⟨(R Z2885 u24 24),(R (R Z6756 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4084 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R (R Z4935 u84 84) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z5419,Z2083,Z2083⟩,⟨(R u127 Z3154 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4276 u36 36) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z5049 u124 124),Z1389,Z1389⟩,⟨(R u48 Z2352 48),(R (R Z5714 u36 36) u96 96),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4516 u36 36) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,(R Z5164 u38 38),Z1514,Z1514⟩,⟨(R u49 Z2610 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,(R Z7700 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R Z4790 u38 38) u86 86),Z941,Z941⟩,⟨Z1885,(R Z5337 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2958 113),(R Z6868 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4138,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1260,(R Z4957 u38 38),Z1260,Z1260⟩,⟨(R u106 Z2170 106),(R (R Z5542 u36 36) u38 38),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3209,(R (R Z7226 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u74 Z496 74),(R Z4326 u96 96),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1406,(R Z5075 u86 86),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5758 u36 36) u38 38),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3433,Z7295,Z3433,Z3433⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4556 u36 36) u38 38),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5206 u84 84) u86 86) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2679,(R (R Z6212 u18 18) u82 82),Z2679,Z2679⟩,⟨Z3684,(R Z7753 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),(R Z4863 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1923,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1923,Z1923⟩,⟨(R Z3013 u124 124),Z6934,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨Z1289,(R Z4989 u124 124),Z1289,Z1289⟩,⟨Z2235,(R (R Z5598 u36 36) u96 96),Z2235,Z2235⟩,⟨(R u63 Z3241 63),(R (R Z7242 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4378 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,(R Z5105 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z5787 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3527,(R Z7442 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z726 15),(R Z4612 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5248 u36 36) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6462,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3729⟩⟩,⟨⟨⟨Z174,Z4052,Z174,Z174⟩,⟨Z1075,(R Z4911 u36 36),Z1075,Z1075⟩,⟨Z1984,(R (R Z5385 u38 38) u86 86),Z1984,Z1984⟩,⟨Z3087,(R (R Z7176 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),(R Z4232 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1336 u82 82),(R Z5018 u36 36),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2318 u47 47),(R Z5660 u96 96),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3263 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z590,(R Z4464 u124 124),Z590,Z590⟩,⟨Z1497,(R Z5140 u96 96),Z1497,Z1497⟩,⟨Z2541,(R Z5862 u124 124),Z2541,Z2541⟩,⟨Z3568,(R Z7665 u118 118),Z3568,Z3568⟩⟩,⟨⟨(R u79 Z750 79),(R Z4704 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1755 106),(R (R Z5274 u36 36) u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 Z2834 127),Z6628,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4759 u38 38),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1817,(R (R Z5317 u36 36) u86 86),Z1817,Z1817⟩,⟨Z2912,(R (R Z6760 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R Z4939 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),(R Z5472 u36 36),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7199 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4284 u86 86),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1394,(R (R Z5057 u84 84) u86 86),Z1394,Z1394⟩,⟨(R u106 Z2379 106),(R (R Z5722 u38 38) u96 96),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3352,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R Z4524 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,Z5191,Z1518,Z1518⟩,⟨(R u113 Z2624 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3637,(R (R Z7713 u104 104) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z963,(R Z4798 u86 86),Z963,Z963⟩,⟨Z1900,(R (R Z5342 u36 36) u86 86),Z1900,Z1900⟩,⟨Z2978,(R (R Z6905 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z277,(R Z4146 u96 96),Z277,Z277⟩,⟨Z1265,(R Z4969 u36 36),Z1265,Z1265⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5548 u36 36),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3216,(R (R Z7230 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R Z4336 u38 38),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1410,(R (R Z5079 u38 38) u86 86),Z1410,Z1410⟩,⟨(R u48 Z2469 48),(R Z5763 u36 36),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3456,(R Z7341 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4568 u36 36),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6220 u18 18) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3690,(R (R Z7828 u104 104) u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1032,(R Z4868 u38 38),Z1032,Z1032⟩,⟨Z1968,(R (R Z5370 u86 86) u96 96),Z1968,Z1968⟩,⟨(R u63 Z3030 63),Z6974,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4202 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1311 u10 10),(R (R Z5002 u36 36) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2240 u108 108),(R Z5607 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4414 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5114,Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z5793 u38 38),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R Z7583 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),Z4626,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,(R Z6526 u118 118),Z2768,Z2768⟩,Z3741⟩⟩,⟨⟨⟨Z182,(R Z4060 u86 86),Z182,Z182⟩,⟨Z1096,Z4920,Z1096,Z1096⟩,⟨Z2015,(R Z5394 u86 86),Z2015,Z2015⟩,⟨Z3095,(R (R Z7180 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4248 u84 84) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,(R Z5023 u38 38),Z1366,Z1366⟩,⟨Z2329,(R (R Z5670 u36 36) u124 124),Z2329,Z2329⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7262 u18 18) u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z599,(R Z4472 u96 96),Z599,Z599⟩,⟨Z1502,(R (R Z5148 u36 36) u38 38),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R (R Z5962 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,(R (R Z7671 u104 104) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z754 79),(R Z4732 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,(R (R Z5279 u38 38) u84 84),Z1782,Z1782⟩,⟨(R u127 Z2846 127),Z6672,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z4740 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1797,(R Z5289 u84 84),Z1797,Z1797⟩,⟨Z2855,(R (R Z6748 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R Z191 u84 84),Z4070,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1129,(R (R Z4926 u84 84) u96 96),Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z5407 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3127 63),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4258 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1376,Z5030,Z1376,Z1376⟩,⟨Z2342,(R Z5700 u124 124),Z2342,Z2342⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4494,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,(R (R Z5155 u36 36) u124 124),Z1507,Z1507⟩,⟨(R u113 Z2575 113),Z6054,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,Z7682,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4776 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5328 u86 86),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4114 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4944 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2116 106),(R Z5521 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3194,(R (R Z7217 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R Z4304 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z5065 u84 84),Z1399,Z1399⟩,⟨Z2384,(R (R Z5745 u96 96) u124 124),Z2384,Z2384⟩,⟨Z3378,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z671,(R Z4542 u96 96),Z671,Z671⟩,⟨Z1536,(R (R Z5196 u84 84) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2636 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,(R Z7724 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R Z4836 u124 124),Z969,Z969⟩,⟨Z1911,(R (R Z5352 u86 86) u96 96),Z1911,Z1911⟩,⟨(R u106 Z2997 106),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z291,Z4160,Z291,Z291⟩,⟨Z1280,Z4976,Z1280,Z1280⟩,⟨Z2191,(R (R Z5557 u38 38) u124 124),Z2191,Z2191⟩,⟨Z3226,(R (R Z7235 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4362 u124 124),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1423,(R (R Z5086 u86 86) u124 124),Z1423,Z1423⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z5776 u36 36),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3498,Z7426,Z3498,Z3498⟩⟩,⟨⟨Z711,(R (R Z4584 u36 36) u124 124),Z711,Z711⟩,⟨(R Z1628 u24 24),(R (R Z5233 u84 84) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2705 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3701,(R Z7836 u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,(R Z4016 u38 38),Z158,Z158⟩,⟨Z1064,(R Z4875 u38 38),Z1064,Z1064⟩,⟨(R Z1975 u118 118),(R (R Z5376 u36 36) u86 86),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z3062 127),(R Z6985 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4211 u84 84) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u74 Z1320 74),(R Z5009 u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u48 Z2261 48),(R Z5616 u36 36),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3255 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z573,(R Z4428 u96 96),Z573,Z573⟩,⟨Z1482,(R Z5129 u38 38),Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R Z5806 u38 38),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R Z7641 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5265 u84 84) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6556,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4745,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1808,(R Z5304 u84 84),Z1808,Z1808⟩,⟨(R Z2882 u24 24),(R (R Z6753 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4078 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R Z4931 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2040,(R (R Z5415 u86 86) u124 124),Z2040,Z2040⟩,⟨(R u127 Z3151 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,(R (R Z4270 u86 86) u96 96),Z406,Z406⟩,⟨Z1383,Z5044,Z1383,Z1383⟩,⟨Z2347,(R (R (R Z5708 u36 36) u38 38) u96 96),Z2347,Z2347⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7271 u18 18) u82 82),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z631 15),Z4510,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1511,(R Z5160 u38 38),Z1511,Z1511⟩,⟨(R u49 Z2597 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,Z7686,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R Z4786 u86 86),Z923,Z923⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5332 u86 86),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2953 113),(R Z6837 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,(R Z4126 u86 86),Z261,Z261⟩,⟨Z1245,(R (R Z4950 u86 86) u124 124),Z1245,Z1245⟩,⟨(R u106 Z2167 106),(R (R Z5533 u38 38) u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3199,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u74 Z491 74),(R Z4312 u86 86),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1403,(R Z5072 u84 84),Z1403,Z1403⟩,⟨Z2394,(R (R Z5753 u36 36) u38 38),Z2394,Z2394⟩,⟨Z3397,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R Z694 u10 10),(R Z4550 u96 96),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1549 u96 96),(R (R Z5200 u84 84) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2668 u36 36),(R (R (R Z6206 u18 18) u82 82) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3663,(R Z7730 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z4857 u96 96) u124 124),Z990,Z990⟩,⟨Z1919,(R Z5360 u86 86),Z1919,Z1919⟩,⟨Z3009,(R (R (R Z6915 u18 18) u82 82) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z297 u86 86),Z4178,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1286,(R Z4981 u36 36),Z1286,Z1286⟩,⟨(R Z2214 u47 47),(R Z5579 u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3233 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4370,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5093 u38 38),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2515 49),(R (R Z5781 u36 36) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3510,(R Z7432 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u74 Z716 74),(R Z4598 u38 38),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1659,(R Z5244 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z6301,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4044 u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1071 u86 86),(R Z4904 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1980,(R (R Z5381 u36 36) u86 86),Z1980,Z1980⟩,⟨Z3083,(R Z7028 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z353,(R (R Z4218 u38 38) u84 84),Z353,Z353⟩,⟨Z1327,(R Z5013 u36 36),Z1327,Z1327⟩,⟨Z2301,(R (R Z5653 u36 36) u96 96),Z2301,Z2301⟩,⟨(R u127 Z3259 127),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z587 u10 10),Z4446,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1494,Z5137,Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R (R Z5816 u38 38) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3563,Z7649,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z747 79),(R Z4688 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1751,(R (R Z5269 u36 36) u84 84),Z1751,Z1751⟩,⟨(R u63 Z2814 63),(R Z6604 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R Z4752 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1813,(R Z5311 u84 84),Z1813,Z1813⟩,⟨(R u88 Z2892 88),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4086 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R Z4936 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R Z5429 u124 124),Z2095,Z2095⟩,⟨(R u127 Z3162 127),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4278 u38 38) u86 86),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1390,(R Z5054 u124 124),Z1390,Z1390⟩,⟨Z2358,(R (R (R Z5715 u36 36) u96 96) u124 124),Z2358,Z2358⟩,⟨Z3324,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4518 u38 38) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,(R Z5170 u124 124),Z1515,Z1515⟩,⟨(R u113 Z2621 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3632,(R Z7703 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z4791 u86 86),Z943,Z943⟩,⟨(R Z1894 u38 38),(R (R Z5338 u86 86) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2961,(R (R Z6901 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z272 u38 38),Z4140,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1261,(R Z4964 u124 124),Z1261,Z1261⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5543 u36 36),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3210,(R (R Z7227 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u74 Z497 74),(R Z4328 u96 96),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1407,(R Z5076 u86 86),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5759 u36 36) u38 38) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,Z7335,Z3434,Z3434⟩⟩,⟨⟨(R u74 Z702 74),(R Z4558 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5207 u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2685,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2685,Z2685⟩,⟨Z3686,(R (R Z7823 u104 104) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4865 u36 36),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1955,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1955,Z1955⟩,⟨Z3018,(R Z6939 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4190 u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,(R Z4991 u96 96),Z1292,Z1292⟩,⟨(R Z2236 u108 108),(R (R Z5599 u38 38) u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4384 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1455,(R Z5106 u38 38),Z1455,Z1455⟩,⟨(R u113 Z2526 113),(R (R Z5788 u36 36) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3528,(R Z7471 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4614 u38 38) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5249 u38 38) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6476 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩⟩,⟨⟨⟨Z176,(R Z4054 u84 84),Z176,Z176⟩,⟨Z1084,(R Z4912 u38 38),Z1084,Z1084⟩,⟨(R Z2001 u47 47),(R (R Z5387 u38 38) u86 86),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3091,(R (R Z7177 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z375,(R Z4234 u84 84),Z375,Z375⟩,⟨Z1341,(R (R Z5019 u36 36) u124 124),Z1341,Z1341⟩,⟨(R Z2319 u47 47),(R (R Z5661 u96 96) u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3264,(R (R Z7259 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z591 u10 10),Z4466,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1499,(R Z5145 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z5872 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,(R (R Z7668 u104 104) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),Z4706,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1756 106),(R (R (R Z5275 u36 36) u84 84) u124 124),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u127 Z2837 127),(R (R Z6636 u104 104) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4768 u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1847,(R (R Z5318 u38 38) u86 86),Z1847,Z1847⟩,⟨(R u49 Z2914 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4098,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4940 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2110 106),Z5509,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3166 127),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4290 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z5061 u84 84),Z1395,Z1395⟩,⟨(R u106 Z2380 106),(R (R (R Z5723 u38 38) u96 96) u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3357,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),(R Z4530 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5192 u124 124),Z1519,Z1519⟩,⟨(R u113 Z2632 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,(R Z7714 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3880,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z964 u84 84),(R Z4816 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1901,(R (R Z5343 u38 38) u86 86),Z1901,Z1901⟩,⟨(R Z2986 u42 42),(R (R Z6906 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z282,(R Z4148 u96 96),Z282,Z282⟩,⟨Z1267,(R Z4970 u38 38),Z1267,Z1267⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z5549 u36 36) u124 124),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3219,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4338,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1411,(R Z5080 u86 86),Z1411,Z1411⟩,⟨(R u48 Z2471 48),(R Z5765 u36 36),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3458,(R Z7348 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z706,(R Z4572 u36 36),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5223 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6222 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3691,(R Z7829 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z139,(R Z4008 u96 96),Z139,Z139⟩,⟨Z1046,(R Z4870 u38 38),Z1046,Z1046⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z5371 u86 86) u96 96) u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3037 63),(R Z6975 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4204 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1314 u10 10) u18 18),(R (R Z5003 u38 38) u96 96),(R (R Z1314 u10 10) u18 18),(R (R Z1314 u10 10) u18 18)⟩,⟨Z2241,(R (R Z5608 u36 36) u38 38),Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4416 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R Z5118 u38 38),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R (R Z5794 u38 38) u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3538,(R Z7623 u108 108),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z732 15),Z4628,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),Z6530,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3745⟩⟩,⟨⟨⟨Z185,Z4062,Z185,Z185⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z4921 u84 84) u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2016,(R (R Z5395 u86 86) u124 124),Z2016,Z2016⟩,⟨Z3096,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R Z379 u24 24),(R Z4250 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1369,(R Z5024 u38 38),Z1369,Z1369⟩,⟨Z2330,(R Z5671 u36 36),Z2330,Z2330⟩,⟨(R u63 Z3268 63),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4474 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1503,(R Z5149 u36 36),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z5964 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R Z7672 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z755 79),(R Z4734 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R (R Z5280 u38 38) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R (R Z6684 u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4741 u36 36),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1798,(R (R Z5290 u84 84) u124 124),Z1798,Z1798⟩,⟨Z2859,(R (R Z6749 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R Z192 u84 84),Z4072,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1141,(R (R Z4927 u36 36) u84 84),Z1141,Z1141⟩,⟨Z2029,(R Z5409 u86 86),Z2029,Z2029⟩,⟨(R u63 Z3128 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4260 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1377,Z5033,Z1377,Z1377⟩,⟨Z2343,Z5701,Z2343,Z2343⟩,⟨(R u63 Z3273 63),(R (R Z7268 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨Z1508,(R Z5156 u36 36),Z1508,Z1508⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6170 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3614,(R Z7683 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5329 u86 86) u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2943 113),(R Z6822 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4116 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4946 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2121,(R Z5530 u124 124),Z2121,Z2121⟩,⟨Z3195,(R (R Z7218 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4306 u86 86) u124 124),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1400,(R Z5068 u84 84),Z1400,Z1400⟩,⟨(R u106 Z2391 106),(R (R Z5750 u96 96) u124 124),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3380,(R (R Z7287 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨Z686,(R Z4544 u96 96),Z686,Z686⟩,⟨Z1545,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1545,Z1545⟩,⟨Z2645,(R (R Z6200 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3647,(R Z7726 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z978,(R Z4839 u36 36),Z978,Z978⟩,⟨Z1912,(R (R Z5353 u36 36) u86 86),Z1912,Z1912⟩,⟨Z2998,(R (R (R Z6912 u18 18) u82 82) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z294 u86 86),Z4168,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1282,(R Z4977 u124 124),Z1282,Z1282⟩,⟨Z2193,(R Z5558 u38 38),Z2193,Z2193⟩,⟨(R Z3227 u118 118),(R (R (R Z7236 u18 18) u82 82) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4364 u124 124),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5087 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z5777 u36 36) u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,(R Z7427 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z712,(R Z4586 u36 36),Z712,Z712⟩,⟨Z1629,(R (R Z5236 u84 84) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3703,(R (R Z7846 u108 108) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4026,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1065,(R Z4892 u124 124),Z1065,Z1065⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5377 u36 36) u86 86),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3063 127),Z6988,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4212 u84 84) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1321,(R (R Z5010 u96 96) u124 124),Z1321,Z1321⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5623 u38 38) u124 124),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3256 127),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z574,(R Z4430 u36 36),Z574,Z574⟩,⟨Z1483,Z5130,Z1483,Z1483⟩,⟨(R u113 Z2535 113),(R (R Z5809 u38 38) u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3559,Z7642,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z744 79),Z4648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5266 u84 84) u96 96) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2779 u38 38),(R Z6584 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4748,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R (R Z5305 u84 84) u124 124),Z1809,Z1809⟩,⟨(R Z2883 u24 24),(R (R Z6754 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4080 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),(R Z4932 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2050 48),(R Z5416 u86 86),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3152 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4272 u86 86) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1387,Z5046,Z1387,Z1387⟩,⟨Z2348,(R (R Z5709 u36 36) u96 96),Z2348,Z2348⟩,⟨Z3317,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),Z4512,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R Z5162 u38 38),Z1512,Z1512⟩,⟨(R u49 Z2598 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,(R Z7687 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z935,(R (R Z4788 u86 86) u96 96),Z935,Z935⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5334 u86 86),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2955 113),(R Z6865 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4130,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1257,(R Z4951 u86 86),Z1257,Z1257⟩,⟨(R u106 Z2168 106),(R (R Z5540 u96 96) u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3200,(R (R Z7223 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4314,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1404,(R Z5073 u86 86),Z1404,Z1404⟩,⟨(R Z2398 u112 112),(R (R Z5755 u36 36) u38 38),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3399,(R (R Z7291 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z695,(R Z4552 u96 96),Z695,Z695⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5202 u84 84) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2670 u36 36),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3665,Z7731,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3982 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4859 u36 36) u38 38),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1920,(R (R Z5361 u86 86) u124 124),Z1920,Z1920⟩,⟨(R u106 Z3010 106),(R (R Z6916 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4184 u124 124),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1287,(R Z4982 u38 38),Z1287,Z1287⟩,⟨Z2229,(R Z5584 u124 124),Z2229,Z2229⟩,⟨(R u63 Z3234 63),(R (R Z7240 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4372,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),Z5103,(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2518 49),(R Z5782 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3512,(R Z7437 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z717,(R Z4600 u38 38),Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5245 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6302,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4046,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1072 u86 86),(R Z4905 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1981,(R (R Z5382 u38 38) u86 86),Z1981,Z1981⟩,⟨Z3085,(R (R Z7173 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z357,(R Z4222 u84 84),Z357,Z357⟩,⟨(R u74 Z1330 74),(R Z5015 u36 36),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2316 u47 47),(R (R Z5654 u38 38) u96 96),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3260 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4450,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1495,(R (R Z5138 u36 36) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2539 113),(R Z5826 u124 124),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3564,(R Z7650 u118 118),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1752 106),(R (R Z5271 u36 36) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2815 63),(R Z6612 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4757 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,(R (R Z5312 u84 84) u124 124),Z1814,Z1814⟩,⟨(R u88 Z2903 88),(R (R Z6758 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4088 u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),(R Z4937 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,(R (R Z5454 u36 36) u96 96),Z2102,Z2102⟩,⟨(R u127 Z3163 127),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4280 u38 38) u86 86),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1392,Z5055,Z1392,Z1392⟩,⟨(R u48 Z2364 48),(R (R Z5716 u36 36) u96 96),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4520 u38 38) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5181 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2622 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3633,(R Z7707 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R Z4796 u86 86),Z960,Z960⟩,⟨(R Z1896 u38 38),(R Z5339 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2965,(R (R Z6902 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z273 u38 38),Z4142,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1262,Z4966,Z1262,Z1262⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5545 u36 36),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3213,(R (R Z7228 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z4330 u36 36),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1408,(R (R Z5077 u86 86) u96 96),Z1408,Z1408⟩,⟨(R u48 Z2465 48),(R (R Z5760 u36 36) u38 38),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3437,(R Z7338 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z703 74),(R Z4560 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5212 u36 36) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R (R Z6216 u18 18) u82 82) u108 108),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3688,(R (R Z7824 u104 104) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R (R Z4866 u36 36) u124 124),Z1023,Z1023⟩,⟨Z1957,(R (R Z5365 u86 86) u96 96),Z1957,Z1957⟩,⟨(R u63 Z3024 63),Z6971,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4194 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,(R Z4993 u38 38),Z1295,Z1295⟩,⟨(R Z2237 u108 108),(R Z5600 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4400,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1465,Z5110,Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R Z5790 u38 38),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3531,(R (R Z7472 u104 104) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4616 u38 38) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5256 u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2750 u118 118),Z6492,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3735⟩⟩,⟨⟨⟨Z178,(R Z4056 u84 84),Z178,Z178⟩,⟨Z1085,Z4915,Z1085,Z1085⟩,⟨(R Z2002 u47 47),(R (R (R Z5388 u38 38) u86 86) u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3093,(R (R Z7178 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z376 u24 24),(R Z4242 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1343,(R Z5020 u36 36),Z1343,Z1343⟩,⟨(R Z2321 u47 47),(R Z5662 u96 96),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3265 63),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u74 Z593 74),Z4468,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1500,(R (R Z5146 u96 96) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R (R Z5886 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3574,(R Z7669 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1761,(R (R Z5276 u36 36) u84 84),Z1761,Z1761⟩,⟨(R u127 Z2840 127),(R Z6656 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4773 u84 84) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1848,(R (R Z5325 u86 86) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2920 49),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4100,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4941 u86 86) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2112 106),(R Z5510 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3175,(R (R Z7201 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R Z4292 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z5062 u84 84) u96 96),Z1396,Z1396⟩,⟨(R u106 Z2381 106),(R (R Z5724 u38 38) u96 96),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3359,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),(R Z4532 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,(R (R Z5193 u84 84) u86 86),Z1520,Z1520⟩,⟨(R u113 Z2633 113),(R (R Z6193 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R (R Z7716 u104 104) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z965 u84 84),(R Z4824 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1905,(R Z5349 u86 86),Z1905,Z1905⟩,⟨Z2987,(R (R Z6907 u18 18) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z284,(R Z4152 u36 36),Z284,Z284⟩,⟨Z1268,Z4971,Z1268,Z1268⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5550 u36 36),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3222,(R (R Z7232 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u74 Z502 74),Z4348,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1412,(R Z5082 u86 86),Z1412,Z1412⟩,⟨(R u48 Z2472 48),(R (R Z5766 u36 36) u124 124),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3460,(R Z7351 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u74 Z708 74),(R Z4578 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5224 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6224 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3694,(R (R Z7830 u104 104) u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u36 36),Z141,Z141⟩,⟨Z1048,(R Z4871 u38 38),Z1048,Z1048⟩,⟨(R Z1972 u104 104),(R (R Z5372 u86 86) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6977 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4206 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1315,(R Z5004 u96 96),Z1315,Z1315⟩,⟨(R u48 Z2248 48),(R Z5609 u36 36),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3252 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4420,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R Z5125 u124 124),Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R Z5802 u38 38),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3540,(R Z7638 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),Z4630,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R (R Z5260 u84 84) u96 96),Z1712,Z1712⟩,⟨Z2775,Z6540,Z2775,Z2775⟩,Z3756⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4064,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4923 u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5396 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3097,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z382 88),(R Z4252 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R Z5026 u38 38),Z1370,Z1370⟩,⟨Z2338,(R Z5677 u38 38),Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4476 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1504,(R Z5151 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z6012 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R Z7678 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z757 79),(R Z4735 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R (R Z5282 u38 38) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6688 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41100 ok41100)
