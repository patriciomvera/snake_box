import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s16819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122605479559188) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 909824988512075826) (lf 1466419) (lf 1466419)) (lf 13577380161132323242088) (lf 136349106503696)) (node (node (lf 13758603403) (lf 122609103372362) (lf 13758603403) (lf 13758603403)) (node (lf 68723839311901) (lf 990902976481296458) (lf 68723839311901) (lf 68723839311901)) (lf 2023663) (lf 1134992876326191132)) (node (node (lf 13745439023113) (lf 74773770567688) (lf 13745439023113) (lf 13745439023113)) (lf 184725470445646) (lf 3244331) (lf 927841584031383596)) (node (node (lf 6509830173) (lf 801732000922091558) (lf 6509830173) (lf 6509830173)) (lf 16980353229) (lf 3514795) (lf 15034056800))) (node (node (node (lf 4630585349) (lf 1004423675128807474) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855638) (lf 101162854875192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7986667575) (lf 10200875032)) (node (node (lf 13892706439) (lf 14966227048) (lf 13892706439) (lf 13892706439)) (lf 17248559289) (lf 17249050873) (lf 131951865233436)) (node (node (lf 6789122479188201341064) (lf 6567806583544469602324) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1761367) (lf 3359035) (lf 16912449580)) (node (node (lf 8265006124671490523280) (lf 91267250290726) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12987084341976450695200) (lf 3285391) (lf 131956428636256))) (node (node (node (lf 13356032135) (lf 122609103093820) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136297) (lf 6979878972) (lf 66524279136297) (lf 66524279136297)) (lf 8255266875) (lf 7084369463003828371480)) (node (node (lf 10403094675) (lf 6789149491433807593480) (lf 10403094675) (lf 10403094675)) (lf 118211393151111) (lf 3293443) (lf 117653515894824)) (node (node (lf 33537319477269) (lf 8117396136133673811988) (lf 33537319477269) (lf 33537319477269)) (lf 104576584825608357357961242) (lf 3227973) (lf 9298023804341949300790)) (node (node (lf 57728185999369) (lf 891806189405896746) (lf 57728185999369) (lf 57728185999369)) (lf 1621361844068098150) (lf 3416479) (lf 9298276025712291807322))) (node (node (node (lf 10201727113) (lf 120952655151172) (lf 10201727113) (lf 10201727113)) (node (lf 33539064422427) (lf 7785480252) (lf 33539064422427) (lf 33539064422427)) (lf 140754468946140) (lf 113259898847256)) (node (node (lf 10537345173) (lf 801715508247674888) (lf 10537345173) (lf 10537345173)) (lf 119860459298954) (lf 3424537) (lf 1008911876090232872)) (node (node (lf 1319067) (lf 909808495837659156) (lf 1319067) (lf 1319067)) (lf 1567320846489067610) (lf 3227987) (lf 13691781184)) (node (node (lf 11142328850567594852366) (lf 891810587452342322) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1639378441600868396) (lf 1080987063388209187) (lf 1004400583371014164)))) (node (node (node (node (lf 548869) (lf 122606687125542) (lf 548869) (lf 548869)) (node (lf 11289920813158002606098) (lf 990889781536456754) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852679251) (lf 9298167898639304491024)) (node (node (lf 13691486346) (lf 115455701016658) (lf 13691486346) (lf 13691486346)) (node (lf 516151) (lf 120954064568412) (lf 516151) (lf 516151)) (lf 9445859000902036996286) (lf 918836589034422300)) (node (node (lf 10330428896601853558792) (lf 909801898767892488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1728595) (lf 3457325) (lf 112162668757036)) (node (node (lf 4362346513) (lf 828753598149492774) (lf 4362346513) (lf 4362346513)) (lf 1826911) (lf 3309923) (lf 117661569302606))) (node (node (node (lf 2617319431) (lf 122607492759602) (lf 2617319431) (lf 2617319431)) (node (lf 100617327796375) (lf 891813888269008952) (lf 100617327796375) (lf 100617327796375)) (lf 2039929) (lf 1116976278524985368)) (node (node (lf 1224996691971784712) (lf 6272559592575707807752) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 581699) (lf 17249018097) (lf 1008918477186793500)) (node (node (lf 6107389979) (lf 7453250299084138692628) (lf 6107389979) (lf 6107389979)) (lf 14430134471) (lf 3506491) (lf 1135030259721961516)) (node (node (lf 1368103) (lf 801734196724121642) (lf 1368103) (lf 1368103)) (lf 843843) (lf 3195253) (lf 138554572243056))) (node (node (node (lf 22541666164743) (lf 122610311200828) (lf 22541666164743) (lf 22541666164743)) (node (lf 66524816023577) (lf 990900775847247932) (lf 66524816023577) (lf 66524816023577)) (lf 16846119099) (lf 8855256894083166552088)) (node (node (lf 14161240211) (lf 6567806576947399835656) (lf 14161240211) (lf 14161240211)) (lf 14362927238) (lf 3178761) (lf 138546786959400)) (node (node (lf 10478164998020239958042) (lf 81368424349716) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 138003407855819) (lf 3162439) (lf 138550679928886)) (node (node (lf 90068884478223274941366282) (lf 93465468239914) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449976939) (lf 3383707) (lf 122608834625599))) (node (node (node (lf 5033385995) (lf 7248535620) (lf 5033385995) (lf 5033385995)) (node (lf 855786745484361882) (lf 108859436351556) (lf 855786745484361882) (lf 855786745484361882)) (lf 16980590812) (lf 138548666662936)) (node (node (lf 5838675991) (lf 828737105475076104) (lf 5838675991) (lf 5838675991)) (lf 1695823) (lf 3440925) (lf 1671208)) (node (node (lf 1826977) (lf 81371109064724) (lf 1826977) (lf 1826977)) (lf 123709890977949) (lf 3424599) (lf 136352327729216)) (node (node (lf 11745419407) (lf 97863514685490) (lf 11745419407) (lf 11745419407)) (lf 7449731119) (lf 1134986279256391696) (lf 81370236289044)))) (node (node (node (node (lf 155659) (lf 1004423674323501094) (lf 155659) (lf 155659)) (node (lf 12550824083) (lf 97864320352306) (lf 12550824083) (lf 12550824083)) (lf 68727597867123) (lf 7084252369413516525592)) (node (node (lf 5301723147) (lf 122609640308818) (lf 5301723147) (lf 5301723147)) (lf 1564855) (lf 8658067553) (lf 918839887569354780)) (node (node (lf 101715094462601) (lf 74774576201736) (lf 101715094462601) (lf 101715094462601)) (lf 12470512453668770955282) (lf 3227955) (lf 112163071459372)) (node (node (lf 10805813393) (lf 909818389160493094) (lf 10805813393) (lf 10805813393)) (lf 778319) (lf 3228009) (lf 136353267253326))) (node (node (node (lf 9597689991) (lf 1004411580903374904) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 990893080339775544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13872528070710259515448) (lf 864774695634173976)) (node (node (lf 1319057) (lf 666607516205088776) (lf 1319057) (lf 1319057)) (lf 178125514752004) (lf 17248821441) (lf 9298275991627431346204)) (node (node (lf 14698127515) (lf 765693308298412052) (lf 14698127515) (lf 14698127515)) (lf 2040023) (lf 3408193) (lf 131953073193006)) (node (node (lf 100617059360903) (lf 828755794488393770) (lf 100617059360903) (lf 100617059360903)) (lf 7986815079) (lf 3252619) (lf 1135030265090900064))) (node (node (node (lf 9740061028098481635332) (lf 14966161468) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711622839) (lf 111057654333500) (lf 16711622839) (lf 16711622839)) (lf 68727732084797) (lf 9150422813661565763608)) (node (node (lf 1243006692703223812) (lf 7305676339897124077576) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12175328513094792527882) (lf 3490065) (lf 927841584031383592)) (node (node (lf 14832345243) (lf 81370840268820) (lf 14832345243) (lf 14832345243)) (lf 9224371956933029675162) (lf 3195211) (lf 9150449853951027707962)) (node (node (lf 102266259726474) (lf 891806191956049962) (lf 102266259726474) (lf 102266259726474)) (lf 7181262891) (lf 3539327) (lf 74773166522376))) (node (node (node (lf 1400971) (lf 1004418178912763974) (lf 1400971) (lf 1400971)) (node (lf 35738222026797) (lf 120953259130948) (lf 35738222026797) (lf 35738222026797)) (lf 2105595) (lf 864776894657396764)) (node (node (lf 12282175639) (lf 909801896486076424) (lf 12282175639) (lf 12282175639)) (lf 1071978770998051014) (lf 3408159) (lf 16107044904)) (node (node (lf 1826971) (lf 765703200144965670) (lf 1826971) (lf 1826971)) (lf 139103053766861) (lf 3539291) (lf 9298140903429819285568)) (node (node (lf 12953444497) (lf 909824986230325298) (lf 12953444497) (lf 12953444497)) (lf 16040714415) (lf 9297978747454954586128) (lf 1004413777510744084)))) (node (node (node (node (lf 1204359) (lf 1004403883382341674) (lf 1204359) (lf 1204359)) (node (lf 1515669) (lf 909828284765143096) (lf 1515669) (lf 1515669)) (lf 204517485248629) (lf 9297861658262689251352)) (node (node (lf 13892722831) (lf 122610311397468) (lf 13892722831) (lf 13892722831)) (lf 11806492703664705601592) (lf 8658034753) (lf 13691486236)) (node (node (lf 101715631349897) (lf 747678906030800916) (lf 101715631349897) (lf 101715631349897)) (lf 1810643) (lf 3424567) (lf 14362001452)) (node (node (lf 12953329817) (lf 91267250225190) (lf 12953329817) (lf 12953329817)) (lf 1827023) (lf 3244397) (lf 138552827412566))) (node (node (node (lf 11208351879) (lf 122607895412792) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558569) (lf 101162855268408) (lf 35737953558569) (lf 35737953558569)) (lf 8389615731) (lf 1008889885857513496)) (node (node (lf 3422724115) (lf 666607518621007880) (lf 3422724115) (lf 3422724115)) (lf 12027736550504854511682) (lf 3219847) (lf 105557411594280)) (node (node (lf 8043618171440365453450) (lf 801722104780570644) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 2039961) (lf 3522881) (lf 7600923349557583544374)) (node (node (lf 12215181446) (lf 909820588183748650) (lf 12215181446) (lf 12215181446)) (lf 66528037642343) (lf 3539321) (lf 9298239990318203011150))) (node (node (node (lf 83572548509830) (lf 111057050353732) (lf 83572548509830) (lf 83572548509830)) (node (lf 16711622809) (lf 115456506216508) (lf 16711622809) (lf 16711622809)) (lf 68727329235005) (lf 8855301930079440338968)) (node (node (lf 10268876947) (lf 765686711228645384) (lf 10268876947) (lf 10268876947)) (lf 120410282221707) (lf 3293461) (lf 12482723880)) (node (node (lf 990879889489084564) (lf 81371108769812) (lf 990879889489084564) (lf 990879889489084564)) (lf 68725987057755) (lf 3244369) (lf 131953878499386)) (node (node (lf 164930771066922) (lf 93466273841194) (lf 164930771066922) (lf 164930771066922)) (lf 1639378441600868458) (lf 16107044899) (lf 74774576095240))) (node (node (node (lf 13624369291) (lf 108859436556358) (lf 13624369291) (lf 13624369291)) (node (lf 68723570860077) (lf 7785480260) (lf 68723570860077) (lf 68723570860077)) (lf 2105535) (lf 10469343260)) (node (node (lf 14429642887) (lf 74774575808520) (lf 14429642887) (lf 14429642887)) (lf 7584096335) (lf 3162407) (lf 1117015860944044072)) (node (node (lf 8191210140627507527822) (lf 765703203366191142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 15101304989) (lf 3375457) (lf 9298276011418640646208)) (node (node (lf 12886327440) (lf 97863783186482) (lf 12886327440) (lf 12886327440)) (lf 7584211049) (lf 113259361976336) (lf 105013293449236))))) (node (node (node (node (node (lf 90117) (lf 1004396186532397094) (lf 90117) (lf 90117)) (node (lf 63225878470707) (lf 909824989048946738) (lf 63225878470707) (lf 63225878470707)) (lf 17181843694) (lf 138548129792016)) (node (node (lf 13758603409) (lf 111058459811914) (lf 13758603409) (lf 13758603409)) (node (lf 68723570745373) (lf 111058459885642) (lf 68723570745373) (lf 68723570745373)) (lf 2023647) (lf 7084369465202851627036)) (node (node (lf 18143619751945) (lf 74774039003144) (lf 18143619751945) (lf 18143619751945)) (lf 184724396556304) (lf 3375405) (lf 1008906378532012076)) (node (node (lf 2214797329) (lf 828753594928267302) (lf 2214797329) (lf 2214797329)) (lf 14832738461) (lf 3162467) (lf 16107798640))) (node (node (node (lf 4630683653) (lf 97863514710066) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 891813885987291192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16712130743) (lf 927825091356852248)) (node (node (lf 13892968591) (lf 7785513055) (lf 13892968591) (lf 13892968591)) (lf 17248559265) (lf 17249050865) (lf 136349911810076)) (node (node (lf 1269787) (lf 6789167512429386874900) (lf 1269787) (lf 1269787)) (lf 12617996332616565440534) (lf 3391803) (lf 136353133035564)) (node (node (lf 319523) (lf 91266713714726) (lf 319523) (lf 319523)) (lf 1153045214564941984) (lf 3457393) (lf 136354475212896))) (node (node (node (lf 7305658333200028598407) (lf 115455096930364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279136281) (lf 7248314428) (lf 66524279136281) (lf 66524279136281)) (lf 8255135803) (lf 100065759117336)) (node (node (lf 12013723795) (lf 747672308961034248) (lf 12013723795) (lf 12013723795)) (lf 14362984647) (lf 3318163) (lf 123151745122344)) (node (node (lf 51129505521685) (lf 828743702276407316) (lf 51129505521685) (lf 51129505521685)) (lf 121510733439179) (lf 3260741) (lf 13691699254)) (node (node (lf 1400875) (lf 909820588183814186) (lf 1400875) (lf 1400875)) (lf 1621357445551800360) (lf 3506557) (lf 9298240000213807661152))) (node (node (node (lf 1138699) (lf 122610311200836) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550665754) (lf 7785513020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17181942010) (lf 123155503644696)) (node (node (lf 1253525) (lf 828737102253850632) (lf 1253525) (lf 1253525)) (lf 119860593516682) (lf 3490073) (lf 1080969471201902632)) (node (node (lf 1319063) (lf 909808496374530068) (lf 1319063) (lf 1319063)) (lf 1567320846287716380) (lf 3277139) (lf 113262583201856)) (node (node (lf 11142328850567594819598) (lf 909824986230259762) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1957999) (lf 9297843639466133225488) (lf 1004403881905946644)))) (node (node (node (node (lf 90119) (lf 1004411579695415334) (lf 90119) (lf 90119)) (node (lf 11289920815357025861650) (lf 990889781804892210) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7852679219) (lf 9298275985030361579536)) (node (node (lf 13691486352) (lf 122609640210514) (lf 13691486352) (lf 13691486352)) (node (lf 516143) (lf 7785513064) (lf 516143) (lf 516143)) (lf 2105473) (lf 9150422815860589019164)) (node (node (lf 10330428900450345598984) (lf 909801899304763400) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 63228026216531) (lf 3359023) (lf 1008908577555300396)) (node (node (lf 6509830161) (lf 828753598686363686) (lf 6509830161) (lf 6509830161)) (lf 794719) (lf 3342691) (lf 119860592590926))) (node (node (node (lf 4764803079) (lf 105015306780722) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 891813888537444408) (lf 135801968418983) (lf 135801968418983)) (lf 66528440393833) (lf 1134990677302902808)) (node (node (lf 1187983) (lf 6567707497755597504520) (lf 1187983) (lf 1187983)) (lf 614467) (lf 17249018049) (lf 1135019266753396764)) (node (node (lf 10537361555) (lf 8117333085738890510356) (lf 10537361555) (lf 10537361555)) (lf 14430036119) (lf 3522875) (lf 1135039055815114796)) (node (node (lf 30239724216359) (lf 801734199140040746) (lf 30239724216359) (lf 30239724216359)) (lf 942187) (lf 3228021) (lf 138555109113976))) (node (node (node (lf 22541666230281) (lf 6979838012) (lf 22541666230281) (lf 22541666230281)) (node (lf 66524279021593) (lf 108858631045180) (lf 66524279021593) (lf 66524279021593)) (lf 2072701) (lf 9150404799263056248856)) (node (node (lf 14161436819) (lf 6789167505832317108232) (lf 14161436819) (lf 14161436819)) (lf 117661570228358) (lf 3211529) (lf 11677319208)) (node (node (lf 10478164998020038606868) (lf 891794094777925652) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 120410684874907) (lf 3227975) (lf 9298276005921082507318)) (node (node (lf 90068884532266470469812234) (lf 93465736675370) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 7315742795) (lf 3408255) (lf 14966128703))) (node (node (node (lf 5033517067) (lf 14966161476) (lf 5033517067) (lf 5033517067)) (node (lf 1126004372998078634) (lf 111057654333508) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 17181941980) (lf 9298086838244058185752)) (node (node (lf 5838921751) (lf 828737106011947016) (lf 5838921751) (lf 5838921751)) (lf 5302214727) (lf 3490077) (lf 13825065000)) (node (node (lf 1269911) (lf 81371645935636) (lf 1269911) (lf 1269911)) (lf 14832853197) (lf 3490135) (lf 138551351017536)) (node (node (lf 16040452263) (lf 97863783120946) (lf 16040452263) (lf 16040452263)) (lf 110620845065368920025317422) (lf 837748699420786704) (lf 122605479100436)))) (node (node (node (node (lf 548875) (lf 122606687420454) (lf 548875) (lf 548875)) (node (lf 102266796662930) (lf 97864320385074) (lf 102266796662930) (lf 102266796662930)) (lf 1675407239156768882) (lf 85772107743256)) (node (node (lf 5301723143) (lf 120953259155548) (lf 5301723143) (lf 5301723143)) (lf 1564847) (lf 8658067521) (lf 8265006121918684200988)) (node (node (lf 10268893321) (lf 6272640663966070390804) (lf 10268893321) (lf 10268893321)) (lf 14698602707) (lf 3277107) (lf 1116998268757737516)) (node (node (lf 12953329821) (lf 990883183661121574) (lf 12953329821) (lf 12953329821)) (lf 1843423) (lf 3309929) (lf 138552290541646))) (node (node (node (lf 10134560903) (lf 1004418177973239864) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651826838) (lf 990893080876646456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13872528070710259417144) (lf 10200907800)) (node (node (lf 1204243) (lf 7453151213295266594824) (lf 1204243) (lf 1204243)) (lf 178125514752004) (lf 9482761497348356702400) (lf 95660598984744)) (node (node (lf 12550627467) (lf 801722101559345172) (lf 12550627467) (lf 12550627467)) (lf 1761433) (lf 3440961) (lf 136351119769646)) (node (node (lf 100067236438150) (lf 828755796904312874) (lf 100067236438150) (lf 100067236438150)) (lf 7047274567) (lf 3424633) (lf 9298122896727891165262))) (node (node (node (lf 9740061028098951421958) (lf 12818743356) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 136902151184567) (lf 111057922768956) (lf 136902151184567) (lf 136902151184567)) (lf 70926889558125) (lf 105563317338136)) (node (node (lf 1243008891726479364) (lf 7453250292487068925960) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12175328519691862294538) (lf 3178773) (lf 1008906378532012072)) (node (node (lf 10805813397) (lf 81371108704276) (lf 10805813397) (lf 10805813397)) (lf 9224371956933029609626) (lf 3244363) (lf 9298023806540972556346)) (node (node (lf 11678343306) (lf 909820590197129258) (lf 11678343306) (lf 11678343306)) (lf 62129722712109) (lf 138546786959395) (lf 122604673859592))) (node (node (node (lf 1663115) (lf 1004423676470984774) (lf 1663115) (lf 1663115)) (node (lf 35738222026781) (lf 120953527566404) (lf 35738222026781) (lf 35738222026781)) (lf 2105591) (lf 10469310492)) (node (node (lf 12282159251) (lf 990866690986704904) (lf 12282159251) (lf 12282159251)) (lf 999912930287337614) (lf 3440927) (lf 16643981352)) (node (node (lf 1237135) (lf 7305676356389798494246) (lf 1237135) (lf 1237135)) (lf 121510733389981) (lf 3244381) (lf 9150593972437638709312)) (node (node (lf 16174817455) (lf 945853783786160178) (lf 16174817455) (lf 16174817455)) (lf 1974385) (lf 105562780467216) (lf 1004418175557320724)))) (node (node (node (node (lf 1204363) (lf 1004423674591936554) (lf 1204363) (lf 1204363)) (node (lf 12349489300) (lf 990893079265771576) (lf 12349489300) (lf 12349489300)) (lf 8121147479) (lf 83565836828696)) (node (node (lf 11745222795) (lf 7248609375) (lf 11745222795) (lf 11745222795)) (lf 96718788228421268288241696) (lf 8657969249) (lf 113260167282716)) (node (node (lf 10805780617) (lf 747678906567671828) (lf 10805780617) (lf 10805780617)) (lf 1728661) (lf 3473719) (lf 15033172012)) (node (node (lf 12953329809) (lf 909818389160558630) (lf 12953329809) (lf 12953329809)) (lf 1843297) (lf 3260781) (lf 123159932829786))) (node (node (node (lf 13355835527) (lf 122607895478328) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558553) (lf 108856349327420) (lf 35737953558553) (lf 35737953558553)) (lf 8389615723) (lf 1080947480969183256)) (node (node (lf 5570207763) (lf 666607518889443336) (lf 5570207763) (lf 5570207763)) (lf 12027664488512300269574) (lf 3252619) (lf 360488)) (node (node (lf 1286173) (lf 801722105317441556) (lf 1286173) (lf 1286173)) (lf 136354475983000) (lf 3547567) (lf 8265006136212335362102)) (node (node (lf 31338833174537) (lf 93465468174378) (lf 31338833174537) (lf 31338833174537)) (lf 62129454243881) (lf 3187075) (lf 9298276019115222040654))) (node (node (node (lf 83572548509830) (lf 122609103093828) (lf 83572548509830) (lf 83572548509830)) (node (lf 1116998273120780440) (lf 120953259130940) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 68726792364093) (lf 9150449835259330035736)) (node (node (lf 10537312403) (lf 801715504489578504) (lf 10537312403) (lf 10537312403)) (lf 120410416439435) (lf 3326229) (lf 112162668757032)) (node (node (lf 270363) (lf 81371645640724) (lf 270363) (lf 270363)) (lf 53332555816989) (lf 3260753) (lf 138550948364346)) (node (node (lf 164933992415277) (lf 93466273873962) (lf 164933992415277) (lf 164933992415277)) (lf 13429788193594314407980) (lf 16107044931) (lf 122604674252808))) (node (node (node (lf 13624500363) (lf 122608835002438) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860061) (lf 7785513028) (lf 68723570860061) (lf 68723570860061)) (lf 2056439) (lf 112160655376412)) (node (node (lf 14429905047) (lf 891787497708224520) (lf 14429905047) (lf 14429905047)) (lf 6510206993) (lf 3260711) (lf 1135039055815114792)) (node (node (lf 2214830105) (lf 801731997163995174) (lf 2214830105) (lf 2214830105)) (lf 139103322218701) (lf 3408225) (lf 13826097230)) (node (node (lf 16107700398) (lf 97864320057394) (lf 16107700398) (lf 16107700398)) (lf 70926084186217) (lf 119856431841296) (lf 81371108990996))))) (node (node (node (node (node (lf 155653) (lf 1004400584578973734) (lf 155653) (lf 155653)) (node (lf 11289668611578869858322) (lf 945853785262669874) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 7986913395) (lf 9298086833846011674640)) (node (node (lf 10470162570) (lf 122609103437898) (lf 10470162570) (lf 10470162570)) (node (lf 532543) (lf 111058459918410) (lf 532543) (lf 532543)) (lf 1958111) (lf 7084387479601361141788)) (node (node (lf 31337759285257) (lf 74774575874056) (lf 31337759285257) (lf 31337759285257)) (lf 184725470298128) (lf 3391789) (lf 1116992771199516716)) (node (node (lf 4362346521) (lf 828753595465138214) (lf 4362346521) (lf 4362346521)) (lf 16980353181) (lf 3195235) (lf 16644669560))) (node (node (node (lf 1105927) (lf 122607492726834) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 101162049634360) (lf 101717107957927) (lf 101717107957927)) (lf 16577650871) (lf 1008889885857480728)) (node (node (lf 1187857) (lf 14966227052) (lf 1187857) (lf 1187857)) (lf 1153027620231119008) (lf 17249050849) (lf 138548935098396)) (node (node (lf 3959660571) (lf 765693304540315668) (lf 3959660571) (lf 3959660571)) (lf 12618104422856248672278) (lf 3440955) (lf 138552156323884)) (node (node (lf 352291) (lf 91267250618406) (lf 352291) (lf 352291)) (lf 876647) (lf 3482023) (lf 138553498501216))) (node (node (node (lf 1122313) (lf 122609640030268) (lf 1122313) (lf 1122313)) (node (lf 35737953443865) (lf 7785185340) (lf 35737953443865) (lf 35737953443865)) (lf 16980599003) (lf 7600878297068635340824)) (node (node (lf 14161207443) (lf 747672309497905160) (lf 14161207443) (lf 14161207443)) (lf 117661570228358) (lf 3326211) (lf 131948911886376)) (node (node (lf 51131384569877) (lf 828743702544842772) (lf 51131384569877) (lf 51131384569877)) (lf 138003542139083) (lf 3293509) (lf 131953610063926)) (node (node (lf 32438747504683) (lf 945849385739649066) (lf 32438747504683) (lf 32438747504683)) (lf 1621361843598311464) (lf 3539325) (lf 9298276029010826690656))) (node (node (node (lf 2885804043) (lf 6980100164) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550600218) (lf 909835981346619460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140754468946140) (lf 131951596797976)) (node (node (lf 1286293) (lf 828737102790721544) (lf 1286293) (lf 1286293)) (lf 14832738507) (lf 3375389) (lf 1116998268757737512)) (node (node (lf 1319055) (lf 990873288862040084) (lf 1319055) (lf 1319055)) (lf 15101305051) (lf 3293523) (lf 123158187999296)) (node (node (lf 11745452199) (lf 945853783786094642) (lf 11745452199) (lf 11745452199)) (lf 7584210991) (lf 85771570872336) (lf 81368088805396)))) (node (node (node (node (lf 155655) (lf 1004413778718703654) (lf 155655) (lf 155655)) (node (lf 12550856883) (lf 990889782341763122) (lf 12550856883) (lf 12550856883)) (lf 8255332403) (lf 702645107438092312)) (node (node (lf 3154255887) (lf 115455969452114) (lf 3154255887) (lf 3154255887)) (lf 1581247) (lf 8658067577) (lf 9297996768450533867548)) (node (node (lf 10330428900450345582600) (lf 990866692597579784) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12470512453668972421186) (lf 3457327) (lf 1116994970222805036)) (node (node (lf 6510092321) (lf 91264028999718) (lf 6510092321) (lf 6510092321)) (lf 778331) (lf 3178857) (lf 123159127523406))) (node (node (node (lf 2617368583) (lf 122607895019576) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 945857083797553208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 70926621122665) (lf 819738698689380376)) (node (node (lf 9731956873) (lf 6789068426640514777096) (lf 9731956873) (lf 9731956873)) (lf 680003) (lf 17248952545) (lf 9298140883638609985564)) (node (node (lf 10537361547) (lf 765693307493105684) (lf 10537361547) (lf 10537361547)) (lf 9076798001593970114710) (lf 3350935) (lf 1135043453861691436)) (node (node (lf 88859811084653856798556166) (lf 801734199945347114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13060808272824844697634) (lf 3277173) (lf 1008926176989413466))) (node (node (node (lf 9739988966106397196292) (lf 7248273468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953526455) (lf 108858899480636) (lf 12953526455) (lf 12953526455)) (lf 68727732084845) (lf 7084387477402337886232)) (node (node (lf 1220629) (lf 765686707470549000) (lf 1220629) (lf 1220629)) (lf 12175328519692063694914) (lf 3293449) (lf 864791188308672552)) (node (node (lf 10478164998020239958036) (lf 909808493555843092) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 9224371956933029675210) (lf 3260743) (lf 105565599039546)) (node (node (lf 90068884532267569981440010) (lf 93466273546282) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7315742763) (lf 3441023) (lf 1004384089891045384))) (node (node (node (lf 1171595) (lf 7785406532) (lf 1171595) (lf 1171595)) (node (lf 1126004372998078618) (lf 111057922768964) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1007727) (lf 9150593950447406153752)) (node (node (lf 10268893331) (lf 74771354583048) (lf 10268893331) (lf 10268893331)) (lf 5302181903) (lf 3522845) (lf 14630469672)) (node (node (lf 1269903) (lf 81371645968404) (lf 1269903) (lf 1269903)) (lf 16980353243) (lf 3539287) (lf 1135019269169315904)) (node (node (lf 131403384971407) (lf 97864319991858) (lf 131403384971407) (lf 131403384971407)) (lf 16175194319) (lf 9664036880) (lf 122605479165972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 122606687453222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515699) (lf 101159633649720) (lf 1515699) (lf 1515699)) (lf 204517216788594) (lf 8264843990133075312664)) (node (node (lf 5301985295) (lf 122610311299164) (lf 5301985295) (lf 5301985295)) (lf 1581121) (lf 8658034801) (lf 9150449837458353291292)) (node (node (lf 12416393367) (lf 6567788569145960087572) (lf 12416393367) (lf 12416393367)) (lf 14698569875) (lf 3309875) (lf 1671212)) (node (node (lf 15100813469) (lf 91266444918822) (lf 15100813469) (lf 15100813469)) (lf 1827035) (lf 3178861) (lf 119861129461846))) (node (node (node (lf 11208302727) (lf 1004423675531460664) (lf 11208302727) (lf 11208302727)) (node (lf 9076653868811560468630) (lf 101162318364728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140754200477880) (lf 112160386940952)) (node (node (lf 1543675923) (lf 7748299118475156291592) (lf 1543675923) (lf 1543675923)) (lf 178125514752004) (lf 3162371) (lf 100059182366760)) (node (node (lf 14698111115) (lf 801722102096216084) (lf 14698111115) (lf 14698111115)) (lf 2040033) (lf 3473729) (lf 138550143057966)) (node (node (lf 12215238823) (lf 93463052255274) (lf 12215238823) (lf 12215238823)) (lf 7047274535) (lf 3449251) (lf 8265123242996786741326))) (node (node (node (lf 9740061028098951421956) (lf 14966227004) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12953526425) (lf 111058459639868) (lf 12953526425) (lf 12953526425)) (lf 68727329366109) (lf 7600923333064909127704)) (node (node (lf 1243008891927830532) (lf 765686710423339016) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 120410416455883) (lf 3195157) (lf 1080963973643681832)) (node (node (lf 14832378013) (lf 81371645575188) (lf 14832378013) (lf 14832378013)) (lf 9224371956382669815962) (lf 3178833) (lf 13691732026)) (node (node (lf 12483649674) (lf 990885384295252010) (lf 12483649674) (lf 12483649674)) (lf 68726792478765) (lf 138546787147820) (lf 1004411577682149384))) (node (node (node (lf 11476787339) (lf 108858899685446) (lf 11476787339) (lf 11476787339)) (node (lf 68723839311931) (lf 120954064437316) (lf 68723839311931) (lf 68723839311931)) (lf 2105583) (lf 1116978477548240924)) (node (node (lf 14429642899) (lf 74773770502152) (lf 14429642899) (lf 14429642899)) (lf 1071978770998050958) (lf 3490079) (lf 16912449576)) (node (node (lf 1564823) (lf 7453250308979743342630) (lf 1564823) (lf 1564823)) (lf 15101305037) (lf 3277149) (lf 9298167925027583557696)) (node (node (lf 16174669969) (lf 990889780730953778) (lf 16174669969) (lf 16174669969)) (lf 62129856946281) (lf 9298023783451228373008) (lf 1004423673115541524)))) (node (node (node (node (lf 9799024774) (lf 1004411580500721714) (lf 9799024774) (lf 9799024774)) (node (lf 1499191) (lf 101162049568824) (lf 1499191) (lf 1499191)) (lf 8121147447) (lf 819738698689347608)) (node (node (lf 13892706443) (lf 14966161512) (lf 13892706443) (lf 13892706443)) (lf 11806492703664705601568) (lf 8657969217) (lf 119857237147676)) (node (node (lf 12416458905) (lf 747678909252026388) (lf 12416458905) (lf 12416458905)) (lf 1810581) (lf 3506487) (lf 16107044908)) (node (node (lf 15100813457) (lf 91266444984358) (lf 15100813457) (lf 15100813457)) (lf 8657838173) (lf 3309933) (lf 131956025983066))) (node (node (node (lf 11208417415) (lf 14965833788) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 111055641018428) (lf 66524816023607) (lf 66524816023607)) (lf 8389615707) (lf 1116976278525018136)) (node (node (lf 5570453523) (lf 666607519426314248) (lf 5570453523) (lf 5570453523)) (lf 12027736546106338197510) (lf 3260675) (lf 13690568744)) (node (node (lf 33537051025429) (lf 828743699323617300) (lf 33537051025429) (lf 33537051025429)) (lf 1794139) (lf 3178821) (lf 8855301946572114755638)) (node (node (lf 57728185999399) (lf 93465736609834) (lf 57728185999399) (lf 57728185999399)) (lf 66527500754985) (lf 3219847) (lf 8265123247394833252438))) (node (node (node (lf 9664798854) (lf 115455096930372) (lf 9664798854) (lf 9664798854)) (node (lf 1531963) (lf 120954064437308) (lf 1531963) (lf 1531963)) (lf 114852675792889672121417788) (lf 9298023787849274884120)) (node (node (lf 1220755) (lf 801715505026449416) (lf 1220755) (lf 1220755)) (lf 981897982156300426) (lf 3375385) (lf 12885426216)) (node (node (lf 270359) (lf 891794097865015316) (lf 270359) (lf 270359)) (lf 68725718605853) (lf 3293521) (lf 1135019268766662714)) (node (node (lf 1433647) (lf 828760195756130354) (lf 1433647) (lf 1433647)) (lf 1639371844329750572) (lf 138552156323875) (lf 1004393986301149204))) (node (node (node (lf 10537279627) (lf 1004418179181199434) (lf 10537279627) (lf 10537279627)) (node (lf 35738221912093) (lf 108858899759174) (lf 35738221912093) (lf 35738221912093)) (lf 2056431) (lf 1008892084880769052)) (node (node (lf 7896026202252887867526) (lf 909801896486141960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7583948817) (lf 3326247) (lf 11677319212)) (node (node (lf 2214830097) (lf 801731997700866086) (lf 2214830097) (lf 2214830097)) (lf 123709890863261) (lf 3473761) (lf 14362968150)) (node (node (lf 16107552912) (lf 891810590002561074) (lf 16107552912) (lf 16107552912)) (lf 7584194665) (lf 123154966773776) (lf 122605479493652))))) (node (node (node (node (node (lf 286725) (lf 1004403883113906214) (lf 286725) (lf 286725)) (node (lf 11289920815357227327522) (lf 945853785531105330) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 8255348851) (lf 9298122862643030704144)) (node (node (lf 13691388042) (lf 1004423677276291154) (lf 13691388042) (lf 13691388042)) (node (lf 516155) (lf 120954064535644) (lf 516155) (lf 516155)) (lf 1958079) (lf 102265050841116)) (node (node (lf 10330428900450345598996) (lf 891787500258377736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 184725470445584) (lf 3440941) (lf 12482723884)) (node (node (lf 6509830169) (lf 7305739406784581795878) (lf 6509830169) (lf 6509830169)) (lf 9298167940976811278492) (lf 3260771) (lf 16913105020))) (node (node (node (lf 1006706695) (lf 97863783145522) (lf 1006706695) (lf 1006706695)) (node (lf 101717107859607) (lf 101162318069816) (lf 101717107859607) (lf 101717107859607)) (lf 136356019486902) (lf 1080947480969150488)) (node (node (lf 1140973577) (lf 6124985639985762959368) (lf 1140973577) (lf 1140973577)) (lf 565315) (lf 17249050817) (lf 981896879422521372)) (node (node (lf 6107144219) (lf 765693305077186580) (lf 6107144219) (lf 6107144219)) (lf 12618104422856248573974) (lf 3473723) (lf 1135026961187029036)) (node (node (lf 417827) (lf 801734196187250730) (lf 417827) (lf 417827)) (lf 942183) (lf 3178869) (lf 136355548954736))) (node (node (node (lf 13745036271623) (lf 120952655151164) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524816023593) (lf 909835981346619452) (lf 66524816023593) (lf 66524816023593)) (lf 16980598971) (lf 8264961083723387158552)) (node (node (lf 12013756563) (lf 747672312182259720) (lf 12013756563) (lf 12013756563)) (lf 13826056326) (lf 3350935) (lf 136347495268392)) (node (node (lf 10478020867438799962132) (lf 828743703081713684) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 121510733373595) (lf 3342661) (lf 136351656640566)) (node (node (lf 32438613270539) (lf 990885382684442666) (lf 32438613270539) (lf 32438613270539)) (lf 1621361844068098088) (lf 3359103) (lf 122606687084582))) (node (node (node (lf 5033287691) (lf 14966128708) (lf 5033287691) (lf 5033287691)) (node (lf 138001260044443) (lf 108858899480644) (lf 138001260044443) (lf 138001260044443)) (lf 140754468946140) (lf 136349643374616)) (node (node (lf 3691192343) (lf 828737105206640648) (lf 3691192343) (lf 3691192343)) (lf 14765629642) (lf 3391773) (lf 1135012667535654952)) (node (node (lf 1564833) (lf 990873289130475540) (lf 1564833) (lf 1564833)) (lf 123709890977997) (lf 3359063) (lf 131954281152576)) (node (node (lf 11745452175) (lf 990889780730888242) (lf 11745452175) (lf 11745452175)) (lf 7449960527) (lf 9664004112) (lf 105013293056020)))) (node (node (node (node (lf 286727) (lf 1004418176765280294) (lf 286727) (lf 286727)) (node (lf 12282388627) (lf 97863783481394) (lf 12282388627) (lf 12282388627)) (lf 7718199347) (lf 702645107706527768)) (node (node (lf 5301739535) (lf 122609640243282) (lf 5301739535) (lf 5301739535)) (lf 1564859) (lf 8658067569) (lf 105563585773596)) (node (node (lf 10268893333) (lf 74774039298056) (lf 10268893333) (lf 10268893333)) (lf 12470512451469747699730) (lf 3162419) (lf 12885426220)) (node (node (lf 10805813401) (lf 891803990382575654) (lf 10805813401) (lf 10805813401)) (lf 778327) (lf 3211625) (lf 131955220676686))) (node (node (node (lf 4765048839) (lf 122607895085112) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 990893080071340088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528306077753) (lf 837753097467297816)) (node (node (lf 1187977) (lf 666607515668217864) (lf 1187977) (lf 1187977)) (lf 21743837250) (lf 17248952513) (lf 9298239962830412316700)) (node (node (lf 12550643867) (lf 765693307761541140) (lf 12550643867) (lf 12550643867)) (lf 1843415) (lf 3375425) (lf 13691633710)) (node (node (lf 88859811120682653817520134) (lf 828755793951522858) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7449944167) (lf 3309941) (lf 1135026966556016730))) (node (node (node (lf 9740061023700435124228) (lf 7248535612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12416639129) (lf 108859436351548) (lf 12416639129) (lf 12416639129)) (lf 68727732084829) (lf 918836588765986840)) (node (node (lf 1243008891927830546) (lf 765686708007419912) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12175256455500754599946) (lf 3326217) (lf 12214255656)) (node (node (lf 10537361557) (lf 990873288056471572) (lf 10537361557) (lf 10537361557)) (lf 8191345281055680184474) (lf 3162443) (lf 918839889582620730)) (node (node (lf 102816082649227) (lf 891806191687614506) (lf 102816082649227) (lf 102816082649227)) (lf 7449960491) (lf 3506559) (lf 1004393985495842824))) (node (node (node (lf 1269899) (lf 14966227012) (lf 1269899) (lf 1269899)) (node (lf 1126004372998013082) (lf 111058459639876) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 115457138689183988937637950) (lf 85764860084252)) (node (node (lf 10268893319) (lf 891787497708158984) (lf 10268893319) (lf 10268893319)) (lf 131405532717255) (lf 3359007) (lf 15033172008)) (node (node (lf 1564827) (lf 6789167522324991524902) (lf 1564827) (lf 1564827)) (lf 14832853149) (lf 3440987) (lf 9298086860234290741312)) (node (node (lf 8781505959233624260750) (lf 891810587452407858) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16175194287) (lf 7896026197850478526480) (lf 1004411578487455764)))) (node (node (node (node (lf 1138823) (lf 122606687518758) (lf 1138823) (lf 1138823)) (node (lf 1466517) (lf 891813885987225656) (lf 1466517) (lf 1466517)) (lf 204517485224050) (lf 9150287705672744402968)) (node (node (lf 11745239183) (lf 122610311331932) (lf 11745239183) (lf 11745239183)) (lf 11806208975238779568160) (lf 8658034785) (lf 9298023790048298139676)) (node (node (lf 10805780629) (lf 6789149498030877360148) (lf 10805780629) (lf 10805780629)) (lf 119861130453138) (lf 3326259) (lf 13825065004)) (node (node (lf 10805780625) (lf 91266713354278) (lf 10805780625) (lf 10805780625)) (lf 1827031) (lf 3195245) (lf 131955757547606))) (node (node (node (lf 13355786375) (lf 101162049593400) (lf 13355786375) (lf 13355786375)) (node (lf 1515577) (lf 101162855235640) (lf 1515577) (lf 1515577)) (lf 2056315) (lf 927825091356885016)) (node (node (lf 1812111379) (lf 8117233999950018412552) (lf 1812111379) (lf 1812111379)) (lf 1630279) (lf 3187075) (lf 102258474057768)) (node (node (lf 14698373275) (lf 801722104512135188) (lf 14698373275) (lf 14698373275)) (lf 1843353) (lf 3506497) (lf 105565330604086)) (node (node (lf 11678310534) (lf 891806189405831210) (lf 11678310534) (lf 11678310534)) (lf 6912794663) (lf 3506553) (lf 9298167932724164952142))) (node (node (node (lf 84122371432583) (lf 122608834625604) (lf 84122371432583) (lf 84122371432583)) (node (lf 16711688377) (lf 115455700910140) (lf 16711688377) (lf 16711688377)) (lf 68727329366077) (lf 8265006119719660945432)) (node (node (lf 86321931657363) (lf 765686710691774472) (lf 86321931657363) (lf 86321931657363)) (lf 113813212455051) (lf 3277077) (lf 1116992771199516712)) (node (node (lf 14832345237) (lf 81370840334356) (lf 14832345237) (lf 14832345237)) (lf 1810525) (lf 3211601) (lf 119859250413626)) (node (node (lf 59927477723179) (lf 93465736970282) (lf 59927477723179) (lf 59927477723179)) (lf 68727060930605) (lf 13825064995) (lf 1004418174752014344))) (node (node (node (lf 13624270987) (lf 122608834936902) (lf 13624270987) (lf 13624270987)) (node (lf 33539064438813) (lf 7248609348) (lf 33539064438813) (lf 33539064438813)) (lf 2105567) (lf 1134992876326158364)) (node (node (lf 12282159239) (lf 74774038937608) (lf 12282159239) (lf 12282159239)) (lf 1071978770998018190) (lf 3522847) (lf 1080977167783411752)) (node (node (lf 1826967) (lf 765703203097755686) (lf 1826967) (lf 1826967)) (lf 16980386013) (lf 3318163) (lf 9298239982621621616704)) (node (node (lf 16174817425) (lf 97863514751026) (lf 16174817425) (lf 16174817425)) (lf 7584211053) (lf 13691387920) (lf 122605479460884)))) (node (node (node (node (lf 1409359877) (lf 1004418177570586674) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796967) (lf 101162318004280) (lf 31339772796967) (lf 31339772796967)) (lf 7986896983) (lf 864774695634141208)) (node (node (lf 11745222791) (lf 7785480287) (lf 11745222791) (lf 11745222791)) (lf 11806492703664705568800) (lf 8657838145) (lf 123155772080156)) (node (node (lf 12416393353) (lf 747678909788897300) (lf 12416393353) (lf 12416393353)) (lf 14765670548) (lf 3522871) (lf 16643981356)) (node (node (lf 15101075617) (lf 91266713419814) (lf 15101075617) (lf 15101075617)) (lf 6510321697) (lf 3211631) (lf 138553095848026))) (node (node (node (lf 13355901063) (lf 122608834625596) (lf 13355901063) (lf 13355901063)) (node (lf 31339772715033) (lf 120952453627964) (lf 31339772715033) (lf 31339772715033)) (lf 8389615675) (lf 1134990677302935576)) (node (node (lf 10134659219) (lf 6272640657369000624136) (lf 10134659219) (lf 10134659219)) (lf 12027736550504384708614) (lf 3285391) (lf 113254932512808)) (node (node (lf 51129237069845) (lf 828743699860488212) (lf 51129237069845) (lf 51129237069845)) (lf 51133398278219) (lf 3195205) (lf 9150449851752004452406)) (node (node (lf 57727112241161) (lf 93466273480746) (lf 57727112241161) (lf 57727112241161)) (lf 66528037642281) (lf 3391869) (lf 9298239996915272777818))) (node (node (node (lf 10201669766) (lf 122609640030276) (lf 10201669766) (lf 10201669766)) (node (lf 33539064487979) (lf 7248609340) (lf 33539064487979) (lf 33539064487979)) (lf 114852675792886373586534460) (lf 13691453464)) (node (node (lf 10537345173) (lf 801715507710803976) (lf 10537345173) (lf 10537345173)) (lf 113263389532298) (lf 3408153) (lf 927847081589604392)) (node (node (lf 86441664369572614215221262) (lf 909808495569223700) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 68725987057693) (lf 3162451) (lf 9298276008120105762874)) (node (node (lf 61026049777679) (lf 97861098766386) (lf 61026049777679) (lf 61026049777679)) (lf 1639378441399517228) (lf 1080977167783411747) (lf 860280997248581652))) (node (node (node (lf 13758505099) (lf 122609103339594) (lf 13758505099) (lf 13758505099)) (node (lf 68723839311917) (lf 108859436662854) (lf 68723839311917) (lf 68723839311917)) (lf 2056415) (lf 1116978477548273692)) (node (node (lf 1253401) (lf 990866690986770440) (lf 1253401) (lf 1253401)) (lf 7584096273) (lf 3162411) (lf 864791188308672556)) (node (node (lf 4362346525) (lf 801732000385220646) (lf 4362346525) (lf 4362346525)) (lf 139103322218653) (lf 3490145) (lf 14631403610)) (node (node (lf 16107700368) (lf 891810590539431986) (lf 16107700368) (lf 16107700368)) (lf 8657969261) (lf 131951059927056) (lf 81371645861908))))))
set_option maxRecDepth 524288 in
private def p16819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137a56cc19507452b4627185368b9f173c02e41e387d2078a554c5630a852a361d0845d0b5a15ea325c5370afe1b5a30ec54509e9174602c85cf806200cc0bc44c1898213d22e6c15f0b15172e1f682f68b9302142e3c01700b11706040801c8b7f0fb420145bd892216ee1af83a08b6b15fc1d044f9834e13e2159c2a7056516c630e864a8b4b0e4c5794581854e2bb20e4c3d1039115de1548aa88a77127c56c453980462b42232c4a108c908160d38204853f0a1414f41e1851607820e5c1a5039507360d281cc85730aa415c42bf85520afa111c289044506be0d181ae835b068c0d641e38516078a168c2ab05a1082e0d3820a840f069c103430f850a2a3214dc28505350a661428298852f0a1414b42ad855a0c3a15dc2a905750af615482bc861b0ab418644f38a7613ca296c53b0a7114ae29d852a8a3f14ec28f415f8b02057a275c58109d513462c084d089c7160427140158a5a0052267c52d099d145e2968516898315dc260455d8aee15722b2c5770ac9168e2d285a28a1b169428645098b4a14222b4c5b50ad116b62e085be8a47170429145058b8214122c3c5c90b0d13162e484c48acf17242b345218b9214822d0c5a10b5915d62d085748ae716c42b945598b6215622a9c5b10aa50fae2de83ea8aaf16f42ab45838b76160a25ac5bb0969157e2dd855e88df1744237459f8b9611ba2c5c5cf08dd16262e6846e8b0f171c23743eb8b3e0faa1d6c587075916162c283ac8b07160c1d644f78b160eb227ac5890759057e27a815e89e713dc0af44ef89e6057a262c4ef02bd005626280148983130400a44bd897a005225ac4b50029098e143826284cb0a1c1324341871a0d02192c38f06490c8e1c78322864f0e3c19342cf85560b3a169c2ab05a50b3615582cc86230ab418843a187160e8236bc18d0dad187e147861e956f0e5455b4b03851a2c0a582c28f16092b5e24f8ad695fb0f4457e4ad3850e2b4a0f7c29303dd0d361ca834c85e70e6417942f187320bc217bc39905ed08be148822e84670a441194235852208d2135c28f04d509a61478268865b0e5c196422d852208b2118c29104610a9614682a486ab0e541aa4351872a0d421a7c395069d0d4e1ca835287470e4c1d14abf85222afa577c0b904122bbc06944e18b6a1382278c4f102bd2c8601182b0963f034c58ecaf90561147628e856b8b0215aa28cc5b50a312c6e20a8b1985622c5e2a285ae962b02e415a4b1383ce01d603a81d2962313642d74b0780820b2a39fc09f0136007236bc38b093e0e82321c6d70c86188411d86ce8c87091432146d78ca61cdc11f86dc89db14ec27646cd831a1cfa320c1970241187e223826a8b6716d42d9461d8c821b3430f823d0c391b3612482430d9919061258241048e190215ac2a70046034457c82b48c971b5c325470d8e1a1a5434582710cfd1cfe1c5849f07422b6c54b470d960e1c4c139870c84db0a3c13646e582c205ac09046d78dca091411d86d68dcb1b9411f873e8cb705a40bb81208c97192c31482390cb52c3e584818f02d60562586c01900b1073e109801d039e04cc1374b0b806a06e2104c1a704112c260c78120960f09dc13e8750960b111c1364b03894e0a92321c6430472194a266c5930aee1332534ca6905d629ba137c28f04dd2c06147844704dd2bfe03d81d495fb069403581ca8a8b15dc2a244d98aee136257dc24b08292be62a384db8a5a136a57bc47d08e2100a57ac28d0962067c1524af389620e8a14ec491050a063413f829c95e3115c1ef4aef8a1e134a16fc399072e0b2a03bc1ef00ee028c16f41c980d6072227cc40b0172105c27c820a8a1f16ec28740cb81960c5a110c28904410ace01082b3009a132e265853e95af0a1456b4aed80420aca575c04103d606da574c07305b92b9e1cb80f5003a04ac0bc4ae58a5e142e2e4850a95c715ec273c5c109cd2b8603982de95bf0f940d581e285eb0e6405182f495bb01cc1704adb8a6e15fe2c0857e95b30a2411c8ad7831a0a7a56ac0bf00392b4e221812904c52b2e1d68acb07bd2b4605c80d2899716f42654acf894611822ccc44508c112ee2a083fd097616641ee42af854e0aba566c3ad159716542dd85829593115420b4ac7815e021a562c541158716c42cc4ac183ba02941f981fc957b115c20b44ff957a13fa25fc4bf0b5a105a55fc42501f608c22a7c54f157b16ec29e4abb8176034a55cc2ad081202ec18844d78b42135a2dbc4e30b0216da55bc44506a12ac603880848b530f2c1ef44c380f60b7a25cc4cb099a12e426185a90b2610541d383c4818301c40f281d2817f030405f817889f3143c2dd85a688d72ac427c42f587e20bd2234c46908e211aa553c00900062a9a55ac0f1049e048227ec39905e9131e26384fc954b2a9427f45498b76153a25bc4b70a91001e0038001076a06b2559c549156316ec2c64aaf8b7613fa556c3cd0796270a2b1c4bf0ac52aae004800115530ecc15e458f8972163a289c4bf0a252a9e1e582d0954b16ec2ca4aa38b7613e2550c599097616ac20b45018a2203e62d8850081eb03d407c801c953f03dc079801c953b03bc076801c953701040dc4a99872a0b5417a4a97850a0a7254ac12d02620b82549c47908e204bc1364a91943a0ff450f4a8f8f020bfc2fb42b1854e0ac2546c18d0535) (ReplayFast.packedGroup 6 0x1a0622b8848843f1c9c00184770906086421a8681112e226441a842f0e5a087c060881b03ae212210fc83502ee120c11988110e96087c10b88208d0311dc2418219086a000c0728169043211dc15283950d021efc35687c10ee209f43fa882c8f7f1a040b4821908ee0a943df8839105a075c40c8bf300e20b9c04447bf87261efc1ad87750f8a09f43fac42f10a91efe34b86b1048e19da393c7f50ffa200422a847f08ee11843fa87fd0006121423b839302d205c41ca815908060ff43df86ae8d030e4c1ca87270d011fde5a283c48fdf2d1415847c3881210523dfc7bf06b61f0a393c72906b61c9a169c2eb05a506b61da8029037e06b2325c18d093e192c14f47cb87fa0f623dec39707320ed41d987dd0f6b2c1c3f74571872e0e641da83b30adf202458388568ac300d402f452b872e0e6440b8b0710f50cfe2d9858885a700bc1db82bc802310245888aba8007219c450800300461fdc18d888b08120c7444a82af0a861684169400391420ac42a185a1067e102420a8393072e000c07f8010867f0cfc45082b10a86168429e850f0a8e000c3e5839707120e5444580cb104a0d0418d87f68683102c26d82a70a7202e420b841502f6049c21f820b04120d741a0827b01ce15bc2b885190a5613cc5b5802d16a10cfe45082b10a8616842a384db0a7a143c15380030f960e5c1ca833f1116032c41281a708160c6444a831b0fee14e405c841502f604fc104854f06be105a2a7c393072e0e241ca83990f7a1ed40758b71012215a4277433f91420ac429e855f08120c4405d87f7067e0c7444a433f91420ac42a185a108120b4e564889c802310a419d400397ea21fc44e83cb10ce2fbc44a8bf911160cfc00188a108120c44008800505a6153c1584003879615842b185530a860b4c00182b097f3219c1cb83950196209418d8b150fed0b161cb839905892fde25f854297eb0e641ca807305c52fce1ca839917e301ec1714bef863a1fdc18c888b01760ad44334093802e0212048c091012612d25f6c397072a032a588cb11082d2fae072815883c302540f04be980520aca5f3c0830bf10b1601b82c488bf124422f4be5889204dc137443f881a10fc1054be380820b225b6cb6d0d352f865a283c297bf09740ea4bdd88fa0d322b2c5650a292f6e2408402823b047408a817897b30f2c1fe83dc97af0ecc01582bc974b0ecc5d24225844a06e22e0c3b50b812da62128b6897ab082c29c8bd384f6105a5adc17f16b513a62d984e897a302f42078310979f2e3c2c54bcd8022082a5e5c52d0b712f262d0859a971b0b945c645178416145c27b4bc7893210c42dc852d053d2f1624c829e805b068c032802d0029131e2638546978704ec0444bc195862bc25dfc4150b5e15145904bbd820a0ad25ddc3cd07b92ee600b8086976f0ac456283dc976b006c0444bb38052132a5d8c3cd07be09ec57e4abd88122af25d7c42f08292e960158ba4975b0ecc5d5c3fd07852ea60278ba7899a0f0a5d2c2eb05792e8e1d983c28997008415884cb009d2e8618c8352973f14f4158454d897e15325cec51909dd2e6e149828d03f12e662db8106972f00ac0828050972b097c3834b93879a160a5c8c3d105a12e3e1c8809502bd0ae61d982b8971b0d0c56e4b8b86522e2601b82c8970f01ac1e882d2970b0aa41d985828f1b121c23c8293051a1e3257dcafb01a10afe1d9802b057d074603881d09707102c20a478d880607ea28ec51d064d17f6143843f0b0d17e65c185f90f1a0bf42fe45f985fe0be42fc4b838bfe1e3c17d87a0970312b45924b7f80522df6010805116f7132c158412d826e11241a84057825a04ac02b801c86f712941bd44d189a20a7a131c125087e098a5bcc19f0b492dde21080eb04452dd614181c516a12dce1af814896e303a420d83248c6f0be431b45c584f617125b7ca9f003a083c1184ad580e22b523c8c7a705f21e425b6c2f90d412ca60c0812706b62ca41d04b6b8486039c20e822296d303ec19640c9830e042a062c0c9018a05e25b3c28f025e05e25b2c12f04dd2cb61f880a305ed110e17f87a2825306340e28271088604a459682650a4614c25b1c7a316c3180417d8790826b04d409b81d304dd170601481ae88bb10f422e42d9825e0562077c0ef01da170209ac2d9026a0d4a5afc2d508e211d41a9816d09f913b627681488b8b049421f85c50291130601483b509812d760b68352968b163c29f4af3968a0a7a2e1c4e10a660a7a258c19f0962170a1d1c19d094a2bca1bdc37b07452cce0ca84ad16652d360ca837d16992d6e54b814909d614da5a7c125169d2d66095812d00392d3e13d8b4e96af039c0854b5582f208a40f74b53825e2c020f0c3e903c12d460928b4f887e09925a6c4ad074516b622e85ad0a612d2e2c48569064d14d62528534965f04c45974b4982e604825a3c29b168b2b440854b43953e08ca5a0c42101d60c9a59fc4e702912cf607882308b8b1174276c4ed0b892cee078823296730b541734b23895a2c8a59bc3ef08052cd6074810a96670de41d14b3182620d4a597c2d506a52b660ce85c386ea0e8a2dac5b50b850f8e1f181e089a3134429b453586fe2b62284ca9703b6142429a4b2d893e2a5a595c2f503f92ca65718148964f01cc0444b25833a0e8a591c19d15e70ddc1d144df89ce)) (q (ReplayFast.packedGroup 6 0x199256fc18d0302061c30846938cae05ec3494adb893212743d34ad380de01b40bc4a3380760b1a438ca9d10e20072100c20115a522861068b05113b05ac1184895802e0222445c2eb0ec51f1e1bc8b8086ff0dfc5c045b786be16dc3e3487f8ad614da330c2f90cc121ce5a986b690e30364090443181ce10742184867846208bc07b81b6826704cc0e9484988fa11d4231483f86ea169241ac151011120c611e8806905b20b419d467d850219f2416c31316d110c65cc84308b6b03ec11a445f82f612341af85b508bd03ae075832484a7094c21a45b795c60e822a7c1910a9d0c3e1af8281061d138e07382430b6e201a084c56b09c60c940848309104b033418f422181ce0882193c41b064d133601584cd1745207e20e82430865204e04c88128b6f16dc085481380de01cc2a7881305e513b622d8457146511761ab82e682bb0c4c19d415b81f608ca0a6c2f90d85052e09384ed08b904360a5815b02990426086815d021120761e2881b968a0aba3a2c65f0ec209243c2432d86760c6419646e38ece1d1411d86648dab126440d46278c4e1b8c11d86d4903706145a3481987ae1e1a40bc041036d203601e880c88d70ed40d6846b078520560c2829b179610ca409c03f06560b22264c4c9009d204600b805e901f107407385cc901b089c0dc480b8486092c35a46d78d6a1b1c121861a861f1b5c56d830e899b1334027480986ee1182403c41d0865201630e8b2090070b945704801867e10ca3fec071010d1fd6392870904ea1c423f9c26f16ca04cc04445938046102c58d4007876a0f0c2c685931546151400382b08fe3102c05c820a8fd72f8415844c78b02131c0d647e18dce0a0c33847dd842a09b23e4c0b908791f1e0c08b72826b112409a4077852601da3e2c28b171d1efe1c084608f7b0a2c56f45c1837e1702131c27b04c50dce1b98b2e8b4b066c2d241c9834a0722187c49f061d172e04c85ca801f003c409434386860b823c5c36f0f15088620e82208f170c4c1a845fb8f3617ec17d878a86a304c41a847b5807605e22b3c2ff0f05153e1cc809902f1041e0c281068a5701c40ea44b983260a9221ec40b04110ec61c983950f361a741af879e87130be438b4341817602e440f42ad95f2034a0bbc0ff0ac104fe24b8b28819700d42b8400f843e2054065880f016620240bb82b10a7a205c204813f101a12dc15480250796160c00782eb0aed04fe05982a9004a2fcc40186ad1029032e40480b3055205dc15885430b42151c26d853d0a1e0e5c1ca80cb100a069c18482ad0f8e0e2418c8811102e102c09f42ad872e0e5405d80b9101e032c4024225803602120bbc023043d050e00f8b96816702cc3de8399072e0d04583851d054e05dc3df8aed0a8616842a3853d043e007c0a18319102102ce28e82a702ee1efc576853f0aae150c2d0854709b614f42af821f0166007c3e483890a56050c11282ad062210f4081810116362aec216842b024e0ec4193856d0ace13cc2bc83f9014e0e84183443d8a3a1f1410f43418a3a0a9c0bb87bf15da150c2d085470a7a087c059801f028621cc18c87bd068210f415a81770f7e087c08282150f690d061538aed0a7a157c2878bbd056a040425c41438a56136c287851d054e02cc06687c9072e0e241ca8357063e0c240658225087a069c09fc53916360ad420b8209027e050c1a0835f0a9d1f1605982b48adf2eac43b451d872e0e642b744b9881e08241568b7708421472059c397072a02cc05d83170f7908961cb83950812102c3de80cb087905de1628177087a2fb411287bd0f6a087c295842f10ae10245df4177858a202c01a81770906080425c8231037116262878bdf041512e616284b88ae302bc02e44b99016114601a80af023e0162112c2c5044910f61cb83990f8900960128570876302ec15680d10622105420b80e9085a10f45a5402587660ed4012852a85bf00640dc4025843e008c06683b3076a12e41d883af074e05a40b88b1b085a0ef4228880b05be0b1401280170f7e132c0528085010e0e0c0ac445180460ac42a185a1082e2c6c3e4839707120e6458384510b1214643ea821510391f5601182b10a7a143c05c820916d60ad2228c399072e2c1c228883e8f930e5c1cc87c9160e1f1a112c80b006a08923e7c54115860f623e2c81d160e20123dec3970732203c58388708973087c1da83b30f6a14ac21787bd0f7e070400f81050f8a003425c80508f7b11dc1c9839709061ef421a833a8f7b1f3c5f683b3058a21c43a587bd0faa02ec1da87b501fe034426c85af0a560e9c5d747d5843e008c2b847cf876a0ecc3e0880b02ee120c1188b0b0e961ef41d983b50f6a1f0440e80b90f7e1f165de85708f830e5c1cc82c28f7f0e5c1cc87d5160e1f3a3a5c0cd0e951ed61cb839910622c1c40345df80e2074a2eec0af00b112ee25d82b0843f1d2c3fe874b0fda1d2c1cc83951002087c57487f107960aac3df80030f7a11fc23b84f50fd6118c22b85dc843f1d2c3df80030f7a087c242847705ca1fc43f687fd08060aac1e583fd09ea0e5c1cc81a30bbe1f7417587b489eb13d42a282ae8f7f0e5c1ca840908161fcc06587e08ee30bac3c7474b863a087a393c3cb0b051ab60d28b92843f11fc23b8461043e1ab4452889908b62152356c6ad08aa116442846ad912e) (ReplayFast.packedGroup 6 0x2dd618982c88a1b07142868b748f6b00fc3da44a7894e1182602c0a100392fee1c0846897db01f454e40d1902e0bd45fe4001800200340684afb890211d421a44d78b42135c57d45a585aa2e221b3c3670b492f3e1a5831e979b14542ae8304978702e42058516975f212420149a390920152244c185134505be0b78488965f111459745ad84a216b242cc0a110b104260748108901f0a2440748158492205236ac2490da916ee0bd85ba906312644184b89813213f25aec35708d1154e2a98b8e84db12bc152416188f611cc0b0826c96b70ca45f14b578bbe09a23cdc7a50d3e0d743cd488d97c6223459d4ad181f61094196480583ee096a2c2c163054910ee255819b05490e8624883a0887310ec21c858487d31044402439187220fa2559c37716f1187659083b30c392aae1bb84688a9b15342bb478981d2041a3aec4af097116de24881810b6d0fa61f48bce8a030a043ae448982e21222207c25f0416140457e422f825e09a20e4c1c9155e103a116c20d045e08b423d8788805f0edc0174aa988f6118a0b0c16105492a9e0b5816302b12a961f682f09147063c06f81588b5b08342d6489f8326056244dc18f16cd226612582470cb9225e5fd830491270c3c339488d884a2e22444c2f90dd5221e250843480f301e417148838756082a43ccb4707c121d6205820a90db0ed43f5486984be2f340e542ad81720ab2432c3ed0595218e04c838c8b6b10942da47f78fee16021a2c34505c101ee03d81d28443039c5ce822090c3075c1ef8aa515f92176092827b0291052e1ae814a90b30fb416082f6904308ec5ab47ff978614e23fdc1e9036d1e560c8815889e70a2407384f28f1305ac136475d8926049c1ae8b5a840f102c12f82068e130de45bc45c3830a170a104c0bd04111a06340872504ea1c22340c27f04e21d722d6c4230461158e1da83c2819314cc2d9856909c2092417f8497064e03a45fc8ad1019200ac559455b855e2c5c5d74369843e225c4318023056222642a183690b421a0420b4559815e17e21b4c40b081220845f68886862310241884195826206541b48158869f0c4c1a74551826e1124136440f8b2a2eea14dc5ad05350e3e17882f308fa2d721c6c3ed09f90e2e04c82f6861b15642a542b98aae154208fc11f01af02bc0304059871a035c02c8391071621a415c855506020ff443242b98a92157c15c8859171a0c3442e438d81ae219406b805910c221a41c8838b07fa0c042ad857506c1035e02c87ff0ac60abc29e840f0a7a14fc25b855701ae0e3c446887506520e343fd82e705aa1e221c7c39107160ff4180438d871a0e3c3ca478987220e3c3c447fb871e1df22b1c0590ff60c342b18543055d1fee3ff839107161fec590853f0aae0c041fe831911191fee1c8838b055e14fc2ab830107fa223418d87fa8fff016444d82af0a7a150c2af8575061a0d84444831911251f661588aa9061b10241c6838f06190d861c6838b06c1103e204838d071e157c186436188aa0d8202cc05910d90b36036807309f90ae61c8838d07960b3206bc391071e0ae202cc89f07160e4402c87ff0046103c158405990da30143ec889f07220e2c05788a307fa0c042aa8557096e152429f82b1154e2aac441887900e600dc042801d01ae0162602c3910716227c2c0840f8a7e155c18083fd114508262078208980700d402e45f78bee1e0417d877a98030a44211848897ff01ec1704bfd80820b1a309c6730096184a5fdc5590a81078e04a81e2956714cc2b4832705f62e8c559857695a309145684bf9883610ca568c04b01922b4456b432781d20c9a5f9c24915ad15ce1f680558946100a029c0550002014a1b1c57306c52fbe29c840b16212f860788120807700ec1784bdf80ba00c401b82f680770b2401d84fc976300dc02e40d5870a11a2067c0d5000a033a323c2450472191a110c2430441056e212815a8a2f069c28b4b5583ae2ec23a3c29316a91cde1f883ed03f51c461228710847b08f43a38241048e1cda3a3c74704721da25e5c7a10f3a0d6c3504ba1892e0e825ccc3d9168f2b141574b1985ca2c9a33dc711168e19ea4d1c10b15a20a5a2b9c5730a811cf60118b19083119b6123866c8e77085411a46f38e7608fc32b46cf8e7a08fc32c423d8dba1bcc11e86ce91ab1b7437982490c410e2638e83890e3522fe46a81bd117d243e35c861b04921b1a463c9a3121e06f446349a3838206ec4d1414d8d8a053435f432381d20c8a5cbc8e3130606fc50e4b938dba1aec13e86728cc319843324b9186620b0a3b1c7630f052e3e0358b909607066c5814b73953a19025a9c24704821bfa5a8c02116352d2e0df84ca95d3102420b4adf95ba2ba23abc6f10dd60be437746938eae1a3c38782770e99185630a86928eaf1d5c13e82730e0d1d5e33c82710d0d149e09381250ead10c612184308a1b149c28681e08d272b7c3494b4784e609f43844b4584ee1d3a2d1c7650b461d9a3b1c2f90ef5168e17c87628803168c200461f80fe2a7a099c61f02662c1230acadf030a05fc30a47918f221e8a597c36d08c106be17d8762805f00bc0d745bb891a16ea28dc50d0a352c2e06f8b08913b083444e826c8bdf106c2f746618cc2198a57cc2750d0d2bb618787a886ab2e841aa4ae981320bca40ac49910292b8e3b387a70492))) (q (q (ReplayFast.packedGroup 6 0x290400f84cc907702940b588451076005c03e81b704de1a4c50e8a1513061bee0df86fa90ab17440978174908b211411e4851906a2102422c0f101f60cea420c0a5119a23b41e682b911f223c43a9880311e520f6078861f0e8920ce54f8a9d04b51bae37586cb0dba1bbc41986f490772a7407a833a8adf06fc2b7483984b6065c0d9483582ea2d942e84117841a085c0ba81168c8308dc11e8231041a085c0ba88ef149e252c320842f020a199a266c1c1099918760d283cd0c39206e40d83c090670784572829c868f234c17588d085730bac18282b9171d0c3612582450d290b7603982e5068e0b72169c2d305d60c32417c1c50db120a603f8a9d0c3e096a40cc4cb05661fb612582450ed11d4e22a8b988d2f02bc46b468d8faa2d420d5c1ab0e851a163a9868d0d0a09e434b404d96f60132336c66d0cad16d621280fb046608542da476d9486254c58a89ea84cf265c47b81bf14bd05be133816e8d1b09c413f868c8e9f1a043a782790ed91d4e13e828304ee1d4a0bac1750ed609e43a644638946118a0bac27f04e21d6a0b3cba700a504860b3817502411f8e03f8b7281bb037400e40bf817e0c5a3f0c07d15cd1f6e0bc808889570b5c27e42538956094a0d9c03d03651f5e12884348fa71b7437a88930ddd1f362118251110d128625081688f83093c59e455b8816156a32ec2830cb91ee658880d28d070a0c34147b591ae272c4eb89d10df7008426641178286287a087c10f022e009223dc6fb08f6221a3a5c06f01091876205861c8e8f01bc41a41438286297a37dc4a108c51aa60dc8b59153e009234ec16d02ca0562347c47b08e210d22e8c69d0ba21a3a34ec27f04fa1a922aac15502a20092005c3050aaa12dc2a4800b0b0519de350827d0ecd196e3f0827d04fe19da314c2eb17ae0c3618683048be7225c2c0443d979a10f22f0ca9d043d1746141876a8233046408881788b9f0d7c3d4456f80520ed45d4451d8226046c012448582f2021a241cb59004911fe05880ab004905de5cd817688ef0f34430446185f61baa0d7c1af0be5107e1af83590d390f160b28b4885230a4407880248763065c04b802487331bc42f386ef071622221cbc24f161505861068160872b0ccc568439386260dac09643698e7e07ba0f2c1e500f500f601e803900490b3e05c840b16420ad429e85470a86143c2a484db0b421f241058b8f0a722e0c20b80e7024a2d3c0bd848d0a52052c0af8067059d050e4a98a4d11ee050c26785471642290a0a1c1c102850d0658e853884a7108c12943118e2a0b4640c8782800300043da42c58002174210fc00111350476000811c82f3000456941778002173a0b4c001180104fe0008b66818b000456a40bf80020312059c0010e8d014600080be804b00040bc400f874a0b42000c001043d002e1d583a705a2002c15e40038756105a000cbf50622008c15880011102150c2d0816906d222144208abd063221f2000c3110046000c158853d0a9212dc012813f00020ff41df800f05d60af4452800b177e0eac168400f80a20b1443b40018002000c05981a30622009401182b10a7e163c1e0854115860a9c02882c510ee21ec1e583e907b10006188802300060ac42a384db0a7a12dc012805105a60bac00782bd02ee000209fc13f16420c4209fc13f0a7e163c00180250786000c1fe88a4827f14fc2c787c10682000c01283c5175a10bc188816906d220e418c888f017604fa1a0c53f0b1e000c012856e86170c2c20f832486230144162885717ea216c175886b090a11dc1cc800308060ff43c74051862201441a0883b02d20da41c9839706320c7419d88330fc610a42048bbf105d0146188846107620e541a08003043e07040288629099e10bc2a3858110dd0ec61ca8105043d0e563ed80030e9610bc3ed816906d20c641d887d70812196a1a0c48306230c4410f80030e9605a41b4848508fe11dc1cc83b110d620f43e9846310de115c1a082e50806216c1fe86fb0a3a1ee21a0c16906d20e4c1ca838702760c64008885e8623000c10f816906d20c643e6813f042a0d0209fc003043e008c23b847f08c60ac42a185a10a8e136c29e850f054e05a41b4848507260e54069813b070e0b94201813f10a2223c2048bd304160854414413f8a822b0c09f887d108a0f2c22b87ca827f151c26d80d30a86168429e855f004a0e4c2048abd06221aa4420813f07960ff42f085828f9b11dc23f8463004605a41b48393072a1f6c452889110aa160405d85470a82136c56180d302760e1c172888507fa2f641e5828307b114760df82eb0a391aa641e8b1b10a9196e3e98b1b0fb5120e071865a88c311dc241843480a3070400f805102861aa21d8c3b1004600843e643b18fda007c3e9416982d20d5c242847f08ee0e4c1cc840308c22f9c1d842ad855e008c15647b180462c7a1d8c393072a1e6c1d8835b06b21a92355c40b180d0d7620b83ab15e105c657c86a482d30d5c0b481710d562fac1ae47af86b21dfa3d6c0e5113d1aae23f847708c11aa601480b28d4f005c02e435d87260e5435387b10f5a0d7435446a78f5e1aac1ac86a68f5f0d6c1af87ae95f32be434740eb884203aa0b0c24d02c2227411884710b0916662508598981707dc2d84c098816115c1e684170b4e2abc2878868980f11545fbcbf70561) (ReplayFast.packedGroup 6 0x132029c0af001607dc00383f3014a1c3c0298633048a0a5a0ecc00b0805014e02981a9835223d40dd8994835307040de88c280a728740ed88e2801714c411b81f703ea001c0d4800b01fe02bc02941a98352205c2e581e2801714c40fb825b015e08dc0038297043216d410a871900161c3c319841b01d2126414c8815091214cc23881bf0a32266448c897b08161f52029c219042a11e40298471037e07620f1c71f0e1e1bf438b849903c62b9414c453184b210a411b80af00160a5e0fb81f5000e06a440b85cb0e2e18cc38782970df9002e10c82150015142600381f50a121aca14bc18503c62b9414b45098352205c0f185cb0d7d08ce30f82328a0f2d4c38982390e090f765a383dc8a0b141438982450c791416123824b0c61100e2548afb080513361ab84cc8a0704bc23f44cd8e1e192c38d44878b7e0b8a240c7ed0ca6091c33344799482254458a89e888e323b40df898c883f26140df88e487c71e6c20f86a506b61e7a138c27104fa1a221e1c20d04d10f0616682ca86ab0ed440d434b88920d521a3c6e7047e1d021a0c49115190b763f783c085a72fb423f42b98c4a1b8411d86d2846b08343e041ab8dd206ac397416795b20cea0a1c0e90da9002e0058143037e263448c897b0b2626620a1ca4114c227a42c98950801723e447688af0b26236a003c007095216fc5c8800a800f02bc0a181f50bbe2bdc005823508c603fc40b81f707e60294003817502cd08d613587f3042a085c3f1416780a6059c0df81c1131a260c10c821503b3246458a897a82cf26545f48a4080a723d446188ed037a238c10c8215115e2c5446d4007814a001c32d808316ca1d3a003c00700a6133c2a381d902ce16044c641d98b022902003c8f5118623e447688cd076a1fac1e18007000a008c2c681c5115e143c10b887511b5059e1da8166831b11e42438402828704e40fa800b102e07dc0a1825b03b216d401f8833059621941664143828602bc09c81f50016205c1f980a50572302c0c682348573056c1198b43007e01cc43182ca846b262451a88e90c3a289a0ecc73b100906360c681d903b6075c4b7861d1361076e4c1861d142907664d981d71439063646581d711c5050e0fa85de80bf00dc02f413988e62f6a08bc20d0469002e0fb81f50286100c23e85df0016045c42488351499045e057800b0286100c0fa85df016211f42e581f707e602944248139031a076c2408afb022d0636052818d057224220c6c84915c2020c28241399092177c24380a50d2e1ed44eb81bf12f206dc01e88551379002e0a1840303ea177c05880af090e11f424085cb03ee0fcc0528849031a002c0ec83cd03ae23bc51d8a4f004216043a9856f0a7a29244c78549100606d40db8a470fae005c00c803d170e0544320833d042a09ac09c41d98bbe121c46889c1004215bc4b981b7007a21544db400b87e607d40fb85cb0286100c05780b1031a21242ef848708fa1204052800b03b2075c16981b5036e1f5c00b803d05ba200c1718b81069613345b4824f06750b76314802b147a206416e8219042a14c2169c1d7079a18a4169807310062b841718135068206fc417846a868326644c6875313250b4e4c8861d147907661f981f503ee172c0a18403015e02c40c6800b005621242ef84870902029416981a9036a06dc3eb803d10aa26d44df81d90be62064283850305da26bc28c850b07c6086410a87330e6a24944d384110fa90b4e05281f503ee050c20185df015e0fcc2e580b1031a002c424862905a6200c5708b8101061bac2e881bf12e10b4e4ba861d1385002e1d985df0016075c2ef884080170294169800b068e175a169c84915c2020c2e888cc831b177c0c689cf03ae292a0c6c8490bbe121c052818d036e00f442a89bb148229841e682b90ea629444018a5a831b2124052818d079a075c1698803148229843a98a5a85a70ae4528418d814a25dc16989d315c2020c2e889ba828707dc0fa83f3091611cc23884a3095212b40578341028606342ef8215105229320c6c143120e29f451581c10319050e2ef868d0285063636e86ef0dea063413f85088d1b029408b81db84320854135817503b6290c52f89eb14c6254c2838021081614642b7868c822f00ac41c86fb022e219a37dc23d036a289c37d8988907329dc40c8a348287177c0a1821511ee20a61358174828723a411e8867041a085c0ba81428a0b174447b4341815e12b425484a308e211cc0fb81f507e6177c1a085050c82086410a826b02ea26dc51d8a4f129627841e68b150ea603fc524825b15a20cea320c0a5105222740ba8a4b142e20f43204829847a06d45148a23130e1876010856e8a0b23440eb88ee80170aa446983470796002a1a0c3f303ea07dc2e5847308e211e425184a9095a02bc26685df0162122c052883b043208541358175068214140bc847f0c5214c41718803179d14c615489b913c6253452a861d147914160158237014a20e4419882900e61d8414c85310a0a076415c8a3d169626421a0ca411376254453089e900420f341a082b90ea604ec5288b1914b520e60b58227107120ee1548219042a09ac0ba88ed119a22bc47a88f90c3a236a266c5df014a214441d847f099a215416ec9af144228541e682b90ea6286416e8a1a899b00ac11e881910ce083410b81751292)) (q (ReplayFast.packedGroup 6 0xd4a24fc6470de50fa60eb8c08862b0dbc18a43e5854e0fa21b8c4230fad0c5e1b8859882b305640958131062d09c6138867a8443127c1f841ed894a202203ac1ed00e90236046822081430bd440b80a0813b027417b437f803a027425540db82a6036a050c2f3014206da0b8c329160d045e0b8811706fe097413d817085031d9c3d482810d410e863d487a505f21e4a1b4c5e70de20bfc377434b87ca162a04ec09d1809093e5478782839f21fc1934117822e1daa0abcb2d15360fc2087c24f01ad03be123861681db09dc141875a808703b419c804281db043c02180e10086043c58781cf01de010c0878157161203b4003849903f211d41b440ef821e03bc021427184e22d14348427597ca130c09b834a831b0f341e589b8821f010c13a818d000e1d2c042806d021d09d613a804302722cec136823c84eb010c13686e5000e0fcc57b82750d262ac41374275972e16f2108c023004222ba077c0ef1615073e136804282cb073c0b28610839f09f432e40c7818e1b5a0bac1750e1e1c1c13a8720809b17440264043808608440e7432d88aa15f2108c0430a1612c40fc41cf800e2ccc045418b800e022a021c403008505ce2768a3908b228c20b2c27f0c31028e33c827b0e0d026e0c583a0808704e457b84af03f20fbc19d815b000e026c072821b0086028c0f7816d02ca05cc519832d02b1010e07280710ffa0754589838304220c7c02181ce895f04e400384af097216fc042808b01260b1c03982e70b0a0cb20d7c1af0ec906ee45f81c1037625da2e5c74f0fe9036e06d814f000200722deca1d11c628544c1802110d90c5618a83508137001c5588085013607ba1b4c7fd06d116ee3ae84988b6b09dc3af4593850609e4345424184821af22bec7cf056115ce4748989037e28d2130c2610acb1d9412387a284c309840d743c1953603ec1e08a9e8a631bc41eb86f48a1712b459b426d833209b2284c1b103f1141e0df89888a0b18e431b863a84831c8c1258634818f031c31e82410c590f1e1fe83c687e30fc4051c0a303dd11862f384610ddd107e20f8a248a0710ec0fc400d801a0ad224bcb2d03f911b601080231159117e0fc81ff015607ba200c0c304250e1e038808886830f5c0c3849706be16ec141845f068215f4217846d080107ee17c8644817f0e1c05f831e83f307ec0fc44cd95fe0bd2254c769077e1d9a09ac2810269128e2b0836885fb128c30482fd0f6d128e17c82ff0c09126624c81fe83f7001c0fd449f97fe0bd224ccb3703f101562e8805487630ae431382f90761031e405823f0e09030e06180c680f30b9c17b807889131aec38f83bf0e39120632a865905f2195a0b4c16903710136026870e88d715445ff44678c6a1c4435e44358aa20b8a212c7630f010ec631186d104761b7a1c8cb6d0d3d0dfe140874c861f1ba43c283bf0f050b4e24088d4830306042de429385260ec214fc28b072108861448220853706fc235429783c61c4a147c505121d09861238b6083eb2f442b2820883c307d40f0425b896a2e7a128cbc907b507de124867083eb19b4122824b0ee5078637086f904921892063c0c70049076e254843483870d7c3c3413582fe124c14d411784e61d6a021c0f50652010a02ac6790e421c6c187870e80a701f400e400b826a18c2003c00703ee002c02986b900aa045c0f086c903b6070a08bc00703ee014c35c800b0c3607d436481c3000e07dc02986b903ea1b241bf86c3093e061408b829f17e608dc23d86c6822f014c00381f50d920dfc36181f70d72061402a85370a5e15fc2858509022e03a4360815b04a2096c36341f580aa001c0fb80530d7207d4005828104ea19bc35b812f041a2d5a02ac053000e002c0fb86b900aa078436482970385078614082750cde1adc147812f05a50156029800700aa078459186c883c3001c0fb80530d72002c14087c70cdd015602980070d6a186c07381f70d7208ec0c2800b0d862b5c29b852f0a16015408b81c38cde09cc35b844708c5045e00381f500a61acc00585730d7e07843e281c304c221ca02ac00700a61b0c35a861b03ee1ae411d800b0d920a0402a866e80a7014c19b8116872f05fc14f425b96ba2e820edc0f1015e0e5a08bc1f7000e1c3c4d1800b000e01340ed8053032e002c00381f7015e037c5f68ab50a0e045c394878d04ea140c38541178c960d5c16c811683c719fc140872c83b70ce4029411781061a0202ac1170c95014e00381f70e1e014c5918007001601343e3805383ee001c029850500aa07dc14b8615000e076c00540558e360154325405380a6100a0edc135048a096c56b85370afe1c842de867880ab0d5c251805508fa119a08bc00b06ae076a029c1f7000e1c3c0f1832f00a607dc0f1800b000e07d414b89a3046e045c325825b8cfa1ca208bc25b022e20b41f1411784b603ec2128817022e1a4a14bc00701061c520f1c00b000e078c14b87c700990a5e2568bae83c7014c19d41db8322020c07282d90d0107660748af280a7014c00383350e3504d631f82810c1d014e0fb80070e1e001c0fb839b046e133400581f50c961c5404184690d2604d41f1404d8e420a0433c400b800e1aec0298197015e0764005800703ee013428380e317c1013600580af00a603fc0fa80a511c6287450a81bf0042260c40b8a170056) (ReplayFast.packedGroup 6 0x160429e85430b060ed41d989191296203401c8a9b0aaa09342d083af0816105c5c18453089a10ac1de858709ca14bc08682990ce103d64a482a708a224641da86ad0a7a0aba02bc219012a00c410a87df124a24844938457034e102c15380f5115202bc08c8451010a244c11783b500ae24a41e5810f897e0eb202bc10f158e02bc172869d09da0bcc09882a105c6121c02b81fc81eb086401882151242102c0d3892508ae249c04a802101ea301c0ee892b0292053615383d30b0214f42a185830b420b0a0a4c0210fbe0a6c489880d0072155458c8929079615f207ac219124e008404a80f5037e052405281fd07e621b20a4c029169503d610c891303f209340da409592a2075c496403391da075c46740259176237c15689028037006c1508007004a2b641c4402580360a840cd828d04ae02ac03f8033004a03d40b340338036020c05781f10542095c12681b504320534091803305ce0d5c56c838100aa001c330879107220e840bd82830292099c27383d70af62e843d0403380fe0b945e782e280371c54003801b00660b4200dc14d03e2066c02a828d012a005c00d881100e2014c0bc806f0366099c1138698812b053411b81f1000e0a341b3847f049a03d404a422784ee1d5410a82688367089c0d9436781120a840038151164a10920d5c2830b6d05360a6819b00aa001c31086f10dd206ac041837b06ce19cc29886f50dda05ec141848f029506ae0038756829b0a84003814d15b21af204ac7830ef61cbc3a181ab0efa02543de851b16ed0bde03e814f153e11fa136c0b90816103a0b3c05502cd03163c680c4807300e43fd41898556062203cc16d00f105960c887e080170594005421f892a123c3d541e585f21ce2030c7af0f0d00ce1d18424806325b44b583fd0066258c4ad8061006222f4136891f01a2028410f4033806625b4030896b07fa1c72019c96d12b600c445e896b04da247c0f28033126109b601480210b0206fc1da853d10da132c5be87f715460fec0c184310b81087e3b8895c80c325b410f8931079a256c01888bd00420fcc030421f806222f44b583f30182247c14d81dd0bbd078e56e836f011100c64b5896d07fa00c44b585710de200d448f81bd128e02bc0f181fe80c32edc019c1d712a900c60038c030ae200cc01886a700ba018413682f3043e024a136c00700c2078c0f9826c85930b2417b451f86ea0cea007c549096e00ac175800f057914760728085063a01cc173808a83ef07dc33a44cd93d611544f342f383fe07e41f781ee82e705cc5108a1b08aa287a178c1450f6101d6178807505e512061e68acd17751106220824504961d42220c651048e1932163c055000e1202136c26d03f90a1e1fe83e084070a1c0d3820316d610742c1851f088211ba0e4c0af1761037e0e480df000e284c26689dd015e030450888e1135a07041fe86c503ae27b20e4c0df014a13344ee898113f628440de80af1766238206fc2c70392284c266882b03fe27ec25c819313da086c54980df029e14ac16289ad11c2075c2c242c7899a277441580850e9601b450882c70382147447042c78392284c50881fd010a01cc501809305ea0ff437b82eb058e27fa0e4c4cd0392086a28ec51d0b91072607289ed1426133455889ad03ae072413685c911c227ec2c2c0210b31072650989ed156226b40eb808500e6280c1f985850391016e01b805a801b003415944cd93f6284426688e1043224ec00f89ed142616640eb89ad0bbe03040ee84c71301166650889fb097616041e6853d135a2a8c2ef80c103ba06b44c044cd942620ac4f684cd03ae26b4282c0710a562c4c0578085022304bc27681550aaa044416244ed9146035a266ca1313f628444f6882b043202bc266854115860464043850509da2832282c2e517b2280a276c45b0965046608c85c6899b2c8449d44b387fa21e2254c8df11b6115c4704479803e109e20580b90f710f460c2841b04922f1a064c0c917e50de63d0864b0ecd072e1e681ca86731444289850f15860eb42d383d905870ee4209421f83aa074c39f821e85270cac07e41ed8e3a17b417f871a80bb006402e41e384aa01820cbca7b14da25644fc89cb05560f4412f8bc282df078c3bc82830d29055e1bc8aa682431d9c350879d0a021ea207ec03f01f9045600f856e81db0154003850481c31a4c026844703d902b633986a3077e1a8202bc4cd02ad0076020801c80ab03843c680ad00aa015c28e40e180aa01f40cb80e106662fb45b9825502b205441494055815e0152071c473155101560718055032e2ad202ac0af00a902fe1ef8ac5164101560cb8333066e038c02a87e3078a04843728bb5112a21c410d80711026084c58080be80ab038c19c8337066608dc08a8255042a109c0cb80ff000e1e340fc847f09da2fec25980ed165a01543e984790eda130c25483fd15da0e42076c1f905860fc439b816f0a55028e05180ed0d4a09e434340a381461c822c9c78d0a39130e37784c30f450fc65f183f1058512be25786ee83c7078c13f827d0d61162e3c680248b0b07740fc44ed8f1a1f6a268c12d03a9130e1df87a085270a4c0fc44af8dda0d6c33944ab883a17ba13ac5930b6a1ac205fc275017d12160458155090907361e881cc82b3056418f4189854e0aa453240a983121344054435388fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c0f885de8267085406f8005017204442c0853d0a1e0744102821d15462a6c4d281bf035a1bd436c81dd0265074609d825d04ee09cc12f89db156207440f8870e838f16042a08ac30a7a143c1fe81c5838a15f41f083ab04ee082a0e2c28304f6220c25d419787fa062622b8003800615f2088c13b023e001410a8015028a044453a8a7914f6241417283fd003e29bc0c489a101420344534878f15ee0304231826b014506261fe813b0ade0ed40df80a517562ac42c68591139a2abc5618b548223001409d8015028a047c10a811113ea27dc46e89f905ca0ff422b89f107960f642ca859d0b2e12dc2a4855d0b1e2e944f7818905d22ff44be81bf0ac506265c78305135202945584111800a04ec00a8145042a08640e2811114e629dc4cf82e501a2299c1d980c1032d044609d8015038a00140a28457031229c44ce82e514d6044406089c8831304ec00a8457000a069c2058189074a0ea40f341898276005422b840b038a04ec00a818900e60b9423483fd0f52001c0424189800a02e411181c705560624068899a84470f2c55680c11335071e0d381c683ab047c47f89031202231417283fd08ae034447e88fb03120f2c1d981d4838b102c0d38005028a047c0e288ff1206240417283fd08ae0ed447e82ab079607562c1859507b1071620580050172051409d82150432007c01481c514e629dc17283b5037e065c0388ab10b12029426441c5800a051422b81c514e20b945358111139201c40ea825d09f107161da81bf0389071e28b82771595071622b83fd175616342c8850f15861fc413b83e0802b047c002821511da277c5218a451482007c1fe8015131a11c414d856f0ac602942c68ab10a1e26d435d81c50fe100565208a4307fa291410a89df0816001405c811f11da007c00a8a3b17fa088c06882d7014a021200ac3fd034e0aa401583b3018226d41e6848109ee145c0e3801484472a6c5fe821d05d210f2103c3af0bf900260d38bef084e102c004801f082e240c47e89010b420fa41e588cf075a0ed406088c4817f047c0028215046e02fc47b8a4314be294c42689eb109e007c1538b21162a0b3c0d380b908162efc29e8101012203d4216842b1546143c277844f053e1f2428c81ad044502fe1ab8469023e001410a8455040e236c4ef89e313d2007c1e5832d017e1cf41f983bf0a61081e22a835708d200140d3840b1592169c2d785ab0a8a2b0c5908a41147a0aac1e585a90b060f641f983bb0a61079e19c84170fe216ac13b8bc0839b012c33141b38f6229ca0d2c4f30b72207a0a6c17f1789052622b835c82330fa41368a6c811302e42058bd480af27340eb8a7a8073233c15688c8806b184c2f24005843200c400282151272102c01a825901ae22ec2148b5112b100d600282190062085408f893912a61fe44b488bb0816256401a8967007225841728089017a06fc406891c80730084158853d0a8e2abc5518039099e087402b891d037e00a443681ad1582013a05ec74708fe1212044c969061e254c49c800715ee1ff4135892f04be1b6a02bc0c1036a24bc0ee825f00d6073201cc50f15461704103891d018224ba01ac45901e9001605e8089000a0864018803508ae00e410a81490232302402b4119924204644944149842a1d1c3928b050a5502f65fd80bc8233102c22b8aa10b51015e10c8031006a115c01c821500ae24da087caaf0a1e043a088c25f08ed02f60028219006200d422b8039042a04441ef85950b3a2abc2878545023224dc4ab810f125a160405e411980720864018803508ae085408c840b00ad04661ef859b0b4217542e98acb08260ef4364411187960f344af892907fa01c42ef852b0e56001c59b8a930109043e20588688113022400282e68113086401a803908d200c422b8724806f01cc10c808701122a543ca400580e60864018803508ae00e410a803705ca001402b840b082e16ac561828680af12cc49a40058432085449b8219006200d422b840b07d2105c2d38965125a255c60380050b1100de01a82190062085404a8037125a0fa449b403787fa085404a803500720864018803712420f341ee8934806f115c20584170b562b0c1f04035807208640188215006a00dc4a6895100ae2522086c251082d0256235852a80af24cc2058211180e253c17284bb079a2b7449285510a5500de01a821900720f2c4a48951042212ea01ac219006208542b88017006e00d44a4894b12320edc15389330816069c27a83cb079a253449285df0a562cb421a40398432015c4a8821900ae1f9c01c80950a0a22ba04ac0c11232177c0ee83fd0535015e01c82190062085422b878d0182025448d89350bbe102c0ee89570a56015c45881ad097e13ea04ac03901821e3410c8031042a025420589150bbe077449b852b00ae131c4554095807203043c682190062115c10a8095122a177c0d181dd126e14ac02b88ab029a0a6a07ac417162e160204ac21900620254010845717ed025601c8095017b1e3410c85051171025601c80c10f1a0864018845700e2075402b88a7076a025405e83cb11662e3445b8ac9162e0aba05ec1a7054e043a04ac031116a105c05e85890b4d015e2ef81e7015e04445584039843200c410a8237012a015c0d281d7079a1fa43f2894912661f9c153840b01ea22bc1088c07129e) (ReplayFast.packedGroup 6 0x14004891111ee009446b825f0fe214542a28b211205009608f8009002a085410c802502760e1a004c11f001223e400887d1000a08dc4768b210a7a151c2a1853f09b6168401c4009800a015c008840b08ae019400a811f001204ec0a2803311fd01960118bf680670e1c467803304da2c6447e400980ae004400282ad08ae004400a811f000a08541f488cf012a002202bc0050022005408f890500ca04ec0a2890d070e2364590853d0a822abc5618b5500ad0196156890480af2c644854011842a001400a801108d2037c050823700ae037c4fa806513bd015e0488a0900ae27a2048c0230562150c2d08111099a0242050c9eb1416019622c87868023085403289f9042a037c032801513be115c002811f11ba007c4fb83fd063227cc008813b01410196002821501be008c00a8065017610243d88bf7017e27ac1418714817f037c20480bb00461ec45fb813b08ae27a41fe80a183161e0a048c3fd0005019610a80650632281a032c005042a037c032831913c9019659085430b42008c22b8417075615f418c83fd1409015e22b873d00462c842a185a1082e0eac2be8495080a101c2ba836107fa0fdc41188008073102c20b844d1706123428787c9083a2c5407382ad02f61fc40928089054e013c47a80390216099426e82070d59013e1568b1502f6143c3f881250f92102c05c81a700460a9c01c8265079a160c01381a5075e203a013c02700ca12d201cc41d0512039c05c81a700460a9c29285290a4614642d9815f0b3e1f5440f8091075e0fd41e481df07d500d64cc83fd026900b60508170802b047c0278015120a00b4027801514f100b6016804f002a2fec01c8a4514f6116c1fe8a75006a020c1be80570bf20b94595405795ee00540278a45042a037c0a887dd0a56273402b8b94806b1a84003803504aa013201cc015009e291439086f500ae06fc06089a0802b013c05f80e1002a00e422a8383147d005602780148073013c05f821513be001401c801f005a109a05fc0e108ae013c01c80bf005a001410a83fd026604f41f081d71352177c06081dd053625f209ec005005a02fc070803908ae04f42cb858f0b3616842ce84d906ae2b2423480cf074e1a945d580830096180a09ec59b0b42167426c8595096e013c10a80050072007c01680bf01c2115c008813313e627d417289f1174a27bc067841901fe10a4194851e8267115c23c4039823e013c05f80e111da115c1fe8215000a00b401c81330b2a0d5c46e840b034e0b940ea88fd076a0aac393413387b20f2c17288fc8073237420580b905ce23fc0398ac907d2169c2c4803881c30384225804f005a047c00282151486240c4fc8459003e02e40d9838301a6134c28787f104ba028a070c04f005a047c0028215120611e44fc40bf809e29dc027811f1202001400f804f005a08544fb842708ae2902027c02d000a085411b8023017e2c842a3854309b6168429c8059009e27a4507882308ae105c20c8003080e101424a843307ee0cfa027c215000a02fc0168b210a8e136c29c80590046034c05b80b5019e2aec2a185a10a7a12dc08f80e111be209c5038103009e25fc5ad89fd057e2f5c17684ef0ad22dc41928405082903860708005017e044659085411586150c2d08457082e0eac3e540e1800a02fc0168b210a8e136c29c80231576150c2d0821513d627941fe80030632133205fc005005a085415680de811b075c12f806b039500b6002813b022200b40468a6115162c840a2853d0a822a1c5578ac305ca2a0c5aa89d91562177c0f88bfb009902360168237042a0014088802302762c842a185410b422b0c04689e9141e051422b8149141209f40eb800305ca26ac1f98ab10bbe0bd40f880e10b45023659085430b42151c26d853d0a1e02e420587c90fe202245c182b5082e297c246817b08aa201c274885c805b08dc10a8005023e04440168b210a7a151c2a1850f09b6168404688f71222022446f408d9642150456185430b4214f4287802307fa023406f88f901720712046c3fd0046000c22a84a9162a1f243f8817b01ce042c26f885c805b001408880230b0214f42a38543096e143c26d85a1026601640168145027a0504044804f032e085450582e514022e944fe80d112fd013e2c08547099e14f455183b5037e00a40d685c1103a2dfc046804e805b044410c8215000a04cc02c85810a86168429e850f0a8e008c153818d13d621343b680b90f921fc42058b8302f6040412e8125082e10ac216843f0b6e171405f81c707f20ee457f85cd040600b44de41c780b2160429f8557004604d418083070faa023c5ce418d822208dc09983fd0b0214fc2ab818d014a001c2f9830705d20e6c5fd801b074211541bc418d82760014088813307fa071c2c0853f0aae008c558808500e601b4173818d0afa114c0e881fd05ea07320e8c38d039b0dd41b585fb0a022ca40d7830704aa07320e3c6f1000e0214039806d05ce0e341ba8460826704442c0853f0aae001409d813306ae051423482e714c601cc1fe8085014a001c2e78306826704442c0853d096e0014011813314ba298c17283fd14aa2e9452780d1133204d60df886c8267001410a80df017204442c0853d0a1e12dc5578237004604ec0e38a8905ca2a145d28a7f03a2082c2068133026a0a0c57e89db1562)) (q (ReplayFast.packedGroup 6 0x169433081110b460e7c00a84290712020c124839115ae09f429b84eb00aa0cec0ae8393006a20940a34051888a17e45af87be802b21242d283170f210026030811300aa0144222807101221d84004823b0e8a01ac3a140098226001c1cd835700c2014400a869901221d843c18071005a0024299856910920e2c15b80dd019a0c7c184831306461df206ec061073600b4089805106ae005403880070d3202443b0884917120b6c1c58783001214cc27087890efa0c4c16080dd063d02460028b0280d721242504051802a070c34c4015873600b4089801507160d5c030813108fa0c5438a809100a603dc1a883090f1611d43a1877d01d615b429680d50f0e0a743b08005097100561ab839b005a0184089809900a20e7400a405189fa11f45984015800e1e0c0c8813100020adc016809105b60bbc035805317c61df418a80f3086e1d0c0288b4108421cbc2b5801480d702640354113873600b412783ed022504665f1804282270b34043406180c21dfc1ad80d50d310446222836d094d043e1008026821b00b41c5824e8217108c5a1407788861e9a038c0550cbd014617083450692134403b403182de0a5a012c945128624fc0128923006224f422b81d7096500964a2893f07fa01c40608917021602bc563808502762c4c2958031025e1784028805f127a0554012845712820b9c5f882af067a0d8a085c8ad08da04d2031cba505d6154c2a540418082018a081c03900390406080820f046e1d740fc83ef0e7e14ac0f7822b03622dbc0ed80810e89040611b80fd800e147410d40f9913218ac12486e681eb127c15c405782a201f454f805681c3005c2848b4280b32cfc070401580b20052078c0591001038602c84f081bf016426240db80b211ba01ec03d037100a6078802881a728c41fe8a2e81971a3c0b440c38bbe075c0dd40bf80aa001c3678055000e091411c8648817b05440bb40b982d6044c02840a18f1a0bda04ac78d080102463c6854e811b1e3424240898f1a036a03dc78d0aa901d63c680c280d71e340b2403d8f1a00f2031c78d0d51015e3c6847e80031e3400040518f1a0b12024c78d02f100e63c68050806f020c374403582462adc2934033830a2082016c425000e17da014c78d031e120a013c00504350096596807b00e9007e4a4801f115e032c48c8951076a007c457811f006224f421781bd1039007e01082b10a7e163c4a88953000a00c449e842f03820f1a00dc5a505aa2f7200ac28b0695004e22a84188023170c0834009893a0e5a002c0110036102c01380050012007c00a802508ae00cc01480650026109c20b813b0b4e0e1c287855f138e1fc413b83fd021a2ab456e807306860cf455c89c48027115c20581d704be0f343f8810f0a2216542d380f907b6104c0e583b900262f0a014c02d005100ce22b8145084d00b6013801b004a115c008840b00ca0012014c0270036009422b80110816001401487f10a1e00ca014c0270022097412f852b1391009600d8011002a0014016802500c600a43f8851509b21ffa014c0110036102c013800500ca09ec1564025803600140138009003e004405c81a7006a00dc01480390a1e1f243f8821d04be00944e88a9b12f100e629e8b20806f0a9c05c81a7096a12f426985a70a26022201ac2a70056096a016c0050036004401a87f10a1e009c0048015005900d6013801104ba097c29589ca805b102c00f80b909a6169c069841702760514141838714e6272c58c81188037006c0138009000a004405c81a7002a08540168a85055600d453d803702760e1c4ed825f00d600e43a38268807304ec00f827104aa1b6c327804904b500de00d805714f500d600d8027000a004405c8a89028a1ec453d402d80e600540f180368037006c0138009000a004405c8015042a1ff43c68087011601bc036813b045e047401687b1139900b60eb825f0bd618bc02586b6803702940028009003e005400d802d0f1a29e405883fd0ade268440680410fb62d6423f402d800a004405c802d02761ec2016c005002202e401382f1001200541c38035006e27540168a80806b006c02a801501621e345da88950fb62c6419580fd0596093439b8b888037001c00a82150f1a0c444248469071602f43a3801b101a2c14295845e805b160427f808c804f009c5308a45001200542c0853d096e00b45278bd705d22b845d28a54805b009c5318009148a2984002801f006a009c0048a450b0214f428788530022005454d880d043a02f41048037005a2962013c039109a213c008840b000a002400f80b9034e005452182a714be03d42c082ad162a2efc246853d0276040c080842b0a1e0e1c3f8843f137a049401385cd079e0ebc1f24039807204ec008840b00120054002804f14822c9c00a8095079a1e340028009003e004405c81a7147a02444c6880d011602c43ed404f8816007c603804f108e1f6418c8842812b0e1c4da404f8816007c5fb8b21177e114c226853d009e14fa01cc01108160014004801f0172069c01c83cd00ae29041fe80d3012a134c5c28a3a812b0014004801f002202e408f8aef01a6087426a8a9b0b1e2634238856281230aac03584c080af004415680048073004400282ad000a002400f80110172034c269850f0fe2097429589b48067169c20b402584ba14aa004c011023e) (ReplayFast.packedGroup 6 0x543b3801900660cdc3324019803217fc041878280330cd43d380150ece0cdc33280170a6a1ea42ec85db00b206145e285330b6615a4270852d166a012c04f40158e1200443ce86a100c22acc3d44011802a00443d484a5165d004601a8015065e1e5c1b28019066a004402f8766802319943d3848d01d2092401f8010803300d4332801900661d9a01ac3370029006602d8015802a00d43d040158bfe01743b380190f520e8c00a405d82221ea402e805b00ba04440338123026e028c024406782220174034836b0f5201ac3c786a103e21cc403f871d03a61434033875880d70b541a985a480d31ea435087a106be124402a866502f607c418885df0b8a2f943ac4067889209ba02ec13106de1eb200cc5ff00aa1994019819102620dbc5f5400980121e8200ac7a106da1114088876708ca006400a8378806b02942b3836b0069016e35080610f3a0d945bc4033830a124c225829505022a5c29b857f0d42016c3508501052a112c090818509260a0454b852f0a4214cc2d985190ad2138429685d90bb60cbc1b28797066a1e9c0368143013e2dc40258309006604b40fa82630eb1016e0c087a080b30cbc3cb404f80aa03d400383b1058e02fc11f81e4805f02bc5138a35131223a40df802e80931e8435085b70f51011638182f90e0100ee19a805c805f02bc05288e917662622011c817012e2bac058810300760122009c0e30461003e1fe8354801b2904007851d14c2007c01188f51642151c26d800f1096004c50e8bbd020a02dc05a80cf001a04ec0be80a70116021422e80588027004c47a40238046047c50e4023803e01140178a57046e290459085411586008c52f8a5b1482003c603845508d20eac1ec83f303fe07f457a8b8b165a0bf2022c01f005e0c6452b402f811a011447a8a411642150c2d0853d1546008c05d8409001e0ad426b87c301fe090c2b08995005e016c5254045817629040098bbd1439004e52f8a41009e08544f4400f8026297c0078a4100aa197c002806b143a296c082831d003d003e009800f1482011405e400f801e004e05788f4801f297c022801301a2003a009c045001e01dc1728a5a801f290447a8021056214f425b80a5149600ac265809d001e0ba41c58b2d036a0aec23a832106e2059a007ca41014a23d401582b309960084158853f0aae150c2d0853d096e212c041801314b62c6452882eb001e0c0c34d82bb00d2019c0c380e900b1004e0028a1d14c2092c009407780ee2ff205ec8f5014a26545d9809d835202360028a1c80ef0d5c04182e7148223d401082b10a7e155c05282e905aa0c0c1cd846907c501ae01080550cbe001450e8105003e085c53086ab13d1018e046830d03ed018622582950e3a0a0c03085ff00aa20fc3328335062205ec031814a80c304ec052806080c7087c035848d0ed2018c3d3406b8ed6018c3d44017802e2b8a02ec2d300aa07fc00bc00700320b4c11e823702722cf410781f90a16005c0d7806b0ec1006611e8237017a0b4c02a8077018a2d8c1f6878500ba006442c8bdf0232027202ec05516c60fb4064805d01b2083c1e28abf0591032602a806b16c5031605e82d300aa01dc11e8237048e1bbc23086e9066603144468118818b031436c8b2d154a1b2c16a86ed02521aea062c139046901de03b824706d102f619b82d281730cbc3cc4053965a06d2004c0090d9900e620c85a70b5e12dc2a282bd0562299a000c51d007207e404b80008073147405580388003054c0a780010b16031419583f08073064c01c814f0002014c28e40a9800e1c74357827d0eed02160398084813f01ec59a802b09260a145fc832707a2106c5d183b3082216342c784b70b0610e42bb83e701b5026e0f48291007901de03b8600811b1844077860c81030d6404d407b830a073c5e24017802e06c45a140718786045a036c7a704921d9a019c24901ce20c40198b6b022a041a031c709000e0186258808a80bf064c0988bea807f03340ca4029800e001401f875d00be00a4043806d0ffa2ee428e82f308d2009c0dc8229011900a6003805f010e01b43fe8bb9000a100c01f875d0a3a0fcc57b8b6500c212b417981b90052171c19d80fb011a04042e58a15143e286c510846d00e10186003803f000a16ea02fc0050806268c03180070a3a009c1f7803f01022d34002875d0272126457b848b00be010c0608b6500c20b7c109406181c22dba02fc00500c2017c0c78177039202f403cc13100f1017e02285dd161a017c2518b2d013e038403d85b105ce05cc5f8878b015218242fa860b0bc617a425585f10c0e14ec0848536815302a417d80b90cd502a63ba87b7011e02a205cc2fb0ede1eec06487b280c700fc002875d03f100fe0028007012602143a5806d00c607cc0db80430b2600fa031c9a3000e02140368073044a022c049806b0e962ac400280fd03f20bcc1f781b90456083405981db022e0b9c28583570342046c5fe846100c6098450e40638172238c50c89af00c6285a05cc1c10aca23bc47886cd111501c63a983ab180d01ae1f6837e80c3058c05c4051804204d201fc0af0b9100ee01f83c0806b17e416a838f006a11f41b9834d01262dd201ac2d5153200ec0b6834e802b005400483571672001c004839b07420d7c0418390802b11141ab8009159e0e6c02880551092))) (q (q (ReplayFast.packedGroup 5 0x154003816104ea092c330401380aa2c0c00c85b100c6187c13b8013041a1102010c01f015e01540d4802100462c0c14785b100c608b413b84408047008400f80af03520154005819b054a11cc01180c704660902011c01f015e06a4010800b03e2030c463400b802e0154003828f00620784571806300160d0407c4021803e02bc0d4805508f610ec0058117048a08fc11683470d061bfa00fc01f005611ec21d804d1521007e0118033003e00841fe85068043008c057841f0066007c010802f146a0ac41ff83f70a86168441b8a3708ae2ba4516831b004a1cf40328405080e03c2019c023015e107c0178035004200cc51a82b10a8616840c48a36806b02bc01180070e3a107c01788e903ae232c1c385df11d607c422b8bfb015100ce057841f005e0294010856f13120ac42a185a10312262a017c0af0022260c0068a9100a1008e017802300562a441fe81d7018226ca015c0070011008e0038009005e28e405788e9144e008451a8a1f002e001c1df83bb004628ac26180ad00560be4141803880472a6c40b802303e2009c106870c805f001c0178489146900be003871d003e2a441fe8a250182008415889b30a820f345618af1146d007e05788e707fa23a200ec245047201540fd80be803301543a24017802e02ac003800915ea06745488019010614d41888175003a0304017401d833a08bc09f821702ad0066026869306f6111c1c387f2802f2bd401d401581ae00a419b8559015e2ec424b4011800a238c476800d0022236c2ad88f88023085c47b88f9000a238c006842f001a0ff400f88ed04222efc1d382dc80130024234871d002e1a843d48283002a1e84248801116521e7200bc783002e03543d4401781061c7400a87a100221e7400b8193001217fc07282d90eb2020413c85790a42043a00bc1ff0ece00543d08011002e2f2c38e86770d99005e00a87a100221e74041802d15be01f438e8017025604bc00e8759044204a43984017802a020c03e8011005a2b7c04487950013005400b87a90032015433280350ece00cc1c1800904fe1c7201ac019002a00443ce8005006a049c3508383097200b456e8475171100d600a80170e3a00d41c18782806b1ea435082830091006600a824f00221e741c186a1024e00543d080170f5206ac38e401787020e143508357002a1e84127801701221d9a00bc055052a1b343258273046e1b8c3ac80e31141005601a87a906ee00d43d484a5164a17fc19a87a700321a8400a8767006a0cdc00b814d0a6616cc2b484e10a5e19940bf80110f3a049c56d8285065e1e5c07483d100f62cd41858bf901be011c047854c806b) (ReplayFast.packedGroup 4 0x3c157854300461684012846d0e3a23ac00183d507c900865fd89a315560082017c0ff01ad00b637a804b000d00060008084805700040f6402380021472010c001049d007e0008368803b00045dc401b8002024a00cc0010e95005e000808680270004045400d800207fa005c00103f9001e3018001800a005c00086ef002e000400386f1001619cc006805509361d5c009801916521bb4198815d06d6006a00cc0010d76002c339828317262c0c37a40138002001c37880170eae002c006807f00aa029419d8afb07322e242d28be305ca12bc08580d30876190a006c0010dd1002e01b800180160644000800d02b6028402b8158801b002c00b800d0132004a006c00b032201f4020800c8027020c01640018002002c006c191002e001c041802d021a11d415287368003002c0c88055000202ac0138075012a0a4c09f400b802e001c00f802100161c740068a9b00a603b411f8044801b004c005801f015e015400c81f10f9a003408b85ad0c3e119a00cc5030027002c00f80af00aa0a3c0638b0302c2028c006400b815e007c005800d801a0704008400b8042007c00b800b0876004c3e686850b5a05ac06080708027015407a8a9b00a60074027400b8042007c009800b03e206d400f80210026002c0cd82a508ea07c440b838b002e)) (q (ReplayFast.packedGroup 3 0x30400e8747037202cc013400785ce005c009806f113d0006004800d001607ac0f4807305ca008c00080070326010403c400980e6005a003c001113e0032001c00307ae0022001c01f0f4a000c19b86688007000c37a824b0f56007c19a87a4800700b400180250012095c10f80070306002412b824d0dea1eac3a483bf09c5009601680070306007c3d280250011000e016802f000500963b5849d03b202e200fc00705fe00260148008802300a4015400f8052007a005c02900150036014800c800723a40118003004a23944758b210a8615042d08ac3002205240eb80c11195000e46088e7076a010c0d188e507fa) (q (ReplayFast.packedGroup 2 0x440108005002a000c000800f000f2bd400640018002231c2b9400180020014006800b03d607a40038193033e0664151801b019606e400484fd06762ff41ca4009801a001c0c9801300020b9a003c00b001a008c00080070012005c0a88018802f07a42c5809b007a03ec129851e8013002c0f481eb0046) (ReplayFast.packedGroup 0 0x5000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16819 : (runProg 6 (evenMask 217) (s16819,get4 s16819 0) p16819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h70 h82 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84) u86 86)
  have u114 := (R (R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84) u86 86)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have good : Claims4 f s16819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6168 u122 122),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R Z7610 u118 118),Z1235,Z1235⟩,(R Z2881 u24 24),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u70 Z282 70),(R Z6624 u118 118),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1516,(R Z7814 u122 122),Z1516,Z1516⟩,(R u127 Z3257 127),(R Z5087 u86 86)⟩,⟨⟨Z567,(R (R Z6845 u98 98) u116 116),Z567,Z567⟩,(R u40 (R (R Z2051 u36 36) u38 38) 40),Z3521,(R Z5344 u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z7331 u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u106 Z2391 106),Z3763,(R (R (R Z5757 u36 36) u38 38) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1364,(R (R Z7642 u94 94) u122 122),Z1364,Z1364⟩,(R u63 Z3037 63),(R (R (R Z4927 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z344 79),(R (R Z6708 u116 116) u122 122),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u88 Z1650 88),(R u127 Z3291 127),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨Z612,Z7069,Z612,Z612⟩,Z2189,Z3589,(R (R (R Z5381 u36 36) u86 86) u100 100)⟩,⟨⟨Z810,(R (R Z7361 u98 98) u122 122),Z810,Z810⟩,(R Z2477 u44 44),Z3823,(R (R Z5783 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6504 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,(R (R (R Z7694 u94 94) u98 98) u116 116),Z1403,Z1403⟩,(R u63 Z3139 63),Z4980⟩,⟨⟨(R u65 Z437 65),Z6767,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1809,Z3325,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z683,Z7114,Z683,Z683⟩,Z2318,Z3635,Z5607⟩,⟨⟨Z990,(R Z7444 u98 98),Z990,Z990⟩,(R (R Z2668 u36 36) u50 50),Z3875,Z5868⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R Z6555 u98 98),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1455,(R (R (R Z7731 u94 94) u116 116) u122 122),Z1455,Z1455⟩,(R (R Z3224 u118 118) u122 122),(R (R Z5013 u36 36) u100 100)⟩,⟨⟨(R u106 Z498 106),(R Z6817 u122 122),(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1922 u97 97) u117 117),Z3434,(R Z5264 u84 84)⟩,⟨⟨(R u79 Z742 79),(R Z7150 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2369 u38 38) u42 42),Z3701,(R (R (R Z5708 u36 36) u38 38) u100 100)⟩,⟨⟨(R Z1153 u24 24),(R Z7579 u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R (R Z2779 u38 38) u50 50),Z4709,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z6256 u98 98),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1259 u26 26),(R Z7627 u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2920 49),Z4900⟩,⟨⟨(R (R u70 (R Z298 u66 66) 70) u86 86),(R Z6663 u116 116),(R (R u70 (R Z298 u66 66) 70) u86 86),(R (R u70 (R Z298 u66 66) 70) u86 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7851 u118 118) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3263 127),(R Z5129 u38 38)⟩,⟨⟨(R Z589 u44 44),(R Z6861 u118 118),(R Z589 u44 44),(R Z589 u44 44)⟩,Z2083,Z3531,(R (R Z5354 u38 38) u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z7341 u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2401,Z3773,(R (R Z5762 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6444 u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,(R Z7657 u116 116),Z1381,Z1381⟩,Z3071,(R Z4935 u84 84)⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z6733,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3295 127),(R Z5161 u38 38)⟩,⟨⟨(R u15 Z634 15),Z7074,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u108 Z2217 108),Z3595,(R Z5414 u86 86)⟩,⟨⟨Z917,(R Z7413 u98 98),Z917,Z917⟩,(R u49 Z2516 49),Z3843,(R (R Z5787 u36 36) u100 100)⟩⟩,⟨⟨⟨Z149,(R Z6520 u94 94),Z149,Z149⟩,⟨Z1413,(R Z7701 u94 94),Z1413,Z1413⟩,(R u127 Z3166 127),Z4988⟩,⟨⟨(R u65 Z450 65),Z6780,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1815 u97 97) u100 100) u115 115),Z3351,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨(R Z695 u6 6),(R (R Z7118 u94 94) u98 98),(R Z695 u6 6),(R Z695 u6 6)⟩,Z2338,Z3642,(R (R Z5616 u36 36) u100 100)⟩,⟨⟨Z1046,(R (R Z7450 u98 98) u116 116),Z1046,Z1046⟩,(R u49 Z2701 49),Z3881,Z5918⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6563 u98 98) u118 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1494 u94 94),(R (R Z7740 u98 98) u122 122),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z5020 u36 36) u100 100)⟩,⟨⟨(R u15 Z519 15),(R Z6827 u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1977,Z3454,(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100)⟩,⟨⟨(R u79 Z746 79),(R (R Z7170 u116 116) u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2378,Z3719,(R (R Z5715 u36 36) u100 100)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7585 u94 94) u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u63 Z2826 63),(R Z4783 u84 84),(R Z6127 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6280,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1267 90),(R (R Z7631 u116 116) u122 122),(R u90 Z1267 90),(R u90 Z1267 90)⟩,Z2966,Z4910⟩,⟨⟨(R u15 Z315 15),(R Z6672 u122 122),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3267 63),(R Z5139 u38 38)⟩,⟨⟨Z599,(R (R Z6883 u118 118) u122 122),Z599,Z599⟩,(R Z2108 u42 42),Z3557,(R (R Z5364 u38 38) u86 86)⟩,⟨⟨(R u79 Z786 79),(R Z7345 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3795,(R (R Z5766 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1390,(R Z7683 u118 118),Z1390,Z1390⟩,(R Z3094 u44 44),(R Z4941 u86 86)⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z6738 u98 98),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),(R u127 Z3300 127),Z5192⟩,⟨⟨(R u79 Z648 79),(R Z7081 u122 122),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u108 (R u106 Z2271 106) 108),Z3615,(R (R Z5470 u36 36) u100 100)⟩,⟨⟨Z960,(R Z7424 u98 98),Z960,Z960⟩,(R u49 Z2596 49),Z3854,(R Z5813 u38 38)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6528 u94 94) u118 118),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u90 Z1424 90),(R (R Z7709 u94 94) u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z3184,Z5000⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z6784,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,(R Z1894 u38 38),Z3397,(R Z5239 u84 84)⟩,⟨⟨(R u70 Z706 70),(R (R Z7125 u94 94) u116 116),(R u70 Z706 70),(R u70 Z706 70)⟩,Z2344,Z3663,Z5661⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z7459 u118 118),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u49 Z2719 49),Z3886,(R Z5987 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z6580,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1502,(R (R Z7763 u98 98) u116 116),Z1502,Z1502⟩,(R u127 Z3248 127),(R Z5062 u84 84)⟩,⟨⟨(R u79 Z544 79),(R Z6831 u94 94),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z2024 u104 104),Z3462,(R (R (R Z5274 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z750 79),(R Z7296 u94 94),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2382,Z3741,Z5746⟩,⟨⟨(R u88 Z1216 88),(R Z7589 u98 98),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u127 Z2852 127),Z4837,Z6140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z7635 u94 94),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R (R (R Z2991 u26 26) u42 42) u50 50),Z4920⟩,⟨⟨(R u79 Z335 79),(R Z6700 u122 122),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1628 u24 24),(R u63 Z3271 63),(R (R (R Z5148 u36 36) u38 38) u100 100)⟩,⟨⟨Z608,(R Z7057 u94 94),Z608,Z608⟩,(R u108 (R u106 Z2163 106) 108),Z3575,(R (R (R Z5376 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z790 79),(R (R Z7352 u94 94) u122 122),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3813,(R (R Z5778 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6488 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1399,(R (R Z7687 u118 118) u122 122),Z1399,Z1399⟩,(R u63 Z3125 63),(R Z4948 u86 86)⟩,⟨⟨(R u1 Z414 1),(R Z6745 u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1786 u36 36),Z3320,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z669,(R Z7105 u118 118),Z669,Z669⟩,(R u108 (R u106 Z2284 106) 108),Z3619,Z5600⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R Z7436 u94 94),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,Z2652,Z3864,Z5836⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z6539 u98 98),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u90 Z1436 90),(R (R Z7722 u94 94) u122 122),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z3196,Z5009⟩,⟨⟨(R u90 Z488 90),(R Z6792 u122 122),(R u90 Z488 90),(R u90 Z488 90)⟩,Z1906,Z3418,(R (R (R Z5248 u36 36) u84 84) u100 100)⟩,⟨⟨(R Z720 u94 94),(R (R Z7135 u98 98) u118 118),(R Z720 u94 94),(R Z720 u94 94)⟩,Z2351,Z3691,(R (R Z5669 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1097 u6 6) u18 18) u24 24),(R (R Z7487 u116 116) u122 122),(R (R (R Z1097 u6 6) u18 18) u24 24),(R (R (R Z1097 u6 6) u18 18) u24 24)⟩,(R (R Z2774 u38 38) u50 50),(R (R Z4577 u36 36) u100 100),(R Z6027 u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6599 u122 122),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1509,(R (R (R Z7767 u98 98) u116 116) u122 122),Z1509,Z1509⟩,(R u127 Z3252 127),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z556 79),(R (R Z6838 u94 94) u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u40 Z2038 40),Z3498,(R Z5308 u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z7305 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u106 Z2387 106),Z3758,Z5752⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z7595 u98 98) u118 118),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u40 Z2865 40),(R (R Z4860 u36 36) u100 100),(R Z6162 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6236,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1248,(R Z7611 u122 122),Z1248,Z1248⟩,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u70 Z288 70),(R Z6627 u122 122),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1520,(R (R Z7816 u116 116) u122 122),Z1520,Z1520⟩,(R u127 Z3258 127),Z5116⟩,⟨⟨Z576,(R (R Z6846 u98 98) u118 118),Z576,Z576⟩,(R u40 (R (R Z2052 u36 36) u38 38) 40),Z3527,(R Z5348 u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z7332 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u106 Z2392 106),Z3765,(R (R (R Z5758 u36 36) u38 38) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6437 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1366,(R Z7643 u98 98),Z1366,Z1366⟩,(R u127 Z3051 127),(R Z4929 u84 84)⟩,⟨⟨(R u79 Z346 79),(R (R Z6711 u118 118) u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u88 Z1652 88),(R u127 Z3292 127),(R (R Z5155 u36 36) u100 100)⟩,⟨⟨Z618,Z7070,Z618,Z618⟩,(R Z2211 u44 44),Z3591,(R (R Z5388 u38 38) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7395 u116 116) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2504 u104 104),Z3829,(R (R Z5784 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R Z6511 u94 94),Z139,Z139⟩,⟨Z1404,(R (R (R Z7695 u94 94) u98 98) u118 118),Z1404,Z1404⟩,(R u63 Z3140 63),(R (R Z4981 u36 36) u100 100)⟩,⟨⟨(R u65 Z446 65),(R Z6768 u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1812 u97 97) u100 100) u115 115),Z3326,(R (R Z5204 u84 84) u86 86)⟩,⟨⟨Z684,(R Z7115 u116 116),Z684,Z684⟩,Z2326,Z3637,(R (R (R Z5608 u36 36) u38 38) u100 100)⟩,⟨⟨Z1023,(R Z7445 u98 98),Z1023,Z1023⟩,(R (R Z2670 u36 36) u50 50),Z3878,Z5870⟩⟩,⟨⟨⟨Z194,(R Z6556 u98 98),Z194,Z194⟩,⟨Z1470,(R (R (R Z7732 u94 94) u118 118) u122 122),Z1470,Z1470⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z5017 u36 36) u100 100)⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z6818 u94 94),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,(R (R Z1923 u97 97) u117 117),Z3437,(R Z5265 u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z7151 u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R Z2373 u38 38) u42 42),Z3703,(R (R Z5709 u36 36) u100 100)⟩,⟨⟨(R Z1154 u24 24),(R Z7580 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2806,Z4750,Z6124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6260,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1260 u26 26),(R Z7628 u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2921 49),Z4903⟩,⟨⟨(R (R u70 (R Z299 u66 66) 70) u86 86),(R Z6664 u116 116),(R (R u70 (R Z299 u66 66) 70) u86 86),(R (R u70 (R Z299 u66 66) 70) u86 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3264,Z5136⟩,⟨⟨(R Z590 u44 44),(R Z6862 u122 122),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2095,Z3536,(R Z5359 u86 86)⟩,⟨⟨(R u15 Z767 15),(R Z7342 u122 122),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3774,(R (R Z5763 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6446 u122 122),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,(R Z7658 u118 118),Z1382,Z1382⟩,Z3073,(R Z4936 u84 84)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z6735,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3297 127),(R Z5164 u38 38)⟩,⟨⟨(R u79 Z645 79),Z7078,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u108 Z2224 108),Z3596,(R Z5416 u86 86)⟩,⟨⟨Z922,(R Z7420 u116 116),Z922,Z922⟩,(R u49 Z2518 49),Z3845,(R (R Z5788 u36 36) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z6521 u94 94) u116 116),Z158,Z158⟩,⟨Z1414,(R (R Z7702 u94 94) u116 116),Z1414,Z1414⟩,Z3177,Z4989⟩,⟨⟨(R u65 Z452 65),Z6781,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1817 u97 97) u115 115),Z3352,(R (R (R Z5212 u36 36) u84 84) u100 100)⟩,⟨⟨(R Z696 u6 6),(R Z7119 u94 94),(R Z696 u6 6),(R Z696 u6 6)⟩,Z2339,Z3645,Z5652⟩,⟨⟨Z1048,(R (R Z7451 u98 98) u118 118),Z1048,Z1048⟩,(R u49 Z2706 49),Z3882,(R Z5942 u116 116)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6564 u98 98) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1495 u94 94),(R (R Z7745 u98 98) u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),Z5035⟩,⟨⟨(R u15 Z531 15),(R Z6828 u122 122),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u40 Z1978 40),Z3456,(R (R (R Z5269 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z747 79),(R (R Z7171 u116 116) u122 122),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u106 Z2379 106),Z3722,(R (R Z5716 u36 36) u100 100)⟩,⟨⟨(R u88 Z1162 88),(R (R Z7586 u94 94) u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2829,(R Z4787 u86 86),(R Z6128 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6284 u116 116),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1287 u81 81) u121 121),(R (R Z7632 u118 118) u122 122),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,(R (R Z2987 u26 26) u50 50),(R (R Z4911 u36 36) u100 100)⟩,⟨⟨(R u15 Z318 15),(R Z6691 u116 116),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3268 63),Z5144⟩,⟨⟨(R u108 Z600 108),Z7053,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u106 Z2110 106),Z3559,(R Z5371 u86 86)⟩,⟨⟨(R u79 Z787 79),(R Z7349 u94 94),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3799,(R (R Z5767 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1392,(R Z7684 u122 122),Z1392,Z1392⟩,(R Z3096 u44 44),(R (R (R Z4942 u36 36) u86 86) u100 100)⟩,⟨⟨Z406,Z6740,Z406,Z406⟩,(R (R (R Z1735 u36 36) u38 38) u50 50),Z3316,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R u79 Z658 79),(R Z7096 u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u108 (R u106 Z2272 106) 108),Z3616,(R (R Z5471 u36 36) u100 100)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z7431 u116 116),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u49 Z2597 49),Z3860,Z5827⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z6530 u94 94) u122 122),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1427,(R (R Z7710 u94 94) u118 118),Z1427,Z1427⟩,Z3188,(R (R Z5002 u36 36) u100 100)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z6785,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R Z1896 u38 38),Z3412,(R Z5243 u84 84)⟩,⟨⟨(R u70 Z708 70),(R (R Z7126 u94 94) u118 118),(R u70 Z708 70),(R u70 Z708 70)⟩,Z2345,Z3665,Z5662⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z7465 u116 116),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,Z2757,(R Z4309 u86 86),(R Z5992 u98 98)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z6588,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1503,(R (R Z7764 u98 98) u118 118),Z1503,Z1503⟩,(R u127 Z3249 127),(R (R (R Z5063 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z550 79),(R Z6835 u94 94),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2025 u104 104),Z3463,(R (R (R Z5275 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z751 79),Z7298,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2383,Z3745,Z5748⟩,⟨⟨(R u88 Z1217 88),(R Z7591 u98 98),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2859,(R (R Z4849 u36 36) u100 100),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6336,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7639 u94 94),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u63 Z3024 63),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R u79 Z340 79),(R (R Z6703 u116 116) u118 118),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1629,(R u63 Z3272 63),(R (R Z5149 u36 36) u100 100)⟩,⟨⟨(R u108 Z609 108),(R Z7058 u98 98),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u108 (R u106 Z2166 106) 108),Z3577,(R (R (R Z5378 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z792 79),(R Z7354 u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2454,Z3814,(R (R Z5779 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6492 u122 122),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1400,(R (R Z7688 u94 94) u98 98),Z1400,Z1400⟩,(R u63 Z3126 63),(R Z4949 u86 86)⟩,⟨⟨(R u1 Z415 1),(R Z6746 u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1787 u36 36),Z3322,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100)⟩,⟨⟨Z671,(R Z7106 u122 122),Z671,Z671⟩,(R u108 (R Z2293 u100 100) 108),Z3620,Z5604⟩,⟨⟨Z978,(R (R Z7441 u94 94) u116 116),Z978,Z978⟩,Z2654,Z3866,Z5837⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z6540 u98 98),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1445 u84 84),(R (R Z7727 u94 94) u116 116),(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z3197,Z5010⟩,⟨⟨(R u106 Z492 106),(R Z6807 u94 94),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1912,Z3420,(R (R Z5249 u38 38) u84 84)⟩,⟨⟨(R u15 Z726 15),(R (R Z7136 u98 98) u122 122),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2352,Z3692,(R (R Z5671 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1102 u6 6) u18 18) u24 24),(R (R Z7488 u118 118) u122 122),(R (R (R Z1102 u6 6) u18 18) u24 24),(R (R (R Z1102 u6 6) u18 18) u24 24)⟩,(R Z2775 u50 50),(R (R Z4579 u36 36) u100 100),(R Z6028 u122 122)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6600 u122 122),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1510,(R (R (R Z7768 u98 98) u118 118) u122 122),Z1510,Z1510⟩,(R u127 Z3253 127),(R (R Z5079 u38 38) u86 86)⟩,⟨⟨(R u79 Z557 79),(R Z6839 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u40 Z2039 40),Z3503,(R Z5311 u84 84)⟩,⟨⟨(R u15 Z759 15),(R Z7321 u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2388,Z3759,(R (R (R Z5753 u36 36) u38 38) u100 100)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z7596 u98 98) u122 122),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,Z2870,(R (R Z4863 u36 36) u100 100),(R Z6163 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6244,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1256 u26 26),(R Z7620 u116 116),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u49 Z2914 49),Z4882⟩,⟨⟨(R (R u70 (R Z294 u66 66) 70) u86 86),(R Z6628 u122 122),(R (R u70 (R Z294 u66 66) 70) u86 86),(R (R u70 (R Z294 u66 66) 70) u86 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7817 u118 118) u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3260 127),Z5127⟩,⟨⟨Z579,(R (R Z6847 u98 98) u122 122),Z579,Z579⟩,(R u40 (R (R Z2053 u36 36) u38 38) 40),Z3528,(R Z5350 u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z7333 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u106 Z2393 106),Z3767,(R (R (R Z5759 u36 36) u38 38) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z6440 u116 116),Z88,Z88⟩,⟨Z1369,(R (R Z7649 u98 98) u116 116),Z1369,Z1369⟩,(R u127 Z3063 127),(R Z4933 u84 84)⟩,⟨⟨Z353,(R (R Z6712 u118 118) u122 122),Z353,Z353⟩,(R Z1655 u94 94),(R u127 Z3293 127),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u15 Z621 15),(R Z7071 u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2212 u44 44),Z3593,(R (R Z5389 u38 38) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7397 u118 118) u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2514 49),Z3830,(R (R Z5785 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z6512 u94 94),Z141,Z141⟩,⟨Z1411,(R (R (R Z7696 u94 94) u98 98) u122 122),Z1411,Z1411⟩,(R u127 Z3153 127),Z4983⟩,⟨⟨(R u65 Z447 65),(R Z6769 u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1813 u97 97) u100 100),Z3327,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨Z690,(R Z7116 u118 118),Z690,Z690⟩,Z2329,Z3639,(R (R Z5614 u36 36) u100 100)⟩,⟨⟨Z1025,(R Z7447 u98 98),Z1025,Z1025⟩,(R (R Z2671 u36 36) u50 50),Z3879,Z5871⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6559 u98 98) u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1471,(R Z7733 u98 98),Z1471,Z1471⟩,(R (R Z3226 u94 94) u122 122),(R (R Z5018 u36 36) u100 100)⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z6819 u98 98),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,(R u70 Z1959 70),Z3451,(R Z5266 u84 84)⟩,⟨⟨(R u79 Z744 79),(R Z7167 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 Z2375 106),Z3704,(R (R Z5713 u36 36) u100 100)⟩,⟨⟨(R u88 Z1156 88),(R Z7582 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u63 Z2815 63),(R (R Z4758 u36 36) u100 100),(R Z6125 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6264,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1262 90),(R Z7629 u122 122),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2930 49),(R Z4904 u84 84)⟩,⟨⟨(R u15 Z308 15),(R Z6667 u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u127 (R u79 Z1589 79) 127),(R u63 Z3265 63),Z5137⟩,⟨⟨(R Z591 u44 44),(R Z6880 u122 122),(R Z591 u44 44),(R Z591 u44 44)⟩,(R Z2104 u42 42),Z3540,(R Z5361 u86 86)⟩,⟨⟨(R u15 Z768 15),(R (R Z7343 u94 94) u98 98),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3793,(R (R Z5764 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6452 u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,(R Z7675 u116 116),Z1388,Z1388⟩,Z3082,(R Z4939 u86 86)⟩,⟨⟨(R u88 Z385 88),Z6736,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3298 127),Z5186⟩,⟨⟨(R u79 Z646 79),(R Z7079 u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2241,Z3613,(R Z5417 u86 86)⟩,⟨⟨Z940,(R Z7422 u122 122),Z940,Z940⟩,(R (R u49 Z2524 49) u50 50),Z3847,(R Z5807 u38 38)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z6525 u94 94) u118 118),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z1421 90),(R (R Z7703 u94 94) u118 118),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z3182,Z4991⟩,⟨⟨Z459,(R Z6782 u94 94),Z459,Z459⟩,(R Z1892 u38 38),Z3357,(R Z5236 u84 84)⟩,⟨⟨(R Z697 u6 6),(R Z7120 u94 94),(R Z697 u6 6),(R Z697 u6 6)⟩,Z2342,Z3647,(R (R Z5653 u36 36) u100 100)⟩,⟨⟨Z1049,(R (R Z7452 u98 98) u122 122),Z1049,Z1049⟩,(R u49 Z2707 49),Z3883,Z5960⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z6567 u98 98) u122 122),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1496 u94 94),(R (R Z7746 u98 98) u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 Z3238 63),Z5052⟩,⟨⟨(R u79 Z539 79),(R (R Z6829 u94 94) u98 98),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u40 Z1984 40),Z3458,(R (R (R Z5272 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z748 79),(R (R Z7172 u118 118) u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u106 Z2380 106),Z3724,(R Z5724 u38 38)⟩,⟨⟨Z1171,(R (R Z7587 u94 94) u122 122),Z1171,Z1171⟩,(R u127 Z2840 127),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z6132 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6288 u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z7633 u94 94) u98 98),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R (R (R Z2989 u26 26) u42 42) u50 50),Z4917⟩,⟨⟨(R u15 Z320 15),(R Z6692 u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1606,(R u63 Z3269 63),Z5146⟩,⟨⟨(R u108 Z601 108),Z7055,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u106 Z2116 106),Z3560,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100)⟩,⟨⟨(R u79 Z788 79),(R (R Z7350 u94 94) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3810,(R (R Z5774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6480,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1393,(R (R Z7685 u116 116) u118 118),Z1393,Z1393⟩,(R (R Z3119 u116 116) u122 122),(R (R Z4943 u38 38) u86 86)⟩,⟨⟨(R u1 Z408 1),Z6742,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1736 u36 36) u42 42) u50 50),Z3317,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R u79 Z659 79),(R Z7097 u98 98),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u108 (R u106 Z2280 106) 108),Z3617,(R (R Z5472 u36 36) u100 100)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R Z7434 u94 94) u98 98),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,(R u49 Z2598 49),Z3861,Z5828⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z6532 u94 94) u122 122),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u90 Z1432 90),(R (R Z7711 u94 94) u122 122),(R u90 Z1432 90),(R u90 Z1432 90)⟩,Z3194,Z5004⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z6790 u116 116),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,Z1899,Z3413,(R Z5244 u84 84)⟩,⟨⟨(R u70 Z712 70),(R (R Z7127 u94 94) u122 122),(R u70 Z712 70),(R u70 Z712 70)⟩,Z2347,Z3689,(R (R (R Z5663 u36 36) u38 38) u100 100)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R Z7485 u122 122),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,Z2762,(R Z4311 u86 86),Z5996⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6595 u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1504,(R (R Z7765 u98 98) u122 122),Z1504,Z1504⟩,(R u127 Z3250 127),(R Z5071 u84 84)⟩,⟨⟨(R u79 Z551 79),(R (R Z6836 u94 94) u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2027 u104 104),Z3465,(R (R (R Z5276 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z752 79),Z7299,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u106 Z2385 106),Z3746,Z5749⟩,⟨⟨(R u88 Z1218 88),(R Z7593 u98 98),(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2860,Z4858,Z6156⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z6416,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1341,(R (R Z7640 u94 94) u116 116),Z1341,Z1341⟩,(R u63 Z3025 63),(R Z4924 u84 84)⟩,⟨⟨(R u79 Z341 79),(R (R Z6704 u116 116) u118 118),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1630 u24 24),(R u63 Z3273 63),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u108 Z610 108),(R Z7066 u118 118),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u108 (R u106 Z2175 106) 108),Z3578,(R (R (R Z5379 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z793 79),(R (R Z7359 u98 98) u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u40 Z2468 40),Z3816,(R (R Z5780 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6496 u94 94) u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R (R Z7689 u94 94) u98 98),Z1401,Z1401⟩,(R u63 Z3127 63),(R Z4950 u86 86)⟩,⟨⟨(R u1 Z426 1),(R Z6747 u122 122),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1788 u36 36),Z3323,(R (R (R Z5199 u38 38) u84 84) u86 86)⟩,⟨⟨Z677,(R Z7107 u94 94),Z677,Z677⟩,Z2295,Z3632,Z5605⟩,⟨⟨Z979,(R (R Z7442 u94 94) u118 118),Z979,Z979⟩,Z2656,Z3868,Z5853⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z6547 u98 98),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1447,(R (R Z7729 u94 94) u122 122),Z1447,Z1447⟩,Z3201,Z5011⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z6808 u98 98),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,(R Z1919 u97 97),Z3432,(R (R (R Z5258 u36 36) u84 84) u100 100)⟩,⟨⟨(R u15 Z727 15),(R Z7144 u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2358,Z3694,(R Z5679 u38 38)⟩,⟨⟨Z1129,(R Z7577 u122 122),Z1129,Z1129⟩,(R (R Z2776 u38 38) u50 50),(R Z4617 u38 38),Z6108⟩⟩,⟨⟨⟨(R u70 Z275 70),Z6608,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1514,(R (R Z7794 u116 116) u118 118),Z1514,Z1514⟩,(R u127 Z3254 127),(R Z5084 u86 86)⟩,⟨⟨Z562,(R Z6840 u98 98),Z562,Z562⟩,(R u40 Z2040 40),Z3506,(R (R (R Z5317 u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z7322 u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2389,Z3761,(R (R (R Z5755 u36 36) u38 38) u100 100)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z7603 u118 118),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u40 Z2871 40),(R (R Z4864 u36 36) u100 100),(R Z6164 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6248,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1257 u26 26),(R Z7621 u118 118),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u49 Z2917 49),Z4893⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u86 86),Z6660,(R (R u70 (R Z296 u66 66) 70) u86 86),(R (R u70 (R Z296 u66 66) 70) u86 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7850 u116 116) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3261 127),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R Z588 u44 44),(R Z6854 u118 118),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u40 (R (R Z2056 u36 36) u38 38) 40),Z3530,(R (R (R Z5353 u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z765 15),Z7334,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2398,Z3771,(R (R (R Z5760 u36 36) u38 38) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6441 u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,(R (R Z7650 u98 98) u118 118),Z1375,Z1375⟩,(R (R Z3068 u115 115) u121 121),(R Z4934 u84 84)⟩,⟨⟨(R u40 Z360 40),Z6732,(R u40 Z360 40),(R u40 Z360 40)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3294 127),(R Z5160 u38 38)⟩,⟨⟨(R u15 Z622 15),(R Z7072 u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2214 u44 44),Z3594,(R Z5411 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7412 u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2515 49),Z3842,(R (R Z5786 u36 36) u100 100)⟩⟩,⟨⟨⟨Z146,(R Z6519 u94 94),Z146,Z146⟩,⟨Z1412,(R Z7697 u94 94),Z1412,Z1412⟩,(R u127 Z3154 127),Z4987⟩,⟨⟨(R u65 Z449 65),(R Z6777 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3328,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨(R Z692 u6 6),(R Z7117 u122 122),(R Z692 u6 6),(R Z692 u6 6)⟩,Z2330,Z3641,(R (R Z5615 u36 36) u100 100)⟩,⟨⟨Z1031,(R Z7449 u98 98),Z1031,Z1031⟩,(R (R Z2673 u36 36) u50 50),Z3880,Z5890⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6560 u98 98) u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1493,(R (R Z7739 u98 98) u118 118),Z1493,Z1493⟩,(R (R Z3227 u94 94) u118 118),(R (R Z5019 u36 36) u100 100)⟩,⟨⟨(R u15 Z518 15),(R Z6826 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R (R Z1971 u98 98) u104 104) u118 118),Z3452,(R Z5267 u84 84)⟩,⟨⟨(R u79 Z745 79),(R Z7168 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2376,Z3716,(R (R Z5714 u36 36) u100 100)⟩,⟨⟨(R u88 Z1158 88),(R Z7584 u94 94),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u63 Z2820 63),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z6126 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6272,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 Z1264 90),(R (R Z7630 u116 116) u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2932 49),(R Z4905 u86 86)⟩,⟨⟨(R u15 Z309 15),(R Z6668 u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u127 (R u79 Z1595 79) 127),(R u63 Z3266 63),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨(R u108 Z595 108),(R (R Z6881 u116 116) u118 118),(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z2107 u42 42),Z3553,(R (R (R Z5363 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z785 79),(R Z7344 u94 94),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3794,(R (R Z5765 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6456 u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1389,(R Z7682 u116 116),Z1389,Z1389⟩,Z3086,(R Z4940 u86 86)⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z6737 u94 94),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,(R (R (R (R Z1733 u36 36) u38 38) u42 42) u50 50),(R u127 Z3299 127),Z5191⟩,⟨⟨(R u79 Z647 79),(R Z7080 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u108 (R u106 Z2269 106) 108),Z3614,(R (R (R Z5464 u36 36) u38 38) u100 100)⟩,⟨⟨Z941,(R Z7423 u94 94),Z941,Z941⟩,(R u49 Z2595 49),Z3848,(R Z5810 u38 38)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z6527 u94 94) u118 118),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 Z1423 90),(R (R Z7704 u94 94) u122 122),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z3183,(R Z4993 u38 38)⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z6783 u98 98),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,(R Z1893 u38 38),Z3359,(R (R (R Z5237 u36 36) u84 84) u100 100)⟩,⟨⟨(R u70 Z702 70),(R Z7124 u94 94),(R u70 Z702 70),(R u70 Z702 70)⟩,Z2343,Z3661,(R Z5654 u38 38)⟩,⟨⟨Z1063,(R Z7458 u116 116),Z1063,Z1063⟩,(R u49 Z2713 49),Z3885,Z5968⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z6568 u98 98) u122 122),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1497 u94 94),(R (R Z7747 u98 98) u122 122),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u63 Z3247 63),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R u79 Z543 79),(R Z6830 u94 94),(R u79 Z543 79),(R u79 Z543 79)⟩,Z2015,Z3460,(R (R (R Z5273 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z749 79),Z7295,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u106 Z2381 106),Z3737,Z5731⟩,⟨⟨Z1181,(R Z7588 u98 98),Z1181,Z1181⟩,(R u127 Z2841 127),Z4832,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6292 u122 122),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z7634 u94 94),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R (R (R Z2990 u26 26) u42 42) u50 50),Z4919⟩,⟨⟨(R u79 Z334 79),(R Z6696 u118 118),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1627 u24 24),(R u63 Z3270 63),Z5147⟩,⟨⟨(R u108 Z604 108),Z7056,(R u108 Z604 108),(R u108 Z604 108)⟩,(R (R Z2135 u97 97) u121 121),Z3561,(R (R (R Z5374 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z789 79),(R (R Z7351 u94 94) u118 118),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3811,(R (R Z5776 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6481 u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1394,(R (R Z7686 u116 116) u122 122),Z1394,Z1394⟩,Z3124,(R Z4944 u86 86)⟩,⟨⟨(R u1 Z411 1),Z6744,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1765,Z3318,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R u79 Z660 79),(R Z7104 u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u108 (R u106 Z2281 106) 108),Z3618,(R (R Z5598 u36 36) u100 100)⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z7435 u94 94),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,(R u49 Z2610 49),Z3863,Z5834⟩⟩,⟨⟨⟨Z172,(R Z6536 u98 98),Z172,Z172⟩,⟨(R u90 Z1433 90),(R (R Z7720 u94 94) u116 116),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z3195,Z5008⟩,⟨⟨Z486,(R Z6791 u118 118),Z486,Z486⟩,Z1901,Z3417,(R Z5245 u84 84)⟩,⟨⟨(R u70 Z715 70),(R (R Z7134 u98 98) u116 116),(R u70 Z715 70),(R u70 Z715 70)⟩,Z2348,Z3690,(R (R Z5667 u36 36) u100 100)⟩,⟨⟨Z1085,(R (R Z7486 u116 116) u118 118),Z1085,Z1085⟩,Z2768,(R (R Z4557 u36 36) u100 100),Z6008⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6596 u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1508,(R (R (R Z7766 u98 98) u116 116) u118 118),Z1508,Z1508⟩,(R u127 Z3251 127),(R Z5072 u84 84)⟩,⟨⟨(R u79 Z555 79),(R (R Z6837 u94 94) u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2028 u104 104),Z3467,(R Z5289 u84 84)⟩,⟨⟨(R u79 Z753 79),(R Z7304 u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u106 Z2386 106),Z3756,Z5751⟩,⟨⟨(R u88 Z1228 88),(R (R Z7594 u98 98) u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u40 Z2862 40),(R (R (R Z4859 u36 36) u38 38) u100 100),(R Z6160 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6428,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1343,(R (R Z7641 u94 94) u118 118),Z1343,Z1343⟩,(R u63 Z3030 63),(R Z4926 u84 84)⟩,⟨⟨(R u79 Z343 79),(R (R Z6707 u116 116) u122 122),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1631 u24 24),(R u63 Z3274 63),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u108 Z611 108),(R Z7067 u122 122),(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R u106 (R Z2187 u98 98) 106) u122 122),Z3579,(R (R (R Z5380 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z794 79),(R (R Z7360 u98 98) u118 118),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u40 Z2469 40),Z3820,(R (R Z5782 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6500 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1402,(R (R Z7693 u94 94) u98 98),Z1402,Z1402⟩,(R u63 Z3128 63),(R Z4951 u86 86)⟩,⟨⟨(R u65 Z434 65),Z6764,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1789 u36 36),Z3324,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨Z678,(R Z7108 u98 98),Z678,Z678⟩,Z2300,Z3633,Z5606⟩,⟨⟨Z980,(R (R Z7443 u94 94) u122 122),Z980,Z980⟩,Z2665,Z3874,Z5867⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z6548 u98 98),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1452,(R (R (R Z7730 u94 94) u116 116) u118 118),Z1452,Z1452⟩,Z3203,(R (R (R Z5012 u36 36) u38 38) u100 100)⟩,⟨⟨(R u90 Z497 90),(R Z6816 u118 118),(R u90 Z497 90),(R u90 Z497 90)⟩,(R (R Z1920 u97 97) u117 117),Z3433,(R Z5260 u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z7149 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2364,Z3697,Z5707⟩,⟨⟨Z1148,(R (R Z7578 u94 94) u98 98),Z1148,Z1148⟩,(R (R Z2778 u38 38) u50 50),Z4637,Z6110⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z6620 u116 116),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1515,(R (R Z7796 u118 118) u122 122),Z1515,Z1515⟩,(R u127 Z3255 127),(R Z5086 u86 86)⟩,⟨⟨Z565,(R Z6844 u98 98),Z565,Z565⟩,(R u40 Z2050 40),Z3517,(R Z5341 u86 86)⟩,⟨⟨(R u15 Z761 15),(R Z7330 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2390,Z3762,(R (R (R Z5756 u36 36) u38 38) u100 100)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z7604 u122 122),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u40 Z2873 40),(R (R Z4865 u36 36) u100 100),(R Z6167 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16819 ok16819)
